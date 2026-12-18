/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
public import Metalean.Checker.Value.AccelVerify
public import Metalean.Checker.Value.Raw
meta import Metalean.Checker.Value.AccelVerify
meta import Metalean.Checker.Value.CheckSound
meta import Metalean.Checker.Value.Raw

/-!
# Asserted Executable Tests for the Value-Based Kernel

Every test in this file is asserted at compile time via `#guard` (no `native_decide`).
Negative tests verify that the precursor environment is accepted (`isSome`) and adding
the single offending declaration is rejected (`isNone`).

Coverage:
1. Base ordinary declarations (`False`, `True`, `Nat`, `List`, `Vec`, `Eq`, `Quot`, `def`, `theorem`),
   `KEntry.theorem` vs `KEntry.opaque` distinction, and `KEnv.admittedAxioms` observability.
2. Positive features: mutual primary block (`Even`/`Odd`), nested-of-nested container (`Rose`/`BRose`),
   structure-η observation (non-`Prop` `Unit`), quotient elimination (`Quot.lift` + `Quot.ind`),
   K-like reduction on a neutral `Eq` proof, auxiliary ι actually computing (`Tree`/`List` size),
   omitted IH slot on a valid positive child, indexed nested (`VT`/`Vec`), β-specialized container
   (`AppBox`), phantom parameter (`Phantom`), universe-polymorphic `Type u` and `Sort u` nested blocks,
   level-zero (`Prop`) nested blocks (`PropBox`/`TProp`, 2-step rank chain, nested-of-nested `RoseP`/`BRoseP`,
   indexed `VecP`/`VTP`), and memoisation cache hits (`equalCache` / `evalCache`).
3. Rejected counterexamples: `Neg`, `Cont`, `D`, `Stamp`, `PBox`, `Small`/`Big`, `Bad`, `Evil`,
   oversized recursive binder (`BigBranch : (Type → D) → D`), transitive nested negativity (`W`/`BW`),
   level-zero negative/self-indexed/mismatched-IH counterexamples (`NegP`/`TNegP`, `StampP`/`BStampP`,
   `TPropBadIh`), and non-`Prop` theorem.
-/

@[expose] public section

namespace Metalean.Checker.Value.Test


open Metalean.Checker.Fast (FLevel)

abbrev lZero : FLevel := .zero
abbrev lOne : FLevel := .succ .zero
abbrev lTwo : FLevel := .succ (.succ .zero)

/-! ### Base ordinary declarations (positions 0..8) -/

/-- `False : Prop` (pos 0). -/
def kFalse : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lZero
  ctors := #[#[]]
  auxSorts := #[]
}

/-- `True : Prop | intro : True` (pos 1). -/
def kTrue : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lZero
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

/-- `Nat : Type | zero : Nat | succ : Nat → Nat` (pos 2). -/
def kNat : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]]
  auxSorts := #[]
}

/-- `List (A : Type) : Type | nil : List A | cons : A → List A → List A` (pos 3). -/
def kList : KInductive := {
  nlevels := 0
  params := #[.sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := lOne }],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[] }],
      targetIndices := #[] }
  ]]
  auxSorts := #[]
}

/-- `Vec (A : Type) : Nat → Type | nil : Vec A 0 | cons : (n : Nat) → A → Vec A n → Vec A (succ n)` (pos 4). -/
def kVec : KInductive :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  let natZero := KExpr.ctor 2 0 0 #[] #[] #[] #[]
  let natSucc (x : KExpr) := KExpr.ctor 2 0 1 #[] #[] #[] #[x]
  { nlevels := 0
    params := #[.sort lOne]
    indices := #[#[natTy]]
    level := lOne
    ctors := #[#[
      { ordinary := #[], recursive := #[], targetIndices := #[natZero] },
      { ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lOne }],
        recursive := #[{ target := .inl 0, tele := #[], indices := #[.bvar 1] }],
        targetIndices := #[natSucc (.bvar 1)] }
    ]]
    auxSorts := #[] }

/-- `Eq.{u} (α : Sort u) (a : α) : α → Prop | refl : Eq α a a` (pos 5). -/
def kEq : KInductive := {
  nlevels := 1
  params := #[.sort (.param 0), .bvar 0]
  indices := #[#[.bvar 1]]
  level := lZero
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]]
  auxSorts := #[]
}

abbrev natTy : KExpr := KExpr.ind 2 0 #[] #[] #[]
abbrev natZero : KExpr := KExpr.ctor 2 0 0 #[] #[] #[] #[]
def natSucc (x : KExpr) : KExpr := KExpr.ctor 2 0 1 #[] #[] #[] #[x]
abbrev trueTy : KExpr := KExpr.ind 1 0 #[] #[] #[]
abbrev trueIntro : KExpr := KExpr.ctor 1 0 0 #[] #[] #[] #[]
def eqTy (l : FLevel) (α a b : KExpr) : KExpr := KExpr.ind 5 0 #[l] #[α, a] #[b]
def eqRefl (l : FLevel) (α a : KExpr) : KExpr := KExpr.ctor 5 0 0 #[l] #[α, a] #[] #[]

/-- Base stream of axiom-free ordinary declarations (pos 0..8):
`False`, `True`, `Nat`, `List`, `Vec`, `Eq`, `Quot`, `idNat`, `idNat_zero`. -/
def baseDecls : List KDecl :=
  let idNatTy := KExpr.forallE natTy natTy
  let idNatVal := KExpr.lam natTy (.bvar 0)
  let eqZeroTy := eqTy lOne natTy (.app (.const 7 #[]) natZero) natZero
  let eqZeroVal := eqRefl lOne natTy natZero
  KDecl.«inductive» kFalse ::
  KDecl.«inductive» kTrue ::
  KDecl.«inductive» kNat ::
  KDecl.«inductive» kList ::
  KDecl.«inductive» kVec ::
  KDecl.«inductive» kEq ::
  KDecl.quot 5 ::
  KDecl.«def» 0 idNatTy idNatVal ::
  KDecl.«theorem» 0 eqZeroTy eqZeroVal :: List.nil

def baseEnv? : Option KEnv := checkDecls 200 #[] baseDecls

def testBaseDecls : Bool := baseEnv?.isSome
#guard testBaseDecls

/-- Theorems stay distinct from opaques in `KEnv`, and `baseEnv` has no admitted axioms. -/
def testTheoremOpaqueAxiom : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    let thmDistinct := match (kE[8]? : Option KEntry) with | some (.«theorem» 0 _) => true | _ => false
    let noAx := kE.admittedAxioms.isEmpty
    let opqOk := match checkDecl 200 kE (.«opaque» 0 natTy natZero) with
      | some kE' => (match (kE'[9]? : Option KEntry) with | some (.«opaque» 0 _) => true | _ => false) && kE'.admittedAxioms.isEmpty
      | none => false
    let axOk := match checkDecl 200 kE (.«axiom» 0 natTy) with
      | some kE' => kE'.admittedAxioms == [(9, 0, natTy)]
      | none => false
    thmDistinct && noAx && opqOk && axOk
#guard testTheoremOpaqueAxiom

/-- A `theorem` whose type is in `Type` (`Nat`) instead of `Prop` is rejected. -/
def testNonPropTheoremRejected : Bool :=
  baseEnv?.isSome && (baseEnv?.bind (checkDecl 200 · (.«theorem» 0 natTy natZero))).isNone
#guard testNonPropTheoremRejected

/-! ### Positive tests: nested inductives, mutual, nested-of-nested, structure-η, Quot, K, aux ι -/

/-- `Tree : Type | node : List Tree → Tree` (pos 9 on `baseEnv`). -/
def kTree : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 3
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 9 0 #[] #[] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[], #[]] }
    ]
  }]
}

def testTree : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kTree))).isSome
#guard testTree

/-- `Tree`/`List` omitting the IH on the head of `cons` is a legitimate positive presentation and is accepted. -/
def kTreeOmitHeadIH : KInductive := {
  kTree with
  auxSorts := #[{
    containerPos := 3
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 9 0 #[] #[] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[1],
        ihTarget := #[.inr 0],
        ihTele := #[#[]],
        ihIndices := #[#[]] }
    ]
  }]
}

def testTreeOmitHeadIH : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kTreeOmitHeadIH))).isSome
#guard testTreeOmitHeadIH

/-- Auxiliary ι actually computing: defines `addNat`, `treeSize` (primary `Tree.rec`), and
`listTreeSize` (auxiliary `Tree.rec` `.inr 0`), and proves by `Eq.refl` that
`treeSize (node [node [], node []]) = 3` and `listTreeSize [node [], node []] = 2`. -/
def testAuxIotaCompute : Bool :=
  let treeTy := KExpr.ind 9 0 #[] #[] #[]
  let listTreeTy := KExpr.ind 3 0 #[] #[treeTy] #[]
  -- pos 10: addNat : Nat → Nat → Nat
  let addNatTy := KExpr.forallE natTy (KExpr.forallE natTy natTy)
  let addNatVal := KExpr.lam natTy (KExpr.lam natTy
    (KExpr.recr 2 (.inl 0) #[] lOne #[] #[.lam natTy natTy]
      #[.bvar 0, .lam natTy (.lam natTy (natSucc (.bvar 0)))] #[] (.bvar 1)))
  -- motives & minors for Tree/List size
  let m0 := KExpr.lam treeTy natTy
  let m1 := KExpr.lam listTreeTy natTy
  let minNode := KExpr.lam listTreeTy (KExpr.lam natTy (natSucc (.bvar 0)))
  let minNil := natZero
  let minCons := KExpr.lam treeTy (KExpr.lam listTreeTy (KExpr.lam natTy (KExpr.lam natTy
    (.app (.app (.const 10 #[]) (.bvar 1)) (.bvar 0)))))
  -- pos 11: treeSize : Tree → Nat
  let treeSizeTy := KExpr.forallE treeTy natTy
  let treeSizeVal := KExpr.lam treeTy
    (KExpr.recr 9 (.inl 0) #[] lOne #[] #[m0, m1] #[minNode, minNil, minCons] #[] (.bvar 0))
  -- pos 12: listTreeSize : List Tree → Nat (top-level auxiliary recursor `.inr 0`)
  let listTreeSizeTy := KExpr.forallE listTreeTy natTy
  let listTreeSizeVal := KExpr.lam listTreeTy
    (KExpr.recr 9 (.inr 0) #[] lOne #[] #[m0, m1] #[minNode, minNil, minCons] #[] (.bvar 0))
  let nilT := KExpr.ctor 3 0 0 #[] #[treeTy] #[] #[]
  let consT (x xs : KExpr) := KExpr.ctor 3 0 1 #[] #[treeTy] #[x] #[xs]
  let leaf := KExpr.ctor 9 0 0 #[] #[] #[] #[nilT]
  let twoLeaves := consT leaf (consT leaf nilT)
  let bigTree := KExpr.ctor 9 0 0 #[] #[] #[] #[twoLeaves]
  let nat2 := natSucc (natSucc natZero)
  let nat3 := natSucc nat2
  -- pos 13: theorem treeSize bigTree = 3
  let thmTreeTy := eqTy lOne natTy (.app (.const 11 #[]) bigTree) nat3
  let thmTreeVal := eqRefl lOne natTy nat3
  -- pos 14: theorem listTreeSize twoLeaves = 2
  let thmListTy := eqTy lOne natTy (.app (.const 12 #[]) twoLeaves) nat2
  let thmListVal := eqRefl lOne natTy nat2
  let ds : List KDecl :=
    KDecl.«inductive» kTree ::
    KDecl.«def» 0 addNatTy addNatVal ::
    KDecl.«def» 0 treeSizeTy treeSizeVal ::
    KDecl.«def» 0 listTreeSizeTy listTreeSizeVal ::
    KDecl.«theorem» 0 thmTreeTy thmTreeVal ::
    KDecl.«theorem» 0 thmListTy thmListVal :: List.nil
  (baseEnv?.bind (checkDecls 300 · ds)).isSome
#guard testAuxIotaCompute

/-- `VT : Nat → Type | fork : (n : Nat) → Vec (VT 0) n → VT n` (pos 9 on `baseEnv`). -/
def kVT : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[natTy]]
  level := lOne
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.bvar 0] }]
    targetIndices := #[.bvar 0]
  }]]
  auxSorts := #[{
    containerPos := 4
    sort := 0
    nindices := 1
    levels := #[]
    params := #[.ind 9 0 #[] #[] #[natZero]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 2, ctorNrecFields := 1,
        ihFieldPos := #[1, 2],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[natZero], #[.bvar 2]] }
    ]
  }]
}

def testVT : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kVT))).isSome
#guard testVT

/-- `AppBox (F : Type → Type) (A : Type) : Type | box : F A → AppBox F A` (pos 9)
and `TApp : Type | mk : AppBox (fun Y : Type => Y) TApp → TApp` (pos 10). -/
def kAppBox : KInductive := {
  nlevels := 0
  params := #[.forallE (.sort lOne) (.sort lOne), .sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[{ type := .app (.bvar 1) (.bvar 0), level := lOne }]
    recursive := #[]
    targetIndices := #[]
  }]]
  auxSorts := #[]
}

def kTApp : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.lam (.sort lOne) (.bvar 0), .ind 10 0 #[] #[] #[]]
    ctors := #[{
      ctorNfields := 1, ctorNrecFields := 0,
      ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]]
    }]
  }]
}

def testAppBox : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kAppBox :: KDecl.«inductive» kTApp :: List.nil))).isSome
#guard testAppBox

/-- `Phantom (A : Type) : Type | star : Phantom A` (pos 9)
and `TPhantom : Type | roll : Phantom (TPhantom → Nat) → TPhantom` (pos 10). -/
def kPhantom : KInductive := {
  nlevels := 0
  params := #[.sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

def kTPhantom : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.forallE (.ind 10 0 #[] #[] #[]) natTy]
    ctors := #[{
      ctorNfields := 0, ctorNrecFields := 0,
      ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[]
    }]
  }]
}

def testPhantom : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPhantom :: KDecl.«inductive» kTPhantom :: List.nil))).isSome
#guard testPhantom

/-- Mutual primary block `Even`/`Odd : Type` (`ezero : Even`, `esucc : Odd → Even`, `osucc : Even → Odd`)
plus a theorem computing `count (esucc (osucc ezero)) = 2` via mutual `EvenOdd.rec`. -/
def kEvenOdd : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[], #[]]
  level := lOne
  ctors := #[
    #[
      { ordinary := #[], recursive := #[], targetIndices := #[] },
      { ordinary := #[], recursive := #[{ target := .inl 1, tele := #[], indices := #[] }], targetIndices := #[] }
    ],
    #[
      { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[], indices := #[] }], targetIndices := #[] }
    ]
  ]
  auxSorts := #[]
}

def testMutualPrimary : Bool :=
  let evenTy := KExpr.ind 9 0 #[] #[] #[]
  let oddTy := KExpr.ind 9 1 #[] #[] #[]
  let ezero := KExpr.ctor 9 0 0 #[] #[] #[] #[]
  let osucc (e : KExpr) := KExpr.ctor 9 1 0 #[] #[] #[] #[e]
  let esucc (o : KExpr) := KExpr.ctor 9 0 1 #[] #[] #[] #[o]
  let countExpr (e : KExpr) := KExpr.recr 9 (.inl 0) #[] lOne #[]
    #[.lam evenTy natTy, .lam oddTy natTy]
    #[natZero, .lam oddTy (.lam natTy (natSucc (.bvar 0))), .lam evenTy (.lam natTy (natSucc (.bvar 0)))]
    #[] e
  let nat2 := natSucc (natSucc natZero)
  let thmTy := eqTy lOne natTy (countExpr (esucc (osucc ezero))) nat2
  let thmVal := eqRefl lOne natTy nat2
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kEvenOdd :: KDecl.«theorem» 0 thmTy thmVal :: List.nil))).isSome
#guard testMutualPrimary

/-- Nested-of-nested container:
`Rose (A : Type) : Type | tip : A → Rose A | branch : List (Rose A) → Rose A` (pos 9),
then `BRose : Type | node : Rose BRose → BRose` (pos 10). -/
def kRose : KInductive := {
  nlevels := 0
  params := #[.sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[
    { ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]]
  auxSorts := #[{
    containerPos := 3
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 9 0 #[] #[.bvar 0] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[], #[]] }
    ]
  }]
}

def kBRose : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 10 0 #[] #[] #[]]
    ctors := #[
      { ctorNfields := 1, ctorNrecFields := 0,
        ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] },
      { ctorNfields := 0, ctorNrecFields := 1,
        ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }
    ]
  }]
}

def testNestedOfNested : Bool :=
  (baseEnv?.bind (checkDecls 300 · (KDecl.«inductive» kRose :: KDecl.«inductive» kBRose :: List.nil))).isSome
#guard testNestedOfNested

/-- Structure-η observation on a non-`Prop` structure `Unit : Type | star : Unit`:
`∀ u : Unit, Eq Unit u Unit.star` proved by `fun u => Eq.refl Unit u`.
Proof irrelevance cannot apply (`Unit : Type`); only `structure_eta` discharges `u ≡ Unit.star`. -/
def kUnit : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

def testStructureEta : Bool :=
  let unitTy := KExpr.ind 9 0 #[] #[] #[]
  let unitStar := KExpr.ctor 9 0 0 #[] #[] #[] #[]
  let thmTy := KExpr.forallE unitTy (eqTy lOne unitTy (.bvar 0) unitStar)
  let thmVal := KExpr.lam unitTy (eqRefl lOne unitTy (.bvar 0))
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kUnit :: KDecl.«theorem» 0 thmTy thmVal :: List.nil))).isSome
#guard testStructureEta

/-- Quotient elimination (`Quot.lift` reducing via `quotIota` on `Quot.mk`, plus `Quot.ind`). -/
def testQuotientElim : Bool :=
  let r := KExpr.lam natTy (KExpr.lam natTy trueTy)
  let f := KExpr.lam natTy natZero
  let h := KExpr.lam natTy (KExpr.lam natTy (KExpr.lam trueTy (eqRefl lOne natTy natZero)))
  let qTy := KExpr.quot 6 lOne natTy r
  let q1 := KExpr.quotMk 6 lOne natTy r (natSucc natZero)
  let lifted := KExpr.quotLift 6 lOne lOne natTy r natTy f h q1
  let thmLiftTy := eqTy lOne natTy lifted natZero
  let thmLiftVal := eqRefl lOne natTy natZero
  let thmIndTy := KExpr.forallE qTy trueTy
  let thmIndVal := KExpr.lam qTy (KExpr.quotInd 6 lOne natTy r (.lam qTy trueTy) (.lam natTy trueIntro) (.bvar 0))
  (baseEnv?.bind (checkDecls 200 · (KDecl.«theorem» 0 thmLiftTy thmLiftVal :: KDecl.«theorem» 0 thmIndTy thmIndVal :: List.nil))).isSome
#guard testQuotientElim

/-- K-like reduction on a neutral proof `h : Eq Nat 0 0`:
`∀ h : Eq Nat 0 0, Eq Nat (Eq.rec Nat 0 (fun _ _ => Nat) 1 0 h) 1` proved by `fun _ => Eq.refl Nat 1`.
Because `h` is a neutral variable, ordinary ι cannot fire; only K-like reduction succeeds. -/
def testKLikeReduction : Bool :=
  let eq00 := eqTy lOne natTy natZero natZero
  let mot := KExpr.lam natTy (KExpr.lam (eqTy lOne natTy natZero (.bvar 0)) natTy)
  let nat1 := natSucc natZero
  let recApp := KExpr.recr 5 (.inl 0) #[lOne] lOne #[natTy, natZero] #[mot] #[nat1] #[natZero] (.bvar 0)
  let thmTy := KExpr.forallE eq00 (eqTy lOne natTy recApp nat1)
  let thmVal := KExpr.lam eq00 (eqRefl lOne natTy nat1)
  (baseEnv?.bind (checkDecl 200 · (KDecl.«theorem» 0 thmTy thmVal))).isSome
#guard testKLikeReduction

/-- Universe-polymorphic `Type u` nested inductive (`PolyList.{u}` + `PolyTree.{u} : Type u`)
is accepted because `1 ≤ u + 1` holds at every valuation. -/
def kPolyList : KInductive := {
  nlevels := 1
  params := #[.sort (.succ (.param 0))]
  indices := #[#[]]
  level := .succ (.param 0)
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := .succ (.param 0) }],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[] }],
      targetIndices := #[] }
  ]]
  auxSorts := #[]
}

def kPolyTree : KInductive := {
  nlevels := 1
  params := #[]
  indices := #[#[]]
  level := .succ (.param 0)
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[.param 0]
    params := #[.ind 10 0 #[.param 0] #[] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[], #[]] }
    ]
  }]
}

def testPolyTypeNested : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPolyList :: KDecl.«inductive» kPolyTree :: List.nil))).isSome
#guard testPolyTypeNested

/-! ### Rejected inconsistent / excluded counterexamples
Every negative test verifies:
1. the precursor stream is ACCEPTED (`isSome`),
2. adding the single offending declaration is REJECTED by `checkDecl` (`isNone`),
3. the EXACT rejecting clause fires (e.g. `checkGeneralInductive` passes while
   `checkNestedConsistency` fails, or `checkOrdinaryInductive` / `checkGeneralInductive` fails),
4. a minimal accepted control differing only in the offending feature is ACCEPTED. -/

/-- Helper: verify precursor `pre` is accepted, `bad` is rejected by `checkDecl`, and
`pin kE` holds (isolating the exact rejecting clause). -/
def rejectsPinned (fuel : Nat) (pre : List KDecl) (bad : KDecl) (pin : KEnv → Bool) : Bool :=
  match baseEnv?.bind (checkDecls fuel · pre) with
  | none => false
  | some kE => (checkDecl fuel kE bad).isNone && pin kE

/-- Helper: verify precursor `pre` followed by control `good` is accepted by `checkDecl`. -/
def acceptsAfter (fuel : Nat) (pre : List KDecl) (good : KDecl) : Bool :=
  match baseEnv?.bind (checkDecls fuel · pre) with
  | none => false
  | some kE => (checkDecl fuel kE good).isSome

/-- Counterexample 1: `Neg (A : Type) | mk : (A → False) → Neg A`, then `B | node : Neg B → B`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (negative field). -/
def kNeg : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.bvar 0) (.ind 0 0 #[] #[] #[]), level := lZero }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kBNeg : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

/-- Control 1: flip arrow to positive `Pos (A : Type) | mk : (False → A) → Pos A`. -/
def kPosCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.ind 0 0 #[] #[] #[]) (.bvar 1), level := lOne }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def testNegRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kNeg :: List.nil) (KDecl.«inductive» kBNeg)
    (fun kE => checkGeneralInductive 200 kE kBNeg && !checkNestedConsistency 200 kE kBNeg) &&
  acceptsAfter 200 (KDecl.«inductive» kPosCtrl :: List.nil) (KDecl.«inductive» kBNeg)
#guard testNegRejected

/-- Counterexample 2: `Cont (X : Type) | mk : ((X → Prop) → Prop) → Cont X`, then `C | node : Cont C → C`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (double-negation field). -/
def kCont : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.forallE (.bvar 0) (.sort lZero)) (.sort lZero), level := lOne }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kCCont : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

/-- Control 2: positive field `(Prop → X)` instead of `((X → Prop) → Prop)`. -/
def kContCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.sort lZero) (.bvar 1), level := lOne }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def testContRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kCont :: List.nil) (KDecl.«inductive» kCCont)
    (fun kE => checkGeneralInductive 200 kE kCCont && !checkNestedConsistency 200 kE kCCont) &&
  acceptsAfter 200 (KDecl.«inductive» kContCtrl :: List.nil) (KDecl.«inductive» kCCont)
#guard testContRejected

/-- Counterexample 3: `D (A : Type) | lo | hi | branch : (A → D A) → D A`, then `BD | node : D BD → BD`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (recursive binder mentions `BD`). -/
def kD : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.bvar 0], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kBD : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }
    ]
  }]
}

/-- Control 3: recursive binder is `Nat` instead of `A`. -/
def kDCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[natTy], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def testDRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kD :: List.nil) (KDecl.«inductive» kBD)
    (fun kE => checkGeneralInductive 200 kE kBD && !checkNestedConsistency 200 kE kBD) &&
  acceptsAfter 200 (KDecl.«inductive» kDCtrl :: List.nil) (KDecl.«inductive» kBD)
#guard testDRejected

/-- Counterexample 4: `Stamp (A : Type) : Type → Type | mk : Stamp A A`, then `BStamp | node : Stamp BStamp BStamp → BStamp`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (self-mentioning index). -/
def kStamp : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.sort lOne]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]],
  auxSorts := #[]
}

def kBStamp : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[.ind 10 0 #[] #[] #[]] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

/-- Control 4: target index is `Nat` instead of `A`/`BStamp`. -/
def kStampCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.sort lOne]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[natTy] }]],
  auxSorts := #[]
}

def kBStampCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[natTy] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testStampRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kStamp :: List.nil) (KDecl.«inductive» kBStamp)
    (fun kE => checkGeneralInductive 200 kE kBStamp && !checkNestedConsistency 200 kE kBStamp) &&
  acceptsAfter 200 (KDecl.«inductive» kStampCtrl :: List.nil) (KDecl.«inductive» kBStampCtrl)
#guard testStampRejected

/-- Counterexample 5: `PBox (A : Type) : Prop | mk : A → PBox A`, then `BPBox : Type | leaf : Nat → BPBox | node : PBox BPBox → BPBox`.
Pinned: rejected by both `checkGeneralInductive` (M7: `1 ≤ imax 1 0`) and `checkNestedConsistency` (container level 0). -/
def kPBox : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lZero,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kBPBox : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[{ type := natTy, level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

/-- Control 5: `TBox (A : Type) : Type | mk : A → TBox A` (container level `Type` instead of `Prop`). -/
def kTBoxCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def testPBoxRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kPBox :: List.nil) (KDecl.«inductive» kBPBox)
    (fun kE => !checkGeneralInductive 200 kE kBPBox && !checkNestedConsistency 200 kE kBPBox) &&
  acceptsAfter 200 (KDecl.«inductive» kTBoxCtrl :: List.nil) (KDecl.«inductive» kBPBox)
#guard testPBoxRejected

/-- Counterexample 6: `Big (X : Type) : Type 1 | mk : Type → X → Big X`,
then `Small : Type | base : Small | node : Big Small → Small`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (container level `2 ≤ 1` fails). -/
def kBig : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lTwo,
  ctors := #[#[{
    ordinary := #[{ type := .sort lOne, level := lTwo }, { type := .bvar 1, level := lOne }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kSmall : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 2, ctorNrecFields := 0, ihFieldPos := #[1], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

/-- Control 6: `SmallBox (X : Type) : Type | mk : Nat → X → SmallBox X` (container at level `Type`). -/
def kSmallBoxCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lOne }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def testSmallBigRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kBig :: List.nil) (KDecl.«inductive» kSmall)
    (fun kE => checkGeneralInductive 200 kE kSmall && !checkNestedConsistency 200 kE kSmall) &&
  acceptsAfter 200 (KDecl.«inductive» kSmallBoxCtrl :: List.nil) (KDecl.«inductive» kSmall)
#guard testSmallBigRejected

/-- Counterexample 7: `Bad : Prop → Prop | base : Bad False | flip : Bad (Bad True) → Bad True`.
Pinned: ordinary path (`checkOrdinaryInductive`) rejects self-occurrence in recursive index. -/
def kBad : KInductive := {
  nlevels := 0, params := #[], indices := #[#[.sort lZero]], level := lZero,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[.ind 0 0 #[] #[] #[]] },
    { ordinary := #[],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[.ind 9 0 #[] #[] #[.ind 1 0 #[] #[] #[]]] }],
      targetIndices := #[.ind 1 0 #[] #[] #[]] }
  ]],
  auxSorts := #[]
}

/-- Control 7: `Good : Prop → Prop | base : Good False | step : Good True → Good True`. -/
def kGoodIdxCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[.sort lZero]], level := lZero,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[.ind 0 0 #[] #[] #[]] },
    { ordinary := #[],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[.ind 1 0 #[] #[] #[]] }],
      targetIndices := #[.ind 1 0 #[] #[] #[]] }
  ]],
  auxSorts := #[]
}

def testBadRejected : Bool :=
  rejectsPinned 200 List.nil (KDecl.«inductive» kBad)
    (fun kE => !checkOrdinaryInductive 200 kE kBad) &&
  acceptsAfter 200 List.nil (KDecl.«inductive» kGoodIdxCtrl)
#guard testBadRejected

/-- Counterexample 8: `Evil (X : Type) : (X → Prop) → Type | mk : Evil X (fun _ => True)`,
then `TEvil | node : Evil TEvil (fun _ => True) → TEvil`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (index telescope mentions `TEvil`). -/
def kEvil : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.forallE (.bvar 0) (.sort lZero)]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.lam (.bvar 0) (.ind 1 0 #[] #[] #[])] }]],
  auxSorts := #[]
}

def kTEvil : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.lam (.ind 10 0 #[] #[] #[]) (.ind 1 0 #[] #[] #[])] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

/-- Control 8: index type `(Nat → Prop)` independent of `X`. -/
def kEvilCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.forallE natTy (.sort lZero)]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.lam natTy (.ind 1 0 #[] #[] #[])] }]],
  auxSorts := #[]
}

def kTEvilCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.lam natTy (.ind 1 0 #[] #[] #[])] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testEvilRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kEvil :: List.nil) (KDecl.«inductive» kTEvil)
    (fun kE => checkGeneralInductive 200 kE kTEvil && !checkNestedConsistency 200 kE kTEvil) &&
  acceptsAfter 200 (KDecl.«inductive» kEvilCtrl :: List.nil) (KDecl.«inductive» kTEvilCtrl)
#guard testEvilRejected

/-- Counterexample 9 (a): `BigBranch : Type | leaf | sup : (Type → BigBranch) → BigBranch`.
Pinned: ordinary path (`checkOrdinaryInductive`) rejects oversized recursive binder (`Type : Type 1`). -/
def kBigBranch : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.sort lOne], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

/-- Control 9 (a): binder `Nat : Type 0` fits `imax 1 1 ≤ 1`. -/
def kSmallBranchCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[natTy], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def testBigBranchRejected : Bool :=
  rejectsPinned 200 List.nil (KDecl.«inductive» kBigBranch)
    (fun kE => !checkOrdinaryInductive 200 kE kBigBranch) &&
  acceptsAfter 200 List.nil (KDecl.«inductive» kSmallBranchCtrl)
#guard testBigBranchRejected

/-- Counterexample 9 (b): Nested oversized recursive binder exercising `checkGeneralInductive`'s
`checkKTeleTypesM (some kI.level)` guard (`RecBindersSmall`):
`NestedBigBranch : Type | leaf | sup : (Type → NestedBigBranch) → NestedBigBranch | wrap : List NestedBigBranch → NestedBigBranch`.
Pinned: rejected specifically by `checkGeneralInductive`, while `checkNestedConsistency` alone passes. -/
def kNestedBigBranch : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.sort lOne], indices := #[] }], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 3, sort := 0, nindices := 0, levels := #[], params := #[.ind 9 0 #[] #[] #[]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1], ihTarget := #[.inl 0, .inr 0], ihTele := #[#[], #[]], ihIndices := #[#[], #[]] }
    ]
  }]
}

/-- Control 9 (b): replace binder `Type` with `Nat : Type 0`. -/
def kNestedSmallBranchCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[natTy], indices := #[] }], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := kNestedBigBranch.auxSorts
}

def testNestedBigBranchRejected : Bool :=
  rejectsPinned 200 List.nil (KDecl.«inductive» kNestedBigBranch)
    (fun kE => !checkGeneralInductive 200 kE kNestedBigBranch && checkNestedConsistency 200 kE kNestedBigBranch) &&
  acceptsAfter 200 List.nil (KDecl.«inductive» kNestedSmallBranchCtrl)
#guard testNestedBigBranchRejected

/-- Counterexample 10 (a): `Bool` (pos 9), `Sum (A B : Type) : Type` (pos 10),
`W (A : Type) : Type | roll : Sum (A → Bool) (W A) → W A` (pos 11, ACCEPTED!),
followed by `BW : Type | node : W BW → BW` (pos 12, 1 `W` view, 0 IHs — REJECTED because
following `W.roll`'s recursive target `Sum (BW → Bool) (W BW)` exposes negative `BW → Bool`!).
Pinned: passes `checkGeneralInductive`, fails `checkNestedConsistency`. -/
def kBool : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kSum : KInductive := {
  nlevels := 0, params := #[.sort lOne, .sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[{ type := .bvar 1, level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kW : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 10
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.forallE (.bvar 0) (.ind 9 0 #[] #[] #[]), .ind 11 0 #[] #[.bvar 0] #[]]
    ctors := #[
      { ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }
    ]
  }]
}

/-- Control 10 (a): `WPos (A : Type) : Type | roll : Sum (Bool → A) (WPos A) → WPos A` (positive arrow). -/
def kWPos : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 10
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.forallE (.ind 9 0 #[] #[] #[]) (.bvar 1), .ind 11 0 #[] #[.bvar 0] #[]]
    ctors := #[
      { ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }
    ]
  }]
}

def kBW : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 11
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 12 0 #[] #[] #[]]
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testWTransitiveNegRejected : Bool :=
  rejectsPinned 300
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kW :: List.nil)
    (KDecl.«inductive» kBW)
    (fun kE => checkGeneralInductive 300 kE kBW && !checkNestedConsistency 300 kE kBW) &&
  acceptsAfter 300
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kWPos :: List.nil)
    (KDecl.«inductive» kBW)
#guard testWTransitiveNegRejected

/-- Counterexample 10 (b): Depth-2 nested container rejection.
`W2 (A : Type) : Type | box : W A → W2 A` (pos 12, ACCEPTED; its own auxiliary view points to `W` at pos 11),
then `BW2 : Type | node : W2 BW2 → BW2` (pos 13, REJECTED at depth 2: `W2 BW2` → `W BW2` → `Sum (BW2 → Bool) (W BW2)`).
Control: replacing `W` with `WPos` accepts `BW2` at depth 2. -/
def kW2 : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 11
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.bvar 0]
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def kBW2 : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 12
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 13 0 #[] #[] #[]]
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testW2Depth2NegRejected : Bool :=
  rejectsPinned 400
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kW :: KDecl.«inductive» kW2 :: List.nil)
    (KDecl.«inductive» kBW2)
    (fun kE => checkGeneralInductive 400 kE kBW2 && !checkNestedConsistency 400 kE kBW2) &&
  acceptsAfter 400
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kWPos :: KDecl.«inductive» kW2 :: List.nil)
    (KDecl.«inductive» kBW2)
#guard testW2Depth2NegRejected

/-- Positive test (Part B4, level-zero nested): `PropBox (P : Prop) : Type | mk : P → PropBox P`
and `TProp : Prop | seed : TProp | node : PropBox TProp → TProp` are accepted at level 0,
alongside the level-1 control `TType : Type` using `TBoxCtrl`. -/
def kPropBox : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lZero }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kTProp : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def kTTypeCtrl : KInductive := { kTProp with level := lOne }

def testLevelZeroNestedAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kPropBox :: List.nil) (KDecl.«inductive» kTProp) &&
  acceptsAfter 200 (KDecl.«inductive» kTBoxCtrl :: List.nil) (KDecl.«inductive» kTTypeCtrl)
#guard testLevelZeroNestedAccepted

/-- Positive test (Part B4, `Sort u` nested): universe-polymorphic nested block at `Sort u`
(which admits zero valuation `u := 0`):
`Box.{u} (A : Sort u) : Sort u | mk : A → Box A` and
`PolySortT.{u} : Sort u | node : Box.{u} PolySortT.{u} → PolySortT.{u}` are accepted,
alongside `testPolyTypeNested` (at `Type u = Sort (u + 1)`). -/
def kSortBox : KInductive := {
  nlevels := 1, params := #[.sort (.param 0)], indices := #[#[]], level := .param 0,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := .param 0 }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kPolySortT : KInductive := {
  nlevels := 1, params := #[], indices := #[#[]], level := .param 0,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[.param 0], params := #[.ind 10 0 #[.param 0] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testPolySortZeroNestedAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kSortBox :: List.nil) (KDecl.«inductive» kPolySortT) &&
  testPolyTypeNested
#guard testPolySortZeroNestedAccepted

/-- Positive test (syntactic fast path with `Nat` literals): container `LitBox (A : Type) : Type`
with constructor `mk (x : A) (h : Eq Nat 2 2) : LitBox A`, where `h` contains raw `KExpr.natLit`
(outside `noRecInfer`) and mentions neither the new family nor the child field `x`; then
`LitTree : Type | node : LitBox LitTree → LitTree` is accepted via the syntactic fast path. -/
def kLitBox : KInductive :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  let lit2 := KExpr.natLit 2 2
  { nlevels := 0
    params := #[.sort lOne]
    indices := #[#[]]
    level := lOne
    ctors := #[#[{
      ordinary := #[
        { type := .bvar 0, level := lOne },
        { type := .ind 5 0 #[lOne] #[natTy, lit2] #[lit2], level := lZero }
      ]
      recursive := #[]
      targetIndices := #[]
    }]]
    auxSorts := #[] }

def kLitTree : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 2, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testNestedNatLitFastPath : Bool :=
  let ka : KAccel := { natPos? := some 2 }
  match baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kLitBox :: KDecl.«inductive» kLitTree :: List.nil) ka) with
  | some _ => true
  | none => false
#guard testNestedNatLitFastPath

/-- Exhaustion-bit witness at the declaration boundary: install constructor-free `V : Type`,
then submit constructor-free `T : Type` with two identical auxiliary rows for `V`.
At fuel 1 graph discovery spends its unit on the duplicate and returns `.error true`
(exhaustion, not `.error false` definite rejection); fuel 2 accepts. -/
def kEmptyV : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[]], auxSorts := #[]
}

def kDupAuxT : KInductive :=
  let auxV : KAuxSort := {
    containerPos := 0, sort := 0, nindices := 0, levels := #[], params := #[], ctors := #[]
  }
  { nlevels := 0, params := #[], indices := #[#[]], level := lOne,
    ctors := #[#[]], auxSorts := #[auxV, auxV] }

def testNestedDiscoveryExhaustion : Bool :=
  match checkDeclRes 10 #[] (KDecl.«inductive» kEmptyV) with
  | .ok kE =>
    (match checkDeclRes 1 kE (KDecl.«inductive» kDupAuxT) with
     | .error true => true
     | _ => false) &&
    (match checkDeclRes 2 kE (KDecl.«inductive» kDupAuxT) with
     | .ok _ => true
     | _ => false)
  | .error _ => false
#guard testNestedDiscoveryExhaustion

/-- Declaration-boundary witness (Part B4): nested blocks at `Prop` or `Sort u`
are accepted (`.ok _`) by `checkDeclRes`. -/
def testNestedLevelZeroAcceptedBoundary : Bool :=
  (match baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPropBox :: List.nil)) with
   | some kE =>
     match checkDeclRes 200 kE (KDecl.«inductive» kTProp) with
     | .ok _ => true
     | .error _ => false
   | none => false) &&
  (match baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kSortBox :: List.nil)) with
   | some kE =>
     match checkDeclRes 200 kE (KDecl.«inductive» kPolySortT) with
     | .ok _ => true
     | .error _ => false
   | none => false)
#guard testNestedLevelZeroAcceptedBoundary

/-- Guard A (`idxDomainsIndependent` removed): constructor-free `EmptyIx (A : Type) : A → Type`
advertised at `T` in `T : Type | leaf` is accepted. -/
def kEmptyIx : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.bvar 0]], level := lOne,
  ctors := #[#[]], auxSorts := #[]
}

def kTMovingIdx : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[],
    params := #[.ind 10 0 #[] #[] #[]], ctors := #[]
  }]
}

def testNestedMovingIdxDomainAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kEmptyIx :: List.nil) (KDecl.«inductive» kTMovingIdx)
#guard testNestedMovingIdxDomainAccepted

/-- Guard B (`targetNoHere` avoidance mask removed): `Mark (A : Type) : A → Type | mk (x : A) : Mark A x`
advertised at `T` in `T : Type | leaf` is accepted. -/
def kMark : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.bvar 0]], level := lOne,
  ctors := #[#[{
    ordinary := #[{ type := .bvar 0, level := lOne }],
    recursive := #[],
    targetIndices := #[.bvar 0]
  }]],
  auxSorts := #[]
}

def kTMark : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[],
    params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testNestedTargetKeyChildAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kMark :: List.nil) (KDecl.«inductive» kTMark)
#guard testNestedTargetKeyChildAccepted

/-- Guard C (native `recIdxNoHere` avoidance mask removed): mutual `U (A : Type) : Type` and
constructor-free `D (A : Type) : A → Type` with `U.mk (x : A) (r : D A x)`, and
`T : Type | node : U T → T` advertising `U T`, is accepted. -/
def kUD : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[], #[.bvar 0]], level := lOne,
  ctors := #[
    #[{
      ordinary := #[{ type := .bvar 0, level := lOne }],
      recursive := #[{ target := .inl 1, tele := #[], indices := #[.bvar 0] }],
      targetIndices := #[]
    }],
    #[]
  ],
  auxSorts := #[]
}

def kTUD : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[],
    params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testNestedRecKeyChildAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kUD :: List.nil) (KDecl.«inductive» kTUD)
#guard testNestedRecKeyChildAccepted

/-- Guard D (`NestedPosField.indicesAvoids` removed): `Packet (A : Type) | mk (x : A) (y : EmptyIx A x)`
and `T : Type | node : Packet T → T` advertising `Packet T` is accepted. -/
def kPacket : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[
      { type := .bvar 0, level := lOne },
      { type := .ind 9 0 #[] #[.bvar 1] #[.bvar 0], level := lOne }
    ],
    recursive := #[],
    targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kTPacket : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 10, sort := 0, nindices := 0, levels := #[],
    params := #[.ind 11 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 2, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testNestedPosFieldIdxChildAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kEmptyIx :: KDecl.«inductive» kPacket :: List.nil)
    (KDecl.«inductive» kTPacket)
#guard testNestedPosFieldIdxChildAccepted

/-- Guard E (`paramsUniform` narrowed to primary-targeted advertised views):
`Ph (A : Type) : Type | star` and `Wrap (A : Type) : Type | box : Ph A → Wrap A`;
`T (n : Nat) : Type | leaf` advertising `Wrap (T (Nat.succ n))` with no primary recursive field
targeting it is accepted, while targeting it from a primary recursive field is rejected. -/
def kPh : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kPhWrap : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[{ type := .ind 9 0 #[] #[.bvar 0] #[], level := lOne }],
    recursive := #[],
    targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kTUnusedNonUnif : KInductive :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  let tSuccN := KExpr.ind 11 0 #[] #[.ctor 2 0 1 #[] #[] #[] #[.bvar 0]] #[]
  { nlevels := 0, params := #[natTy], indices := #[#[]], level := lOne,
    ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]],
    auxSorts := #[{
      containerPos := 10, sort := 0, nindices := 0, levels := #[],
      params := #[tSuccN],
      ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
    }] }

def kTUsedNonUnifCtrl : KInductive :=
  { kTUnusedNonUnif with
    ctors := #[#[{
      ordinary := #[],
      recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
      targetIndices := #[]
    }]] }

def testNestedUnusedAuxNonUniformAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kPh :: KDecl.«inductive» kPhWrap :: List.nil)
    (KDecl.«inductive» kTUnusedNonUnif) &&
  rejectsPinned 200 (KDecl.«inductive» kPh :: KDecl.«inductive» kPhWrap :: List.nil)
    (KDecl.«inductive» kTUsedNonUnifCtrl)
    (fun kE => checkGeneralInductive 200 kE kTUsedNonUnifCtrl && !checkNestedConsistency 200 kE kTUsedNonUnifCtrl)
#guard testNestedUnusedAuxNonUniformAccepted

/-! ### Part B4 Tests: Level-Zero (`Prop` / `Sort u`) Nested Inductives -/

/-- Part B4 positive 1: 2-step rank chain at `Prop`:
`PBoxP (P : Prop) : Prop | mk : P → PBoxP P` (pos 9), then
`TPropChain : Prop | node : PBoxP (PBoxP TPropChain) → TPropChain` (pos 10)
with auxiliary sorts `PBoxP (PBoxP TPropChain)` (rank 1) and `PBoxP TPropChain` (rank 0). -/
def kPropBoxP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lZero,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lZero }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kTPropChain : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[
    { containerPos := 9, sort := 0, nindices := 0, levels := #[],
      params := #[.ind 9 0 #[] #[.ind 10 0 #[] #[] #[]] #[]],
      ctors := #[{
        ctorNfields := 1, ctorNrecFields := 0,
        ihFieldPos := #[0], ihTarget := #[.inr 1], ihTele := #[#[]], ihIndices := #[#[]]
      }] },
    { containerPos := 9, sort := 0, nindices := 0, levels := #[],
      params := #[.ind 10 0 #[] #[] #[]],
      ctors := #[{
        ctorNfields := 1, ctorNrecFields := 0,
        ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]]
      }] }
  ]
}

def testZeroRankChainAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kPropBoxP :: List.nil) (KDecl.«inductive» kTPropChain)
#guard testZeroRankChainAccepted

/-- Part B4 positive 2: Nested-of-nested at `Prop`:
`ListP (A : Prop) : Type | nil | cons : A → ListP A → ListP A` (pos 9),
`RoseP (A : Prop) : Prop | mk : A → ListP (RoseP A) → RoseP A` (pos 10, itself nested at `Prop`),
`BRoseP : Prop | mk : RoseP BRoseP → BRoseP` (pos 11, exercising both backed recursive edge
`RoseP BRoseP → ListP (RoseP BRoseP)` and strictly decreasing ordinary edge back). -/
def kListP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := lZero }],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[] }],
      targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kRoseP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[{ type := .bvar 0, level := lZero }],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[],
    params := #[.ind 10 0 #[] #[.bvar 0] #[]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1], ihTarget := #[.inl 0, .inr 0], ihTele := #[#[], #[]], ihIndices := #[#[], #[]] }
    ]
  }]
}

def kBRoseP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[
    { containerPos := 10, sort := 0, nindices := 0, levels := #[],
      params := #[.ind 11 0 #[] #[] #[]],
      ctors := #[{
        ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1], ihTarget := #[.inl 0, .inr 1], ihTele := #[#[], #[]], ihIndices := #[#[], #[]]
      }] },
    { containerPos := 9, sort := 0, nindices := 0, levels := #[],
      params := #[.ind 10 0 #[] #[.ind 11 0 #[] #[] #[]] #[]],
      ctors := #[
        { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
        { ctorNfields := 1, ctorNrecFields := 1,
          ihFieldPos := #[0, 1], ihTarget := #[.inr 0, .inr 1], ihTele := #[#[], #[]], ihIndices := #[#[], #[]] }
      ] }
  ]
}

def testZeroNestedOfNestedAccepted : Bool :=
  acceptsAfter 300 (KDecl.«inductive» kListP :: KDecl.«inductive» kRoseP :: List.nil) (KDecl.«inductive» kBRoseP)
#guard testZeroNestedOfNestedAccepted

/-- Part B4 positive 3: Indexed container and indexed primary block at `Prop`:
`VecP (A : Prop) : Nat → Type` (pos 9), then
`VTP : Nat → Prop | fork : (n : Nat) → VecP (VTP 0) n → VTP n` (pos 10). -/
def kVecP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[natTy]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[natZero] },
    { ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lZero }],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[.bvar 1] }],
      targetIndices := #[natSucc (.bvar 1)] }
  ]],
  auxSorts := #[]
}

def kVTP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[natTy]], level := lZero,
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.bvar 0] }],
    targetIndices := #[.bvar 0]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[],
    params := #[.ind 10 0 #[] #[] #[natZero]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 2, ctorNrecFields := 1,
        ihFieldPos := #[1, 2], ihTarget := #[.inl 0, .inr 0], ihTele := #[#[], #[]],
        ihIndices := #[#[natZero], #[.bvar 2]] }
    ]
  }]
}

def testZeroIndexedNestedAccepted : Bool :=
  acceptsAfter 200 (KDecl.«inductive» kVecP :: List.nil) (KDecl.«inductive» kVTP)
#guard testZeroIndexedNestedAccepted

/-- Part B4 negative 1: Negative occurrence at `Prop` (`NegP (P : Prop) : Prop | mk : (P → False) → NegP P`,
then `TNegP : Prop | mk : NegP TNegP → TNegP`) is definitely rejected (`.error false`). -/
def kNegP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[{ type := .forallE (.bvar 0) (.ind 0 0 #[] #[] #[]), level := lZero }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kTNegP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testZeroNegRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kNegP :: List.nil) (KDecl.«inductive» kTNegP)
    (fun kE => checkGeneralInductive 200 kE kTNegP && !checkNestedConsistency 200 kE kTNegP) &&
  (match baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kNegP :: List.nil)) with
   | some kE =>
     match checkDeclRes 200 kE (KDecl.«inductive» kTNegP) with
     | .error false => true
     | _ => false
   | none => false)
#guard testZeroNegRejected

/-- Part B4 negative 2: Self-mentioning index at `Prop` (`StampP (P : Prop) : Prop → Type | mk : StampP P P`,
then `BStampP : Prop | node : StampP BStampP BStampP → BStampP`) is definitely rejected. -/
def kStampP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[.sort lZero]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]],
  auxSorts := #[]
}

def kBStampP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.ind 10 0 #[] #[] #[]] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testZeroStampRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kStampP :: List.nil) (KDecl.«inductive» kBStampP)
    (fun kE => checkGeneralInductive 200 kE kBStampP && !checkNestedConsistency 200 kE kBStampP)
#guard testZeroStampRejected

/-- Part B4 negative 3: Mismatched `ihTarget` at `Prop` (`TPropBadIh` advertises `.inr 0`
instead of `.inl 0` on `PropBox TPropBadIh`'s ordinary field) is rejected by `checkNestedConsistency`. -/
def kTPropBadIh : KInductive := {
  kTProp with
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inr 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testZeroBadIhTargetRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kPropBox :: List.nil) (KDecl.«inductive» kTPropBadIh)
    (fun kE => !checkNestedConsistency 200 kE kTPropBadIh)
#guard testZeroBadIhTargetRejected

/-- Helper for Part B probe assertions: checks `checkDeclRes`, `checkGeneralInductive`, and
`checkNestedConsistencyRes` on `kI` after precursor declarations `pre`. -/
def checkZeroProbe (fuel : Nat) (pre : List KDecl) (kI : KInductive)
    (expectDecl : Except Bool Unit → Bool)
    (expectGeneral : Bool)
    (expectNested : Except Bool Unit → Bool) : Bool :=
  match baseEnv?.bind (checkDecls fuel · pre) with
  | none => false
  | some kE =>
    let dr := match checkDeclRes fuel kE (KDecl.«inductive» kI) with
      | .ok _ => .ok ()
      | .error b => .error b
    expectDecl dr &&
      (checkGeneralInductive fuel kE kI == expectGeneral) &&
      expectNested (checkNestedConsistencyRes fuel kE kI)

def isOkUnit : Except Bool Unit → Bool | .ok () => true | _ => false
def isRejectedUnit : Except Bool Unit → Bool | .error false => true | _ => false
def isDeclinedUnit : Except Bool Unit → Bool | .error true => true | _ => false

/-- Part B probe P1: load-bearing `targetNoHere` at `Prop`:
`StampPP (A : Prop) : Prop → Prop | mk : StampPP A A` (pos 9), then
`T : Prop | node : StampPP T False → T` (pos 10) is definitely rejected (`.error false`),
whereas the control replacing constructor index `A` with `True` is accepted. -/
def kStampPP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[.sort lZero]], level := lZero,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]],
  auxSorts := #[]
}

def kStampPPCtrl : KInductive := {
  kStampPP with
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[trueTy] }]]
}

def kTStampPP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.ind 0 0 #[] #[] #[]] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testZeroTargetNoHerePinned : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» kStampPP :: List.nil) kTStampPP isRejectedUnit true isRejectedUnit &&
  checkZeroProbe 300 (KDecl.«inductive» kStampPPCtrl :: List.nil) kTStampPP isOkUnit true isOkUnit
#guard testZeroTargetNoHerePinned

/-- Part B probe P2a/P2b: rank failures (self-loop and 2-cycle) on `BRoseP` when `RoseP` omits
either the head `(M8)` slot or the tail `(M8)` slot are declined (`.error true`), not rejected. -/
def kRosePWithSlots (pos : Array Nat) (tgt : Array (Sum Nat Nat)) : KInductive := {
  kRoseP with
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[],
    params := #[.ind 10 0 #[] #[.bvar 0] #[]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := pos, ihTarget := tgt,
        ihTele := pos.map (fun _ => #[]), ihIndices := pos.map (fun _ => #[]) }
    ]
  }]
}

def testZeroRankFailureDeclined : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» kListP :: KDecl.«inductive» (kRosePWithSlots #[1] #[.inr 0]) :: List.nil)
    kBRoseP isDeclinedUnit true isDeclinedUnit &&
  checkZeroProbe 300 (KDecl.«inductive» kListP :: KDecl.«inductive» (kRosePWithSlots #[0] #[.inl 0]) :: List.nil)
    kBRoseP isDeclinedUnit true isDeclinedUnit
#guard testZeroRankFailureDeclined

/-- Part B probe P3: `ContP (X : Prop) : Type | mk : ((X → Prop) → Prop) → ContP X` under
`CP : Prop | mk : ContP CP → CP` is definitely rejected (`.error false`). -/
def kContP1 : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[{ type := .forallE (.forallE (.bvar 0) (.sort lZero)) (.sort lZero), level := lOne }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kCP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testZeroContRejected : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» kContP1 :: List.nil) kCP isRejectedUnit true isRejectedUnit
#guard testZeroContRejected

/-- Part B probe P4: `NegS.{u} (P : Sort u) : Sort u | mk : (P → False) → NegS P` under
`TS.{u} : Sort u | mk : NegS.{u} TS.{u} → TS.{u}` is definitely rejected (`.error false`). -/
def kNegS : KInductive := {
  nlevels := 1, params := #[.sort (.param 0)], indices := #[#[]], level := .param 0,
  ctors := #[#[{
    ordinary := #[{ type := .forallE (.bvar 0) (.ind 0 0 #[] #[] #[]), level := lZero }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kTS : KInductive := {
  nlevels := 1, params := #[], indices := #[#[]], level := .param 0,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[.param 0], params := #[.ind 10 0 #[.param 0] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testZeroSortNegRejected : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» kNegS :: List.nil) kTS isRejectedUnit true isRejectedUnit
#guard testZeroSortNegRejected

/-- Part B probe P7: function-typed child `(Nat → A)` with non-empty IH telescope `[Nat]` at
`Prop` (with IH slot advertised and with IH slot omitted) and `Type` control. -/
def kFunBox (l : FLevel) : KInductive := {
  nlevels := 0, params := #[.sort l], indices := #[#[]], level := l,
  ctors := #[#[{
    ordinary := #[{ type := .forallE natTy (.bvar 1), level := l }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kTF (l : FLevel) (ihPos : Array Nat) : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := l,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{
      ctorNfields := 1, ctorNrecFields := 0,
      ihFieldPos := ihPos, ihTarget := ihPos.map (fun _ => .inl 0),
      ihTele := ihPos.map (fun _ => #[natTy]), ihIndices := ihPos.map (fun _ => #[])
    }]
  }]
}

def testZeroFunBoxIhTeleAccepted : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» (kFunBox lZero) :: List.nil) (kTF lZero #[0]) isOkUnit true isOkUnit &&
  checkZeroProbe 300 (KDecl.«inductive» (kFunBox lZero) :: List.nil) (kTF lZero #[]) isOkUnit true isOkUnit &&
  checkZeroProbe 300 (KDecl.«inductive» (kFunBox lOne) :: List.nil) (kTF lOne #[0]) isOkUnit true isOkUnit
#guard testZeroFunBoxIhTeleAccepted

/-- Part B probe P8: β-specialised dependent function child `FunVec (fun n => T n)` with indexed
primary `T : Nat → Sort l`, non-empty IH telescope `[Nat]`, and IH index `#0`, at `Prop` and `Type`. -/
def kFunVec (l : FLevel) : KInductive := {
  nlevels := 0, params := #[.forallE natTy (.sort l)], indices := #[#[]], level := l,
  ctors := #[#[{
    ordinary := #[{ type := .forallE natTy (.app (.bvar 1) (.bvar 0)), level := l }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kT8 (l : FLevel) : KInductive := {
  nlevels := 0, params := #[], indices := #[#[natTy]], level := l,
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[.bvar 0]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[],
    params := #[.lam natTy (.ind 10 0 #[] #[] #[.bvar 0])],
    ctors := #[{
      ctorNfields := 1, ctorNrecFields := 0,
      ihFieldPos := #[0], ihTarget := #[.inl 0],
      ihTele := #[#[natTy]], ihIndices := #[#[.bvar 0]]
    }]
  }]
}

def testZeroFunVecDependentIhAccepted : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» (kFunVec lZero) :: List.nil) (kT8 lZero) isOkUnit true isOkUnit &&
  checkZeroProbe 300 (KDecl.«inductive» (kFunVec lOne) :: List.nil) (kT8 lOne) isOkUnit true isOkUnit
#guard testZeroFunVecDependentIhAccepted

/-- Part B earlier-mutual test: earlier mutual `Prop` container block
`(A, B) (X : Prop) : Prop` (`A.mk : B X → A X`, `B.mk : X → B X`, pos 9), followed by
`TMutAB : Prop | mk : A (B TMutAB) → TMutAB` (pos 10) with aux sorts `A (B TMutAB)`,
`B (B TMutAB)`, and `B TMutAB`, exercising cross-sort mutual recursion + 2-step rank drop at `Prop`. -/
def kMutABP : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[], #[]], level := lZero,
  ctors := #[
    #[{ ordinary := #[], recursive := #[{ target := .inl 1, tele := #[], indices := #[] }], targetIndices := #[] }],
    #[{ ordinary := #[{ type := .bvar 0, level := lZero }], recursive := #[], targetIndices := #[] }]
  ],
  auxSorts := #[]
}

def kTMutABP : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }],
    targetIndices := #[]
  }]],
  auxSorts := #[
    -- aux 0: A (B TMutABP)
    { containerPos := 9, sort := 0, nindices := 0, levels := #[],
      params := #[.ind 9 1 #[] #[.ind 10 0 #[] #[] #[]] #[]],
      ctors := #[{
        ctorNfields := 0, ctorNrecFields := 1,
        ihFieldPos := #[0], ihTarget := #[.inr 1], ihTele := #[#[]], ihIndices := #[#[]]
      }] },
    -- aux 1: B (B TMutABP)
    { containerPos := 9, sort := 1, nindices := 0, levels := #[],
      params := #[.ind 9 1 #[] #[.ind 10 0 #[] #[] #[]] #[]],
      ctors := #[{
        ctorNfields := 1, ctorNrecFields := 0,
        ihFieldPos := #[0], ihTarget := #[.inr 2], ihTele := #[#[]], ihIndices := #[#[]]
      }] },
    -- aux 2: B TMutABP
    { containerPos := 9, sort := 1, nindices := 0, levels := #[],
      params := #[.ind 10 0 #[] #[] #[]],
      ctors := #[{
        ctorNfields := 1, ctorNrecFields := 0,
        ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]]
      }] }
  ]
}

def testZeroEarlierMutualABTAccepted : Bool :=
  checkZeroProbe 300 (KDecl.«inductive» kMutABP :: List.nil) kTMutABP isOkUnit true isOkUnit
#guard testZeroEarlierMutualABTAccepted

/-! ### Stage 3 Memoisation Cache Test -/

/-- Verifies that `convM` populates and hits `equalCache` (including symmetrically and at
opened lambda body roots, removable check #4), and that `evalM` populates `evalCache`. -/
def testMemoCache : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    let idApp := KExpr.app (.const 7 #[]) natZero
    let lam1 := KExpr.lam natTy (.app (.const 7 #[]) (.bvar 0))
    let lam2 := KExpr.lam natTy (.bvar 0)
    let ρ0 := VEnv.mk #[] List.nil
    match evalM kE {} 0 100 idApp ρ0 Store.empty with
    | .error _ => false
    | .ok (v1, st1) =>
      match evalM kE {} 0 100 natZero ρ0 st1 with
      | .error _ => false
      | .ok (v2, st2) =>
        let (ok1, st3) := convM kE {} 0 100 VCtx.empty v1 v2 st2
        -- Symmetric cache hit with fuel = 1 (insufficient to unfold `idNat` from scratch!)
        let (okSymHit, _) := convM kE {} 0 1 VCtx.empty v2 v1 st3
        match evalM kE {} 0 100 lam1 ρ0 st3 with
        | .error _ => false
        | .ok (vl1, st4) =>
          match evalM kE {} 0 100 lam2 ρ0 st4 with
          | .error _ => false
          | .ok (vl2, st5) =>
            let (okLam, st6) := convM kE {} 0 100 VCtx.empty vl1 vl2 st5
            -- Opened lambda body pair must be cached at depth 1 and hit with fuel = 1
            let (okLamHit, _) := convM kE {} 0 1 VCtx.empty vl2 vl1 st6
            ok1 && okSymHit && okLam && okLamHit &&
              (st6.equalCache.size > 0) && (st6.evalCache.size > 0)
#guard testMemoCache

/-! ### Stage 4 Tests: Partial-Arity Heads, `Nat` Literals, and Generalized Derived Projections -/

/-- Partial-arity named heads (`.head`) and `Nat` literals (`.natLit`):
1. `Nat.succ` as bare `.head (.ctor 2 0 1 #[])` has type `Nat → Nat` and converts to `fun n => Nat.succ n` (η).
2. Applying `.head (.ctor 2 0 1 #[])` to `.natLit 2 2` converts to `.natLit 2 3` and to `succ (succ (succ zero))`.
3. Partial `.head (.ind 4 0 #[])` (Vec) applied to `Nat` then `0` converts to `Vec Nat 0`. -/
def testPartialHeadsAndNatLit : Bool :=
  let ka : KAccel := { natPos? := some 2 }
  let succHead := KExpr.head (.ctor 2 0 1 #[])
  let succLam := KExpr.lam natTy (natSucc (.bvar 0))
  let thmEtaTy := eqTy lOne (KExpr.forallE natTy natTy) succHead succLam
  let thmEtaVal := eqRefl lOne (KExpr.forallE natTy natTy) succLam
  let nat3 := natSucc (natSucc (natSucc natZero))
  let thmLitTy := eqTy lOne natTy (.app succHead (.natLit 2 2)) nat3
  let thmLitVal := eqRefl lOne natTy (.natLit 2 3)
  let vecPart := KExpr.app (.app (.head (.ind 4 0 #[])) natTy) (.natLit 2 0)
  let vecSat := KExpr.ind 4 0 #[] #[natTy] #[natZero]
  let thmVecTy := eqTy lTwo (.sort lOne) vecPart vecSat
  let thmVecVal := eqRefl lTwo (.sort lOne) vecSat
  let ds : List KDecl :=
    KDecl.«theorem» 0 thmEtaTy thmEtaVal ::
    KDecl.«theorem» 0 thmLitTy thmLitVal ::
    KDecl.«theorem» 0 thmVecTy thmVecVal :: List.nil
  (baseEnv?.bind (fun kE => checkDecls 200 kE ds ka)).isSome
#guard testPartialHeadsAndNatLit

/-- Generalized derived projections (`KExpr.proj`):
1. Recursive/nested owner `Tree : Type | node : List Tree → Tree`: projecting field `.inr 0`
   recovers the stored `List Tree`.
2. Prop-masked owner `Masked (P : Prop) : Prop | mk : Nat → P → Masked P`: projecting the
   proof field `.inl 1` is accepted, while projecting the data field `.inl 0` (`Nat : Type`)
   from `Prop` is rejected. -/
def kPUnit : KInductive := {
  nlevels := 1
  params := #[]
  indices := #[#[]]
  level := .param 0
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

def kMasked : KInductive := {
  nlevels := 0
  params := #[.sort lZero]
  indices := #[#[]]
  level := lZero
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lZero }]
    recursive := #[]
    targetIndices := #[]
  }]]
  auxSorts := #[]
}

def testGeneralizedProj : Bool :=
  let ka : KAccel := { punitPos? := some 9 }
  -- pos 9: PUnit, pos 10: Tree (nested)
  let kTree10 : KInductive := {
    kTree with
    auxSorts := #[{
      containerPos := 3, sort := 0, nindices := 0, levels := #[]
      params := #[.ind 10 0 #[] #[] #[]]
      ctors := #[
        { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
        { ctorNfields := 1, ctorNrecFields := 1, ihFieldPos := #[0, 1], ihTarget := #[.inl 0, .inr 0],
          ihTele := #[#[], #[]], ihIndices := #[#[], #[]] }
      ]
    }]
  }
  let treeTy := KExpr.ind 10 0 #[] #[] #[]
  let listTreeTy := KExpr.ind 3 0 #[] #[treeTy] #[]
  let nilT := KExpr.ctor 3 0 0 #[] #[treeTy] #[] #[]
  let leaf := KExpr.ctor 10 0 0 #[] #[] #[] #[nilT]
  let thmTreeProjTy := eqTy lOne listTreeTy (.proj 9 10 0 (.inr 0) leaf) nilT
  let thmTreeProjVal := eqRefl lOne listTreeTy nilT
  let treeOk := (baseEnv?.bind (fun kE =>
    checkDecls 300 kE (KDecl.«inductive» kPUnit :: KDecl.«inductive» kTree10 ::
      KDecl.«theorem» 0 thmTreeProjTy thmTreeProjVal :: List.nil) ka)).isSome
  -- pos 9: PUnit, pos 10: Masked (Prop with Nat and P fields)
  let maskedVal := KExpr.ctor 10 0 0 #[] #[trueTy] #[natZero, trueIntro] #[]
  let goodProjDecl := KDecl.«theorem» 0 trueTy (.proj 9 10 0 (.inl 1) maskedVal)
  let badProjDecl := KDecl.«def» 0 natTy (.proj 9 10 0 (.inl 0) maskedVal)
  let maskedEnv? := baseEnv?.bind (fun kE =>
    checkDecls 200 kE (KDecl.«inductive» kPUnit :: KDecl.«inductive» kMasked :: List.nil) ka)
  let maskedOk := match maskedEnv? with
    | none => false
    | some kE => (checkDecl 200 kE goodProjDecl ka).isSome && (checkDecl 200 kE badProjDecl ka).isNone
  treeOk && maskedOk
#guard testGeneralizedProj

/-! ### Stage 4 Verified Acceleration Test (`verifyNatAdd`: real vs fake `Nat.add`) -/

/-- Verified arithmetic acceleration (`AccelVerify.verifyNatAdd`):
1. Real `Nat.add` (via `Nat.rec`) passes `verifyNatAdd`, activating `addPos?`, and proves `2 + 3 = 5`.
2. Fake `Nat.add := fun _ _ => 0` fails `verifyNatAdd`, leaving `addPos? = none`, so
   `2 + 3 = 5` is REJECTED while `2 + 3 = 0` is ACCEPTED. -/
def testVerifiedNatAdd : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    -- pos 2 is `Nat`, pos 9 will be `Nat.add`
    let addTy : KExpr := .forallE natTy (.forallE natTy natTy)
    let addRealVal : KExpr :=
      .lam natTy (.lam natTy
        (.recr 2 (.inl 0) #[] lOne #[] #[.lam natTy natTy] #[.bvar 1, .lam natTy (.lam natTy (natSucc (.bvar 0)))] #[] (.bvar 0)))
    let addFakeVal : KExpr := .lam natTy (.lam natTy natZero)
    let kaNat : KAccel := { natPos? := some 2 }
    let thm23eq5 : KDecl := KDecl.«theorem» 0
      (eqTy lOne natTy (.app (.app (.const 9 #[]) (.natLit 2 2)) (.natLit 2 3)) (.natLit 2 5))
      (eqRefl lOne natTy (.natLit 2 5))
    let thm23eq0 : KDecl := KDecl.«theorem» 0
      (eqTy lOne natTy (.app (.app (.const 9 #[]) (.natLit 2 2)) (.natLit 2 3)) (.natLit 2 0))
      (eqRefl lOne natTy (.natLit 2 0))
    let realOk := match checkDecl 300 kE (KDecl.«def» 0 addTy addRealVal) kaNat with
      | none => false
      | some kE1 =>
        verifyNatAdd 300 kE1 kaNat 2 9 &&
        (checkDecl 300 kE1 thm23eq5 { kaNat with addPos? := some 9 }).isSome
    let fakeOk := match checkDecl 300 kE (KDecl.«def» 0 addTy addFakeVal) kaNat with
      | none => false
      | some kE1 =>
        !verifyNatAdd 300 kE1 kaNat 2 9 &&
        (checkDecl 300 kE1 thm23eq5 kaNat).isNone &&
        (checkDecl 300 kE1 thm23eq0 kaNat).isSome
    realOk && fakeOk
#guard testVerifiedNatAdd

/-! ### Stage 4 Raw `Export.Decl` Tests: U1–U4, W4 Recursor Checks, Exact Failure Constructors,
Staged Projections, Quotient Admission, Recursor Set & Rules, Fuelled `peelKForalls`,
and Staging Controls -/

def eProp : Export.Expr := .sort .zero
def eType : Export.Expr := .sort (.succ .zero)
def eNat : Export.Expr := .const ``Nat List.nil
def eNatZero : Export.Expr := .const ``Nat.zero List.nil
def eNatSucc : Export.Expr := .const ``Nat.succ List.nil

def failsWith {α : Type} (r : Except Frontend.Failure α) (f : Frontend.Failure) : Bool :=
  match r with
  | .error e => e == f
  | .ok _ => false

def rawNatRecType : Export.Expr :=
  -- (motive : Nat → Sort u) → motive Nat.zero → ((n : Nat) → motive n → motive (Nat.succ n)) → (t : Nat) → motive t
  .forallE (.forallE eNat (.sort (.param `u)))
    (.forallE (.app (.bvar 0) eNatZero)
      (.forallE (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
        (.forallE eNat (.app (.bvar 3) (.bvar 0)))))

def rawNatZeroRhs : Export.Expr :=
  .lam (.forallE eNat (.sort (.param `u)))
    (.lam (.app (.bvar 0) eNatZero)
      (.lam (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
        (.bvar 1)))

def rawNatSuccRhs : Export.Expr :=
  .lam (.forallE eNat (.sort (.param `u)))
    (.lam (.app (.bvar 0) eNatZero)
      (.lam (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
        (.lam eNat
          (.app (.app (.bvar 1) (.bvar 0))
            (.app (.app (.app (.app (.const `Nat.rec (.param `u :: List.nil)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))

def rawNatRec : Export.Recursor := {
  name := `Nat.rec, levelParams := `u :: List.nil, type := rawNatRecType,
  all := ``Nat :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
  rules :=
    { ctor := ``Nat.zero, nfields := 0, rhs := rawNatZeroRhs } ::
    { ctor := ``Nat.succ, nfields := 1, rhs := rawNatSuccRhs } :: List.nil,
  k := false, isUnsafe := false
}

def rawNatDecl : Export.Decl :=
  .inductive
    ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
       all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
       isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
    ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
       induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
     { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
       induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
    (rawNatRec :: List.nil)

/-- Helper: valid single-nullary-constructor `Type` inductive with full recursor & rule. -/
def mkNullaryTypeDecl (tyName ctorName : Lean.Name) : Export.Decl :=
  let eT : Export.Expr := .const tyName List.nil
  let eMk : Export.Expr := .const ctorName List.nil
  let recTy : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.app (.bvar 0) eMk)
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let recRhs : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam (.app (.bvar 0) eMk) (.bvar 0))
  .inductive
    ({ name := tyName, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
       all := tyName :: List.nil, ctors := ctorName :: List.nil, numNested := 0,
       isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
    ({ name := ctorName, levelParams := List.nil, type := eT,
       induct := tyName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
    ({ name := Lean.Name.str tyName "rec", levelParams := `u :: List.nil, type := recTy,
       all := tyName :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
       rules := { ctor := ctorName, nfields := 0, rhs := recRhs } :: List.nil,
       k := false, isUnsafe := false } :: List.nil)

/-- U1: Inductive header visibility before reduction (asserting exact failure constructors).
1. Valid `T : Type | T.mk : T` with `T.rec` is accepted.
2. `T : (let x : T := T.mk; Type)` rejects with `.reject (.unknownName `T)`.
3. `T.mk : (let x : T := T.mk; T)` rejects with `.reject (.unknownName `T.mk)`.
4. `T.rec : (let x := T.rec; <valid rec type>)` rejects with `.reject (.unknownName `T.rec)`.
5. `T : (let x : U := U.u; Type)` (mentioning earlier block) is accepted. -/
def testRawU1Scope : Bool :=
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  let eTrec : Export.Expr := .const `T.rec (.param `u :: List.nil)
  let validTRecTy : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.app (.bvar 0) eTmk)
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let validTRecRhs : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u))) (.lam (.app (.bvar 0) eTmk) (.bvar 0))
  let mkT (tTy mkTy recTy : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := tTy, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := mkTy,
         induct := `T, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := recTy,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `T.mk, nfields := 0, rhs := validTRecRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let okBase := (checkRawDecls 200 (mkT eType eT validTRecTy :: List.nil)).isOk
  let badFormer := failsWith (checkRawDecls 200 (mkT (.letE eT eTmk eType) eT validTRecTy :: List.nil))
    (.reject (.unknownName `T))
  let badCtorLetRet := failsWith (checkRawDecls 200 (mkT eType (.letE eT eTmk eT) validTRecTy :: List.nil))
    (.reject .shape)
  let validTRec1Ty : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.forallE (.const `U List.nil) (.app (.bvar 1) (.app eTmk (.bvar 0))))
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let validTRec1Rhs : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam (.forallE (.const `U List.nil) (.app (.bvar 1) (.app eTmk (.bvar 0))))
        (.lam (.const `U List.nil) (.app (.bvar 1) (.bvar 0))))
  let mkT1 (mkTy : Export.Expr) (isRecFlag : Bool) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := isRecFlag, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := mkTy,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := validTRec1Ty,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `T.mk, nfields := 1, rhs := validTRec1Rhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let uDecl := mkNullaryTypeDecl `U `U.u
  let badCtorField := failsWith
    (checkRawDecls 200 (uDecl :: mkT1 (.forallE (.letE (.const `U List.nil) eTmk (.const `U List.nil)) eT) false :: List.nil))
    (.reject (.unknownName `T.mk))
  let badCtorPost := failsWith
    (checkRawDecls 200 (uDecl :: mkT1 (.forallE (.letE eT eTmk (.const `U List.nil)) eT) true :: List.nil))
    (.reject (.unknownName `T.mk))
  let badRec := failsWith (checkRawDecls 200 (mkT eType eT (.letE validTRecTy eTrec validTRecTy) :: List.nil))
    (.reject (.unknownName `T.rec))
  let okEarlierLet :=
    (checkRawDecls 200
      (uDecl :: mkT (.letE (.const `U List.nil) (.const `U.u List.nil) eType) eT validTRecTy :: List.nil)).isOk
  okBase && badFormer && badCtorLetRet && badCtorField && badCtorPost && badRec && okEarlierLet
#guard testRawU1Scope

/-- U2: `String` acceleration carries its exact sort index in a mutual block (exact failure constructors). -/
def testRawU2StringSort : Bool :=
  let eList (u : Export.Level) (α : Export.Expr) : Export.Expr := .app (.const ``List (u :: List.nil)) α
  let eListNil (u : Export.Level) : Export.Expr := .const ``List.nil (u :: List.nil)
  let eListCons (u : Export.Level) : Export.Expr := .const ``List.cons (u :: List.nil)
  let eChar : Export.Expr := .const ``Char List.nil
  let eCharMk : Export.Expr := .const ``Char.mk List.nil
  let eD : Export.Expr := .const `D List.nil
  let eDmk : Export.Expr := .const `D.mk List.nil
  let eStr : Export.Expr := .const ``String List.nil
  let eStrMk : Export.Expr := .const `String.mk List.nil
  let listRecTy : Export.Expr :=
    -- (α : Type u) → (motive : List α → Sort v) → motive (nil α) →
    --   ((a : α) → (l : List α) → motive l → motive (cons α a l)) → (t : List α) → motive t
    .forallE (.sort (.succ (.param `u)))
      (.forallE (.forallE (eList (.param `u) (.bvar 0)) (.sort (.param `v)))
        (.forallE (.app (.bvar 0) (.app (eListNil (.param `u)) (.bvar 1)))
          (.forallE
            (.forallE (.bvar 2)
              (.forallE (eList (.param `u) (.bvar 3))
                (.forallE (.app (.bvar 3) (.bvar 0))
                  (.app (.bvar 4) (.app (.app (.app (eListCons (.param `u)) (.bvar 5)) (.bvar 2)) (.bvar 1))))))
            (.forallE (eList (.param `u) (.bvar 3)) (.app (.bvar 3) (.bvar 0))))))
  let listNilRhs : Export.Expr :=
    .lam (.sort (.succ (.param `u)))
      (.lam (.forallE (eList (.param `u) (.bvar 0)) (.sort (.param `v)))
        (.lam (.app (.bvar 0) (.app (eListNil (.param `u)) (.bvar 1)))
          (.lam
            (.forallE (.bvar 2)
              (.forallE (eList (.param `u) (.bvar 3))
                (.forallE (.app (.bvar 3) (.bvar 0))
                  (.app (.bvar 4) (.app (.app (.app (eListCons (.param `u)) (.bvar 5)) (.bvar 2)) (.bvar 1))))))
            (.bvar 1))))
  let listConsRhs : Export.Expr :=
    .lam (.sort (.succ (.param `u)))
      (.lam (.forallE (eList (.param `u) (.bvar 0)) (.sort (.param `v)))
        (.lam (.app (.bvar 0) (.app (eListNil (.param `u)) (.bvar 1)))
          (.lam
            (.forallE (.bvar 2)
              (.forallE (eList (.param `u) (.bvar 3))
                (.forallE (.app (.bvar 3) (.bvar 0))
                  (.app (.bvar 4) (.app (.app (.app (eListCons (.param `u)) (.bvar 5)) (.bvar 2)) (.bvar 1))))))
            (.lam (.bvar 3)
              (.lam (eList (.param `u) (.bvar 4))
                (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                  (.app (.app (.app (.app (.app (.const `List.rec (.param `v :: .param `u :: List.nil)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0))))))))
  let listDecl : Export.Decl :=
    .inductive
      ({ name := ``List, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (.sort (.succ (.param `u))),
         numParams := 1, numIndices := 0, all := ``List :: List.nil,
         ctors := ``List.nil :: ``List.cons :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``List.nil, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (eList (.param `u) (.bvar 0)),
         induct := ``List, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } ::
       { name := ``List.cons, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u)))
           (.forallE (.bvar 0)
             (.forallE (eList (.param `u) (.bvar 1)) (eList (.param `u) (.bvar 2)))),
         induct := ``List, cidx := 1, numParams := 1, numFields := 2, isUnsafe := false } :: List.nil)
      ({ name := `List.rec, levelParams := `v :: `u :: List.nil, type := listRecTy,
         all := ``List :: List.nil, numParams := 1, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := ``List.nil, nfields := 0, rhs := listNilRhs } ::
           { ctor := ``List.cons, nfields := 2, rhs := listConsRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let charRecTy : Export.Expr :=
    .forallE (.forallE eChar (.sort (.param `u)))
      (.forallE (.forallE eNat (.forallE eNat (.app (.bvar 2) (.app (.app eCharMk (.bvar 1)) (.bvar 0)))))
        (.forallE eChar (.app (.bvar 2) (.bvar 0))))
  let charRecRhs : Export.Expr :=
    .lam (.forallE eChar (.sort (.param `u)))
      (.lam (.forallE eNat (.forallE eNat (.app (.bvar 2) (.app (.app eCharMk (.bvar 1)) (.bvar 0)))))
        (.lam eNat (.lam eNat (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))
  let charDecl : Export.Decl :=
    .inductive
      ({ name := ``Char, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Char :: List.nil, ctors := ``Char.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Char.mk, levelParams := List.nil, type := .forallE eNat (.forallE eNat eChar),
         induct := ``Char, cidx := 0, numParams := 0, numFields := 2, isUnsafe := false } :: List.nil)
      ({ name := `Char.rec, levelParams := `u :: List.nil, type := charRecTy,
         all := ``Char :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := ``Char.mk, nfields := 2, rhs := charRecRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let charOfNatDecl : Export.Decl :=
    .def { name := ``Char.ofNat, levelParams := List.nil, type := .forallE eNat eChar }
      (.lam eNat (.app (.app eCharMk (.bvar 0)) (.bvar 0))) .safe .opaque
  let mutualDRecTy : Export.Expr :=
    .forallE (.forallE eD (.sort (.param `u)))
      (.forallE (.forallE eStr (.sort (.param `u)))
        (.forallE (.app (.bvar 1) eDmk)
          (.forallE (.app (.bvar 1) eStrMk)
            (.forallE eD (.app (.bvar 4) (.bvar 0))))))
  let mutualStrRecTy : Export.Expr :=
    .forallE (.forallE eD (.sort (.param `u)))
      (.forallE (.forallE eStr (.sort (.param `u)))
        (.forallE (.app (.bvar 1) eDmk)
          (.forallE (.app (.bvar 1) eStrMk)
            (.forallE eStr (.app (.bvar 3) (.bvar 0))))))
  let mutualDRhs : Export.Expr :=
    .lam (.forallE eD (.sort (.param `u)))
      (.lam (.forallE eStr (.sort (.param `u)))
        (.lam (.app (.bvar 1) eDmk)
          (.lam (.app (.bvar 1) eStrMk) (.bvar 1))))
  let mutualStrRhs : Export.Expr :=
    .lam (.forallE eD (.sort (.param `u)))
      (.lam (.forallE eStr (.sort (.param `u)))
        (.lam (.app (.bvar 1) eDmk)
          (.lam (.app (.bvar 1) eStrMk) (.bvar 0))))
  let mutualDStr : Export.Decl :=
    .inductive
      ({ name := `D, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `D :: ``String :: List.nil, ctors := `D.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } ::
       { name := ``String, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `D :: ``String :: List.nil, ctors := `String.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `D.mk, levelParams := List.nil, type := eD,
         induct := `D, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := `String.mk, levelParams := List.nil, type := eStr,
         induct := ``String, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `D.rec, levelParams := `u :: List.nil, type := mutualDRecTy,
         all := `D :: ``String :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 2,
         rules := { ctor := `D.mk, nfields := 0, rhs := mutualDRhs } :: List.nil,
         k := false, isUnsafe := false } ::
       { name := `String.rec, levelParams := `u :: List.nil, type := mutualStrRecTy,
         all := `D :: ``String :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 2,
         rules := { ctor := `String.mk, nfields := 0, rhs := mutualStrRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let base := rawNatDecl :: listDecl :: charDecl :: charOfNatDecl :: mutualDStr :: List.nil
  let fakeOfList : Export.Decl :=
    .def { name := ``String.ofList, levelParams := List.nil,
           type := .forallE (eList .zero eChar) eD }
      (.lam (eList .zero eChar) eDmk) .safe .opaque
  let goodOfList : Export.Decl :=
    .def { name := ``String.ofList, levelParams := List.nil,
           type := .forallE (eList .zero eChar) eStr }
      (.lam (eList .zero eChar) eStrMk) .safe .opaque
  let defD : Export.Decl :=
    .def { name := `d, levelParams := List.nil, type := eD } (.stringLit "") .safe .opaque
  let defS : Export.Decl :=
    .def { name := `s, levelParams := List.nil, type := eStr } (.stringLit "") .safe .opaque
  let fakePreOk := match checkRawDecls 300 (base ++ (fakeOfList :: List.nil)) with
    | .ok st => st.ka.strPos?.isNone
    | .error _ => false
  let fakeLitRej := failsWith (checkRawDecls 300 (base ++ (fakeOfList :: defD :: List.nil))) (.decline .literal)
  let goodLitOk := (checkRawDecls 300 (base ++ (goodOfList :: defS :: List.nil))).isOk
  let goodLitWrongTyRej := failsWith (checkRawDecls 300 (base ++ (goodOfList :: defD :: List.nil))) (.reject .shape)
  fakePreOk && fakeLitRej && goodLitOk && goodLitWrongTyRej
#guard testRawU2StringSort

/-- U3: Recursor universe arity matches large-elimination eligibility (exact failure constructors). -/
def testRawU3RecArity : Bool :=
  let natRecPropTy : Export.Expr :=
    .forallE (.forallE eNat eProp)
      (.forallE (.app (.bvar 0) eNatZero)
        (.forallE (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
          (.forallE eNat (.app (.bvar 3) (.bvar 0)))))
  let goodNatRecUse : Export.Decl :=
    .def { name := `okNatRec, levelParams := List.nil, type := natRecPropTy }
      (.const `Nat.rec (.zero :: List.nil)) .safe .opaque
  let badNatRecUse : Export.Decl :=
    .def { name := `badNatRec, levelParams := List.nil, type := natRecPropTy }
      (.const `Nat.rec List.nil) .safe .opaque
  let eOr : Export.Expr := .const `Or List.nil
  let eOrInl : Export.Expr := .const `Or.inl List.nil
  let eOrInr : Export.Expr := .const `Or.inr List.nil
  let orRecTy : Export.Expr :=
    .forallE eProp (.forallE eProp
      (.forallE (.forallE (.app (.app eOr (.bvar 1)) (.bvar 0)) eProp)
        (.forallE (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eOrInl (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE (.forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app eOrInr (.bvar 4)) (.bvar 3)) (.bvar 0))))
            (.forallE (.app (.app eOr (.bvar 4)) (.bvar 3))
              (.app (.bvar 3) (.bvar 0)))))))
  let orInlRhs : Export.Expr :=
    .lam eProp (.lam eProp
      (.lam (.forallE (.app (.app eOr (.bvar 1)) (.bvar 0)) eProp)
        (.lam (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eOrInl (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.lam (.forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app eOrInr (.bvar 4)) (.bvar 3)) (.bvar 0))))
            (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))))))
  let orInrRhs : Export.Expr :=
    .lam eProp (.lam eProp
      (.lam (.forallE (.app (.app eOr (.bvar 1)) (.bvar 0)) eProp)
        (.lam (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eOrInl (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.lam (.forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app eOrInr (.bvar 4)) (.bvar 3)) (.bvar 0))))
            (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0)))))))
  let orDecl : Export.Decl :=
    .inductive
      ({ name := `Or, levelParams := List.nil, type := .forallE eProp (.forallE eProp eProp),
         numParams := 2, numIndices := 0, all := `Or :: List.nil, ctors := `Or.inl :: `Or.inr :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Or.inl, levelParams := List.nil,
         type := .forallE eProp (.forallE eProp (.forallE (.bvar 1) (.app (.app eOr (.bvar 2)) (.bvar 1)))),
         induct := `Or, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false } ::
       { name := `Or.inr, levelParams := List.nil,
         type := .forallE eProp (.forallE eProp (.forallE (.bvar 0) (.app (.app eOr (.bvar 2)) (.bvar 1)))),
         induct := `Or, cidx := 1, numParams := 2, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Or.rec, levelParams := List.nil, type := orRecTy,
         all := `Or :: List.nil, numParams := 2, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := `Or.inl, nfields := 1, rhs := orInlRhs } ::
           { ctor := `Or.inr, nfields := 1, rhs := orInrRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let goodOrRecUse : Export.Decl :=
    .def { name := `okOrRec, levelParams := List.nil, type := orRecTy }
      (.const `Or.rec List.nil) .safe .opaque
  let badOrRecUse : Export.Decl :=
    .def { name := `badOrRec, levelParams := List.nil, type := orRecTy }
      (.const `Or.rec (.zero :: List.nil)) .safe .opaque
  (checkRawDecls 200 (rawNatDecl :: goodNatRecUse :: List.nil)).isOk &&
  failsWith (checkRawDecls 200 (rawNatDecl :: badNatRecUse :: List.nil)) (.reject .arity) &&
  (checkRawDecls 200 (orDecl :: goodOrRecUse :: List.nil)).isOk &&
  failsWith (checkRawDecls 200 (orDecl :: badOrRecUse :: List.nil)) (.reject .arity)
#guard testRawU3RecArity

/-- U4: Reserved `Nat`/`Bool` constructor names and order are enforced at declaration time (§13),
and literal acceleration activates only for canonical `Nat`/`Bool` (never for an unrelated `MyNat`). -/
def testRawU4CtorNames : Bool :=
  let eZ : Export.Expr := .const `Nat.z List.nil
  let eS : Export.Expr := .const `Nat.s List.nil
  let fakeNatRecTy : Export.Expr :=
    .forallE (.forallE eNat (.sort (.param `u)))
      (.forallE (.app (.bvar 0) eZ)
        (.forallE (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
          (.forallE eNat (.app (.bvar 3) (.bvar 0)))))
  let fakeNatZRhs : Export.Expr :=
    .lam (.forallE eNat (.sort (.param `u)))
      (.lam (.app (.bvar 0) eZ)
        (.lam (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
          (.bvar 1)))
  let fakeNatSRhs : Export.Expr :=
    .lam (.forallE eNat (.sort (.param `u)))
      (.lam (.app (.bvar 0) eZ)
        (.lam (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
          (.lam eNat
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const `Nat.rec (.param `u :: List.nil)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))
  let fakeNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := `Nat.z :: `Nat.s :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Nat.z, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := `Nat.s, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Nat.rec, levelParams := `u :: List.nil, type := fakeNatRecTy,
         all := ``Nat :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := `Nat.z, nfields := 0, rhs := fakeNatZRhs } ::
           { ctor := `Nat.s, nfields := 1, rhs := fakeNatSRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let eMyNat : Export.Expr := .const `MyNat List.nil
  let myNat : Export.Decl :=
    .inductive
      ({ name := `MyNat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `MyNat :: List.nil, ctors := `MyNat.z :: `MyNat.s :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `MyNat.z, levelParams := List.nil, type := eMyNat,
         induct := `MyNat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := `MyNat.s, levelParams := List.nil, type := .forallE eMyNat eMyNat,
         induct := `MyNat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let defZeroLit : Export.Decl :=
    .def { name := `n, levelParams := List.nil, type := eNat } (.natLit 0) .safe .opaque
  let defMyNatLit : Export.Decl :=
    .def { name := `n, levelParams := List.nil, type := eMyNat } (.natLit 0) .safe .opaque
  let fakeNatRej := failsWith (checkRawDecls 200 (fakeNat :: List.nil)) (.reject .shape)
  let myNatNoAccel := match checkRawDecls 200 (myNat :: List.nil) with
    | .ok st => st.ka.natPos?.isNone
    | .error _ => false
  let myNatLitRej := failsWith (checkRawDecls 200 (myNat :: defMyNatLit :: List.nil)) (.reject .shape)
  let realNatLitOk := (checkRawDecls 200 (rawNatDecl :: defZeroLit :: List.nil)).isOk
  let eBool : Export.Expr := .const ``Bool List.nil
  let mkBoolDecl (c0 c1 : Lean.Name) : Export.Decl :=
    let ec0 : Export.Expr := .const c0 List.nil
    let ec1 : Export.Expr := .const c1 List.nil
    let bRecTy : Export.Expr :=
      .forallE (.forallE eBool (.sort (.param `u)))
        (.forallE (.app (.bvar 0) ec0)
          (.forallE (.app (.bvar 1) ec1)
            (.forallE eBool (.app (.bvar 3) (.bvar 0)))))
    let bRhs0 : Export.Expr :=
      .lam (.forallE eBool (.sort (.param `u)))
        (.lam (.app (.bvar 0) ec0) (.lam (.app (.bvar 1) ec1) (.bvar 1)))
    let bRhs1 : Export.Expr :=
      .lam (.forallE eBool (.sort (.param `u)))
        (.lam (.app (.bvar 0) ec0) (.lam (.app (.bvar 1) ec1) (.bvar 0)))
    .inductive
      ({ name := ``Bool, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Bool :: List.nil, ctors := c0 :: c1 :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := c0, levelParams := List.nil, type := eBool,
         induct := ``Bool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := c1, levelParams := List.nil, type := eBool,
         induct := ``Bool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `Bool.rec, levelParams := `u :: List.nil, type := bRecTy,
         all := ``Bool :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := c0, nfields := 0, rhs := bRhs0 } ::
           { ctor := c1, nfields := 0, rhs := bRhs1 } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let swappedBool := mkBoolDecl ``Bool.true ``Bool.false
  let realBool := mkBoolDecl ``Bool.false ``Bool.true
  let swappedBoolRej := failsWith (checkRawDecls 200 (swappedBool :: List.nil)) (.reject .shape)
  let realBoolAccel := match checkRawDecls 200 (realBool :: List.nil) with
    | .ok st => st.ka.boolPos? == some 1
    | .error _ => false
  fakeNatRej && myNatNoAccel && myNatLitRej && realNatLitOk && swappedBoolRej && realBoolAccel
#guard testRawU4CtorNames

/-- W4: Exported recursor types and rules are checked against the kernel's recursor (including
through the permutation wrapper for interleaved constructor fields). -/
def testRawW4RecursorType : Bool :=
  let forgedNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ rawNatRec with type := .forallE eNat eNat } :: List.nil)
  let forgedNatRej := failsWith (checkRawDecls 200 (forgedNat :: List.nil)) (.reject .shape)
  let ePair : Export.Expr := .const `Pair List.nil
  let ePairMk : Export.Expr := .const `Pair.mk List.nil
  let pairRecTy : Export.Expr :=
    -- (α : Type) → (motive : Pair α → Sort u) →
    --   ((p : Pair α) → (a : α) → motive p → motive (Pair.mk α p a)) → (t : Pair α) → motive t
    .forallE eType
      (.forallE (.forallE (.app ePair (.bvar 0)) (.sort (.param `u)))
        (.forallE
          (.forallE (.app ePair (.bvar 1))
            (.forallE (.bvar 2)
              (.forallE (.app (.bvar 2) (.bvar 1))
                (.app (.bvar 3) (.app (.app (.app ePairMk (.bvar 4)) (.bvar 2)) (.bvar 1))))))
          (.forallE (.app ePair (.bvar 2))
            (.app (.bvar 2) (.bvar 0)))))
  let pairRuleRhs : Export.Expr :=
    .lam eType
      (.lam (.forallE (.app ePair (.bvar 0)) (.sort (.param `u)))
        (.lam
          (.forallE (.app ePair (.bvar 1))
            (.forallE (.bvar 2)
              (.forallE (.app (.bvar 2) (.bvar 1))
                (.app (.bvar 3) (.app (.app (.app ePairMk (.bvar 4)) (.bvar 2)) (.bvar 1))))))
          (.lam (.app ePair (.bvar 2))
            (.lam (.bvar 3)
              (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                (.app (.app (.app (.app (.const `Pair.rec (.param `u :: List.nil)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))))))
  let mkPair (recTy : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `Pair, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `Pair :: List.nil, ctors := `Pair.mk :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Pair.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.app ePair (.bvar 0)) (.forallE (.bvar 1) (.app ePair (.bvar 2)))),
         induct := `Pair, cidx := 0, numParams := 1, numFields := 2, isUnsafe := false } :: List.nil)
      ({ name := `Pair.rec, levelParams := `u :: List.nil, type := recTy,
         all := `Pair :: List.nil, numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `Pair.mk, nfields := 2, rhs := pairRuleRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let pairCanonRecTy : Export.Expr :=
    -- Near-miss canonical minor order: (a : α) → (p : Pair α) → motive p → motive (Pair.mk α p a)
    .forallE eType
      (.forallE (.forallE (.app ePair (.bvar 0)) (.sort (.param `u)))
        (.forallE
          (.forallE (.bvar 1)
            (.forallE (.app ePair (.bvar 2))
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.app (.app ePairMk (.bvar 4)) (.bvar 1)) (.bvar 2))))))
          (.forallE (.app ePair (.bvar 2))
            (.app (.bvar 2) (.bvar 0)))))
  let pairOk := (checkRawDecls 300 (mkPair pairRecTy :: List.nil)).isOk
  let pairBadRec := failsWith (checkRawDecls 300 (mkPair (.forallE eType eType) :: List.nil)) (.reject .shape)
  let pairCanonMinorRej := failsWith (checkRawDecls 300 (mkPair pairCanonRecTy :: List.nil)) (.reject .shape)
  forgedNatRej && pairOk && pairBadRec && pairCanonMinorRej
#guard testRawW4RecursorType

/-- Extra-constructor witness pinned directly via `checkIndShapePost` and
fuelled raw WHNF termination witness (`Ω`). -/
def testRawShapePinAndFuel : Bool :=
  let falseTy : Export.InductiveType :=
    { name := `False, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
      all := `False :: List.nil, ctors := List.nil, numNested := 0,
      isRec := false, isReflexive := false, isUnsafe := false }
  let falseRec : Export.Recursor := {
    name := `False.rec, levelParams := `u :: List.nil,
    type := .forallE (.forallE (.const `False List.nil) (.sort (.param `u)))
      (.forallE (.const `False List.nil) (.app (.bvar 1) (.bvar 0))),
    all := `False :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0,
    rules := List.nil, k := false, isUnsafe := false
  }
  let kIFalse : KInductive :=
    { nlevels := 0, params := #[], indices := #[#[]], level := .zero, ctors := #[#[]], auxSorts := #[] }
  let kIFake : KInductive :=
    { nlevels := 0, params := #[], indices := #[#[]], level := .zero,
      ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]], auxSorts := #[] }
  let st0 := RawState.initial 200
  let stMidTrue : RawState := {
    st0 with
    kE := st0.kE.push (.inductive kIFalse)
    table := (st0.table.insert `False (.ind 1 0)).insert `False.rec (.recr 1 (.inl 0) #[#[]])
  }
  let stMidFake : RawState := {
    st0 with
    kE := st0.kE.push (.inductive kIFake)
    table := (st0.table.insert `False (.ind 1 0)).insert `False.rec (.recr 1 (.inl 0) #[#[#[]]])
  }
  let boundRec := (`False.rec, Sum.inl 0) :: List.nil
  let shapeTrueOk := (checkIndShapePost stMidTrue 1 kIFalse falseTy #[] (falseTy :: List.nil) List.nil (falseRec :: List.nil) boundRec).isOk
  let shapeFakeRej := failsWith
    (checkIndShapePost stMidFake 1 kIFake falseTy #[] (falseTy :: List.nil) List.nil (falseRec :: List.nil) boundRec)
    (.reject .shape)
  let omega : Export.Expr :=
    let selfApp := Export.Expr.lam eType (.app (.bvar 0) (.bvar 0))
    .app selfApp selfApp
  let omegaDecl : Export.Decl :=
    .inductive
      ({ name := `Omega, levelParams := List.nil, type := omega, numParams := 0, numIndices := 0,
         all := `Omega :: List.nil, ctors := List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let omegaRej := failsWith (checkRawDecls 20 (omegaDecl :: List.nil)) (.reject .shape)
  shapeTrueOk && shapeFakeRej && omegaRej
#guard testRawShapePinAndFuel

/-- Staged self-projection checks: projections targeting the block being declared are rejected
in both constructor signatures and recursor signatures.
1. Interleaved ctor: `T.mk : let f : T → Nat := fun t => proj T 0 t; T → Nat → T` → `.reject .positivity`.
2. Prop-field ctor: `T.mk : let f : T → Prop := fun t => proj T 0 t; Prop → T` → `.reject .positivity`.
3. Recursor: `T.rec` with `let f : T → Prop := fun t => proj T 0 t; <valid rec type>` → ``.reject (.unknownName `T)``.
4. Control: same `T : Type | T.mk : Prop → T` without self-projection accepts, and projecting
   field 0 in a subsequent `def` accepts. -/
def testRawStagedProjRejected : Bool :=
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  -- Interleaved `T → Nat → T` with `proj T 0` typed as `Nat`
  let interleavedCtorTy : Export.Expr :=
    .letE (.forallE eT eNat) (.lam eT (.proj `T 0 (.bvar 0)))
      (.forallE eT (.forallE eNat eT))
  let interleavedRecTy : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE
        (.forallE eT (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 1))
          (.app (.bvar 3) (.app (.app eTmk (.bvar 2)) (.bvar 1))))))
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let interleavedRecRhs : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam
        (.forallE eT (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 1))
          (.app (.bvar 3) (.app (.app eTmk (.bvar 2)) (.bvar 1))))))
        (.lam eT (.lam eNat
          (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
            (.app (.app (.app (.const `T.rec (.param `u :: List.nil)) (.bvar 3)) (.bvar 2)) (.bvar 1))))))
  let interleavedDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := interleavedCtorTy,
         induct := `T, cidx := 0, numParams := 0, numFields := 2, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := interleavedRecTy,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `T.mk, nfields := 2, rhs := interleavedRecRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let interleavedProjRej := failsWith (checkRawDecls 300 (rawNatDecl :: interleavedDecl :: List.nil)) (.reject .positivity)
  -- `T : Type | T.mk : Prop → T` with `proj T 0` in ctor or rec type
  let validRecTy : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.forallE eProp (.app (.bvar 1) (.app eTmk (.bvar 0))))
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let validRecRhs : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam (.forallE eProp (.app (.bvar 1) (.app eTmk (.bvar 0))))
        (.lam eProp (.app (.bvar 1) (.bvar 0))))
  let mkBoxT (ctorTy recTy : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := ctorTy,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := recTy,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `T.mk, nfields := 1, rhs := validRecRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let projLet (body : Export.Expr) : Export.Expr :=
    .letE (.forallE eT eProp) (.lam eT (.proj `T 0 (.bvar 0))) body
  let propFieldCtorProjRej := failsWith (checkRawDecls 300 (mkBoxT (projLet (.forallE eProp eT)) validRecTy :: List.nil))
    (.reject .positivity)
  let propFieldRecProjRej := failsWith (checkRawDecls 300 (mkBoxT (.forallE eProp eT) (projLet validRecTy) :: List.nil))
    (.reject (.unknownName `T))
  let postProjDef : Export.Decl :=
    .def { name := `get0, levelParams := List.nil, type := .forallE eT eProp }
      (.lam eT (.proj `T 0 (.bvar 0))) .safe .opaque
  let controlOk := (checkRawDecls 300 (mkBoxT (.forallE eProp eT) validRecTy :: postProjDef :: List.nil)).isOk
  interleavedProjRej && propFieldCtorProjRej && propFieldRecProjRej && controlOk
#guard testRawStagedProjRejected

/-- Quotient admission enforces prescribed names (`Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`), predecessor scope (no self-reference in `Quot`'s own type), and required
prerequisites (`Quot.mk` before `Quot.lift`/`Quot.ind`). -/
def testRawQuotAdmission : Bool :=
  let eEq (u : Export.Level) : Export.Expr := .const `Eq (u :: List.nil)
  let eEqRefl (u : Export.Level) : Export.Expr := .const `Eq.refl (u :: List.nil)
  let eqRecTy : Export.Expr :=
    -- {u, u_1} (α : Sort u_1) → (a : α) → (motive : (b : α) → Eq α a b → Sort u) →
    --   motive a (Eq.refl α a) → (b : α) → (t : Eq α a b) → motive b t
    .forallE (.sort (.param `u_1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1) (.forallE (.app (.app (.app (eEq (.param `u_1)) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param `u))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (eEqRefl (.param `u_1)) (.bvar 2)) (.bvar 1)))
            (.forallE (.bvar 3)
              (.forallE (.app (.app (.app (eEq (.param `u_1)) (.bvar 4)) (.bvar 3)) (.bvar 0))
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))
  let eqReflRhs : Export.Expr :=
    .lam (.sort (.param `u_1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1) (.forallE (.app (.app (.app (eEq (.param `u_1)) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param `u))))
          (.lam (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (eEqRefl (.param `u_1)) (.bvar 2)) (.bvar 1)))
            (.bvar 0))))
  let eqDecl : Export.Decl :=
    .inductive
      ({ name := `Eq, levelParams := `u_1 :: List.nil,
         type := .forallE (.sort (.param `u_1)) (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)),
         numParams := 2, numIndices := 1, all := `Eq :: List.nil, ctors := `Eq.refl :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Eq.refl, levelParams := `u_1 :: List.nil,
         type := .forallE (.sort (.param `u_1)) (.forallE (.bvar 0)
           (.app (.app (.app (eEq (.param `u_1)) (.bvar 1)) (.bvar 0)) (.bvar 0))),
         induct := `Eq, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `Eq.rec, levelParams := `u :: `u_1 :: List.nil, type := eqRecTy,
         all := `Eq :: List.nil, numParams := 2, numIndices := 1, numMotives := 1, numMinors := 1,
         rules := { ctor := `Eq.refl, nfields := 0, rhs := eqReflRhs } :: List.nil,
         k := true, isUnsafe := false } :: List.nil)
  let eQuot (u : Export.Level) : Export.Expr := .const `Quot (u :: List.nil)
  let eQuotMk (u : Export.Level) : Export.Expr := .const `Quot.mk (u :: List.nil)
  let quotTy : Export.Expr :=
    .forallE (.sort (.param `u)) (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)) (.sort (.param `u)))
  let quotMkTy : Export.Expr :=
    .forallE (.sort (.param `u))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp))
        (.forallE (.bvar 1) (.app (.app (eQuot (.param `u)) (.bvar 2)) (.bvar 1))))
  let quotLiftTy : Export.Expr :=
    .forallE (.sort (.param `u))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp))
        (.forallE (.sort (.param `v))
          (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE
              (.forallE (.bvar 3) (.forallE (.bvar 4)
                (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                  (.app (.app (.app (eEq (.param `v)) (.bvar 4)) (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1))))))
              (.forallE (.app (.app (eQuot (.param `u)) (.bvar 4)) (.bvar 3)) (.bvar 3))))))
  let quotIndTy : Export.Expr :=
    .forallE (.sort (.param `u))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp))
        (.forallE (.forallE (.app (.app (eQuot (.param `u)) (.bvar 1)) (.bvar 0)) eProp)
          (.forallE (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app (eQuotMk (.param `u)) (.bvar 3)) (.bvar 2)) (.bvar 0))))
            (.forallE (.app (.app (eQuot (.param `u)) (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))
  let dQuot : Export.Decl := .quot { name := `Quot, levelParams := `u :: List.nil, type := quotTy } .type
  let dQuotSelfRef : Export.Decl :=
    .quot { name := `Quot, levelParams := `u :: List.nil, type := .letE quotTy (eQuot (.param `u)) quotTy } .type
  let dFakeQuot : Export.Decl := .quot { name := `FakeQuot, levelParams := `u :: List.nil, type := quotTy } .type
  let dQuotMk : Export.Decl := .quot { name := `Quot.mk, levelParams := `u :: List.nil, type := quotMkTy } .ctor
  let dQuotLift : Export.Decl := .quot { name := `Quot.lift, levelParams := `u :: `v :: List.nil, type := quotLiftTy } .lift
  let dQuotInd : Export.Decl := .quot { name := `Quot.ind, levelParams := `u :: List.nil, type := quotIndTy } .ind
  let selfRefRej := failsWith (checkRawDecls 300 (eqDecl :: dQuotSelfRef :: List.nil))
    (.reject (.unknownName `Quot))
  let fakeNameRej := failsWith (checkRawDecls 300 (eqDecl :: dFakeQuot :: List.nil))
    (.reject .shape)
  let liftBeforeMkRej := failsWith (checkRawDecls 300 (eqDecl :: dQuot :: dQuotLift :: List.nil))
    (.reject .shape)
  let indBeforeMkNameRej := failsWith (checkRawDecls 300 (eqDecl :: dQuot :: dQuotInd :: List.nil))
    (.reject (.unknownName `Quot.mk))
  let dQuotIndStub : Export.Decl := .quot { name := `Quot.ind, levelParams := `u :: List.nil, type := eProp } .ind
  let indBeforeMkPrereqRej := failsWith (checkRawDecls 300 (eqDecl :: dQuot :: dQuotIndStub :: List.nil))
    (.reject .shape)
  let fullOk := (checkRawDecls 300 (eqDecl :: dQuot :: dQuotMk :: dQuotLift :: dQuotInd :: List.nil)).isOk
  selfRefRej && fakeNameRej && liftBeforeMkRej && indBeforeMkNameRej && indBeforeMkPrereqRej && fullOk
#guard testRawQuotAdmission

/-- Recursors require the exact kernel recursor set and checked computation rules.
1. Mutual `A : Type | A.mk : B → A` and `B : Type | B.base : B` supplying only `A.rec` → `.reject .shape`.
2. Same mutual block supplying both `A.rec` and `B.rec` with valid rules → `.ok`.
3. `Nat` with modified `Nat.zero` rule RHS → `.reject .shape`. -/
def testRawRecSetAndRules : Bool :=
  let eA : Export.Expr := .const `A List.nil
  let eB : Export.Expr := .const `B List.nil
  let eAmk : Export.Expr := .const `A.mk List.nil
  let eBbase : Export.Expr := .const `B.base List.nil
  let mkRecTy (target : Export.Expr) (mIdx : Nat) : Export.Expr :=
    -- (mA : A → Sort u) (mB : B → Sort u)
    -- (hA : (b : B) → mB b → mA (A.mk b)) (hB : mB B.base) (t : target) → m_target t
    .forallE (.forallE eA (.sort (.param `u)))
      (.forallE (.forallE eB (.sort (.param `u)))
        (.forallE (.forallE eB (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eAmk (.bvar 1)))))
          (.forallE (.app (.bvar 1) eBbase)
            (.forallE target (.app (.bvar mIdx) (.bvar 0))))))
  let aRuleRhs : Export.Expr :=
    .lam (.forallE eA (.sort (.param `u)))
      (.lam (.forallE eB (.sort (.param `u)))
        (.lam (.forallE eB (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eAmk (.bvar 1)))))
          (.lam (.app (.bvar 1) eBbase)
            (.lam eB
              (.app (.app (.bvar 2) (.bvar 0))
                (.app (.app (.app (.app (.app (.const `B.rec (.param `u :: List.nil)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))
  let bRuleRhs : Export.Expr :=
    .lam (.forallE eA (.sort (.param `u)))
      (.lam (.forallE eB (.sort (.param `u)))
        (.lam (.forallE eB (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eAmk (.bvar 1)))))
          (.lam (.app (.bvar 1) eBbase)
            (.bvar 0))))
  let recA : Export.Recursor := {
    name := `A.rec, levelParams := `u :: List.nil, type := mkRecTy eA 4,
    all := `A :: `B :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 2,
    rules := { ctor := `A.mk, nfields := 1, rhs := aRuleRhs } :: List.nil,
    k := false, isUnsafe := false
  }
  let recB : Export.Recursor := {
    name := `B.rec, levelParams := `u :: List.nil, type := mkRecTy eB 3,
    all := `A :: `B :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 2,
    rules := { ctor := `B.base, nfields := 0, rhs := bRuleRhs } :: List.nil,
    k := false, isUnsafe := false
  }
  let mkAB (recs : List Export.Recursor) : Export.Decl :=
    .inductive
      ({ name := `A, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `A :: `B :: List.nil, ctors := `A.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } ::
       { name := `B, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `A :: `B :: List.nil, ctors := `B.base :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `A.mk, levelParams := List.nil, type := .forallE eB eA,
         induct := `A, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } ::
       { name := `B.base, levelParams := List.nil, type := eB,
         induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      recs
  let omittedBRej := failsWith (checkRawDecls 300 (mkAB (recA :: List.nil) :: List.nil)) (.reject .shape)
  let fullABOk := (checkRawDecls 300 (mkAB (recA :: recB :: List.nil) :: List.nil)).isOk
  -- Wrong rule test (`twist (motive Nat.zero) hz`): same type as the canonical zero rule
  -- RHS, fails specifically on conversion against the kernel ι-rule. (This does not test the
  -- self-redex `fun M hz hs => Nat.rec M hz hs Nat.zero`, which passes conversion by reflexivity
  -- as documented in `Raw.lean`.)
  let twistAx : Export.Decl :=
    .axiom { name := `twist, levelParams := `u :: List.nil,
             type := .forallE (.sort (.param `u)) (.forallE (.bvar 0) (.bvar 1)) } false
  let badNatZeroRhs : Export.Expr :=
    .lam (.forallE eNat (.sort (.param `u)))
      (.lam (.app (.bvar 0) eNatZero)
        (.lam (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
          (.app (.app (.const `twist (.param `u :: List.nil)) (.app (.bvar 2) eNatZero)) (.bvar 1))))
  let badNatRec : Export.Recursor := {
    rawNatRec with
    rules :=
      { ctor := ``Nat.zero, nfields := 0, rhs := badNatZeroRhs } ::
      { ctor := ``Nat.succ, nfields := 1, rhs := rawNatSuccRhs } :: List.nil
  }
  let badNatDecl : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      (badNatRec :: List.nil)
  let badNatRuleRej := failsWith (checkRawDecls 300 (twistAx :: badNatDecl :: List.nil)) (.reject .shape)
  omittedBRej && fullABOk && badNatRuleRej
#guard testRawRecSetAndRules

/-- Unchecked nested parameter rejection without divergence: the ill-typed dropped container
argument in `Opt (W W) → T` (with `W = fun (x : Prop) => T → x x`) is rejected with
`.reject .shape` by `checkDroppedArgsInF` instead of looping. -/
def testRawPeelKForallsFuel : Bool :=
  let eOpt : Export.Expr := .const `Opt List.nil
  let eOptSome : Export.Expr := .const `Opt.some List.nil
  let optRecTy : Export.Expr :=
    .forallE eType
      (.forallE (.forallE (.app eOpt (.bvar 0)) (.sort (.param `u)))
        (.forallE (.forallE (.bvar 1) (.app (.bvar 1) (.app (.app eOptSome (.bvar 2)) (.bvar 0))))
          (.forallE (.app eOpt (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))
  let optSomeRhs : Export.Expr :=
    .lam eType
      (.lam (.forallE (.app eOpt (.bvar 0)) (.sort (.param `u)))
        (.lam (.forallE (.bvar 1) (.app (.bvar 1) (.app (.app eOptSome (.bvar 2)) (.bvar 0))))
          (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
  let optDecl : Export.Decl :=
    .inductive
      ({ name := `Opt, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `Opt :: List.nil, ctors := `Opt.some :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Opt.some, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.app eOpt (.bvar 1))),
         induct := `Opt, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Opt.rec, levelParams := `u :: List.nil, type := optRecTy,
         all := `Opt :: List.nil, numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `Opt.some, nfields := 1, rhs := optSomeRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let eT : Export.Expr := .const `T List.nil
  let wLam : Export.Expr := .lam eProp (.forallE eT (.app (.bvar 1) (.bvar 1)))
  let badNestedDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app eOpt (.app wLam wLam)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  -- Ill-typed dropped container argument `(wLam wLam)` is caught in `E_F` (`checkDroppedArgsInF`)
  -- rather than looping on fuel.
  failsWith (checkRawDecls 25 (optDecl :: badNestedDecl :: List.nil)) (.reject .shape)
#guard testRawPeelKForallsFuel

/-- Staging and literal-package controls:
1. `Nat.rec` spelling `motive (natLit 0)` in its own type is REJECTED because `Nat` is not yet
   active as a literal package in constructor-only world `C` (while `rawNatDecl` with `Nat.zero`
   is accepted and a subsequent `def` using `.natLit 0` is accepted).
2. Constructor return head `Nat → (let X : Type := T; X)` is REJECTED with `.reject .shape`
   (matching Lean and `kernel/src/inductive.rs`, which peel constructor telescopes syntactically). -/
def testRawLiteralStagingAndCtorShape : Bool :=
  let natRecLitTy : Export.Expr :=
    .forallE (.forallE eNat (.sort (.param `u)))
      (.forallE (.app (.bvar 0) (.natLit 0))
        (.forallE (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
          (.forallE eNat (.app (.bvar 3) (.bvar 0)))))
  let natLitDecl : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ rawNatRec with type := natRecLitTy } :: List.nil)
  let postNatLitDef : Export.Decl :=
    .def { name := `zeroLit, levelParams := List.nil, type := eNat } (.natLit 0) .safe (.regular 0)
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  let letCodRecTy : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.forallE eNat (.app (.bvar 1) (.app eTmk (.bvar 0))))
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let letCodRhs : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam (.forallE eNat (.app (.bvar 1) (.app eTmk (.bvar 0))))
        (.lam eNat (.app (.bvar 1) (.bvar 0))))
  let letCodDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE eNat (.letE eType eT (.bvar 0)),
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := letCodRecTy,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `T.mk, nfields := 1, rhs := letCodRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  failsWith (checkRawDecls 300 (natLitDecl :: List.nil)) (.reject .shape) &&
  (checkRawDecls 300 (rawNatDecl :: postNatLitDef :: List.nil)).isOk &&
  failsWith (checkRawDecls 300 (rawNatDecl :: letCodDecl :: List.nil)) (.reject .shape)
#guard testRawLiteralStagingAndCtorShape

/-- Stage 5: Interleaved container auxiliary minor permutation.
Container `C (α : Type) : Type | C.nil : C α | C.cons : C α → α → C α` (recursive field
BEFORE ordinary field), and nested `T : Type | T.node : C T → T`.
1. Lean-order `T.rec` and `T.rec_1` (where `C.cons` minor takes `xs : C T`, `x : T`,
   `ih_xs : mCT xs`, `ih_x : mT x`) with full computation rules are ACCEPTED.
2. Internal-order `C.cons` minor (`x : T`, `xs : C T`, `ih_x : mT x`, `ih_xs : mCT xs`)
   is REJECTED with `.reject .shape`. -/
def testRawInterleavedAuxMinor : Bool :=
  let eC : Export.Expr := .const `C List.nil
  let eCnil : Export.Expr := .const `C.nil List.nil
  let eCcons : Export.Expr := .const `C.cons List.nil
  let cRecTy : Export.Expr :=
    -- (α : Type) (m : C α → Sort u) (hnil : m (C.nil α))
    -- (hcons : (xs : C α) → (x : α) → m xs → m (C.cons α xs x)) (t : C α) → m t
    .forallE eType
      (.forallE (.forallE (.app eC (.bvar 0)) (.sort (.param `u)))
        (.forallE (.app (.bvar 0) (.app eCnil (.bvar 1)))
          (.forallE
            (.forallE (.app eC (.bvar 2))
              (.forallE (.bvar 3)
                (.forallE (.app (.bvar 3) (.bvar 1))
                  (.app (.bvar 4) (.app (.app (.app eCcons (.bvar 5)) (.bvar 2)) (.bvar 1))))))
            (.forallE (.app eC (.bvar 3)) (.app (.bvar 3) (.bvar 0))))))
  let cNilRhs : Export.Expr :=
    .lam eType
      (.lam (.forallE (.app eC (.bvar 0)) (.sort (.param `u)))
        (.lam (.app (.bvar 0) (.app eCnil (.bvar 1)))
          (.lam
            (.forallE (.app eC (.bvar 2))
              (.forallE (.bvar 3)
                (.forallE (.app (.bvar 3) (.bvar 1))
                  (.app (.bvar 4) (.app (.app (.app eCcons (.bvar 5)) (.bvar 2)) (.bvar 1))))))
            (.bvar 1))))
  let cConsRhs : Export.Expr :=
    .lam eType
      (.lam (.forallE (.app eC (.bvar 0)) (.sort (.param `u)))
        (.lam (.app (.bvar 0) (.app eCnil (.bvar 1)))
          (.lam
            (.forallE (.app eC (.bvar 2))
              (.forallE (.bvar 3)
                (.forallE (.app (.bvar 3) (.bvar 1))
                  (.app (.bvar 4) (.app (.app (.app eCcons (.bvar 5)) (.bvar 2)) (.bvar 1))))))
            (.lam (.app eC (.bvar 3))
              (.lam (.bvar 4)
                (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
                  (.app (.app (.app (.app (.app (.const `C.rec (.param `u :: List.nil)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))))))))
  let cDecl : Export.Decl :=
    .inductive
      ({ name := `C, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `C :: List.nil, ctors := `C.nil :: `C.cons :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `C.nil, levelParams := List.nil,
         type := .forallE eType (.app eC (.bvar 0)),
         induct := `C, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } ::
       { name := `C.cons, levelParams := List.nil,
         type := .forallE eType (.forallE (.app eC (.bvar 0)) (.forallE (.bvar 1) (.app eC (.bvar 2)))),
         induct := `C, cidx := 1, numParams := 1, numFields := 2, isUnsafe := false } :: List.nil)
      ({ name := `C.rec, levelParams := `u :: List.nil, type := cRecTy,
         all := `C :: List.nil, numParams := 1, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := `C.nil, nfields := 0, rhs := cNilRhs } ::
           { ctor := `C.cons, nfields := 2, rhs := cConsRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let eT : Export.Expr := .const `T List.nil
  let eTnode : Export.Expr := .const `T.node List.nil
  let eCT : Export.Expr := .app eC eT
  -- Motives: (mT : T → Sort u) (mCT : C T → Sort u)
  -- Minors:
  --   hnode : (cs : C T) → mCT cs → mT (T.node cs)
  --   hnil  : mCT (C.nil T)
  --   hcons : (xs : C T) → (x : T) → mCT xs → mT x → mCT (C.cons T xs x)   [Lean order!]
  let hnodeTy : Export.Expr :=
    .forallE eCT (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eTnode (.bvar 1))))
  let hnilTy : Export.Expr := .app (.bvar 1) (.app eCnil eT)
  let hconsLeanTy : Export.Expr :=
    .forallE eCT
      (.forallE eT
        (.forallE (.app (.bvar 4) (.bvar 1))
          (.forallE (.app (.bvar 6) (.bvar 1))
            (.app (.bvar 6) (.app (.app (.app eCcons eT) (.bvar 3)) (.bvar 2))))))
  let hconsCanonTy : Export.Expr :=
    .forallE eT
      (.forallE eCT
        (.forallE (.app (.bvar 5) (.bvar 1))
          (.forallE (.app (.bvar 5) (.bvar 1))
            (.app (.bvar 6) (.app (.app (.app eCcons eT) (.bvar 2)) (.bvar 3))))))
  let mkTRecTy (hconsTy target : Export.Expr) (mIdx : Nat) : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.forallE eCT (.sort (.param `u)))
        (.forallE hnodeTy
          (.forallE hnilTy
            (.forallE hconsTy
              (.forallE target (.app (.bvar mIdx) (.bvar 0)))))))
  let wrapPrefix (body : Export.Expr) : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam (.forallE eCT (.sort (.param `u)))
        (.lam hnodeTy (.lam hnilTy (.lam hconsLeanTy body))))
  let nodeRhs : Export.Expr :=
    wrapPrefix (.lam eCT
      (.app (.app (.bvar 3) (.bvar 0))
        (.app (.app (.app (.app (.app (.app (.const `T.rec_1 (.param `u :: List.nil)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))
  let nilRhs : Export.Expr := wrapPrefix (.bvar 1)
  let consRhs : Export.Expr :=
    wrapPrefix (.lam eCT (.lam eT
      (.app (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.app (.app (.app (.const `T.rec_1 (.param `u :: List.nil)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))
        (.app (.app (.app (.app (.app (.app (.const `T.rec (.param `u :: List.nil)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)))))
  let mkTDecl (hconsTy : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType,
         numParams := 0, numIndices := 0, all := `T :: List.nil, ctors := `T.node :: List.nil,
         numNested := 1, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.node, levelParams := List.nil, type := .forallE eCT eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := mkTRecTy hconsTy eT 5,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 3,
         rules := { ctor := `T.node, nfields := 1, rhs := nodeRhs } :: List.nil,
         k := false, isUnsafe := false } ::
       { name := `T.rec_1, levelParams := `u :: List.nil, type := mkTRecTy hconsTy eCT 4,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 3,
         rules :=
           { ctor := `C.nil, nfields := 0, rhs := nilRhs } ::
           { ctor := `C.cons, nfields := 2, rhs := consRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let leanOrderOk := (checkRawDecls 500 (cDecl :: mkTDecl hconsLeanTy :: List.nil)).isOk
  let canonOrderRej := failsWith (checkRawDecls 500 (cDecl :: mkTDecl hconsCanonTy :: List.nil)) (.reject .shape)
  leanOrderOk && canonOrderRej
#guard testRawInterleavedAuxMinor

/-- Stage 5: Mutual container auxiliary group ordering.
Mutual container `EvenC (α : Type) | EvenC.nil | EvenC.cons : α → OddC α → EvenC α` and
`OddC (α : Type) | OddC.cons : α → EvenC α → OddC α`.
Nested `T : Type | T.mk : OddC T → T` mentions `OddC` (sort 1) first; Lean enqueues the whole
mutual container group in block order: `T.rec_1` = `EvenC T`, `T.rec_2` = `OddC T`. -/
def testRawMutualContainerAuxOrder : Bool :=
  let eEv : Export.Expr := .const `EvenC List.nil
  let eOd : Export.Expr := .const `OddC List.nil
  let eEvNil : Export.Expr := .const `EvenC.nil List.nil
  let eEvCons : Export.Expr := .const `EvenC.cons List.nil
  let eOdCons : Export.Expr := .const `OddC.cons List.nil
  -- EvenC/OddC recursors
  let cEvNilTy : Export.Expr := .app (.bvar 1) (.app eEvNil (.bvar 2))
  let cEvConsTy : Export.Expr :=
    .forallE (.bvar 3) (.forallE (.app eOd (.bvar 4))
      (.forallE (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 5) (.app (.app (.app eEvCons (.bvar 6)) (.bvar 2)) (.bvar 1)))))
  let cOdConsTy : Export.Expr :=
    .forallE (.bvar 4) (.forallE (.app eEv (.bvar 5))
      (.forallE (.app (.bvar 5) (.bvar 0))
        (.app (.bvar 5) (.app (.app (.app eOdCons (.bvar 7)) (.bvar 2)) (.bvar 1)))))
  let mkCRecTy (target : Export.Expr) (mIdx : Nat) : Export.Expr :=
    .forallE eType
      (.forallE (.forallE (.app eEv (.bvar 0)) (.sort (.param `u)))
        (.forallE (.forallE (.app eOd (.bvar 1)) (.sort (.param `u)))
          (.forallE cEvNilTy (.forallE cEvConsTy (.forallE cOdConsTy
            (.forallE target (.app (.bvar mIdx) (.bvar 0))))))))
  let wrapC (b : Export.Expr) : Export.Expr :=
    .lam eType
      (.lam (.forallE (.app eEv (.bvar 0)) (.sort (.param `u)))
        (.lam (.forallE (.app eOd (.bvar 1)) (.sort (.param `u)))
          (.lam cEvNilTy (.lam cEvConsTy (.lam cOdConsTy b)))))
  let evNilRhs := wrapC (.bvar 2)
  let evConsRhs := wrapC (.lam (.bvar 5) (.lam (.app eOd (.bvar 6))
    (.app (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app (.app (.app (.const `OddC.rec (.param `u :: List.nil)) (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)))))
  let odConsRhs := wrapC (.lam (.bvar 5) (.lam (.app eEv (.bvar 6))
    (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.app (.app (.app (.app (.const `EvenC.rec (.param `u :: List.nil)) (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0)))))
  let eoDecl : Export.Decl :=
    .inductive
      ({ name := `EvenC, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `EvenC :: `OddC :: List.nil,
         ctors := `EvenC.nil :: `EvenC.cons :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } ::
       { name := `OddC, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `EvenC :: `OddC :: List.nil,
         ctors := `OddC.cons :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `EvenC.nil, levelParams := List.nil, type := .forallE eType (.app eEv (.bvar 0)),
         induct := `EvenC, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } ::
       { name := `EvenC.cons, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.forallE (.app eOd (.bvar 1)) (.app eEv (.bvar 2)))),
         induct := `EvenC, cidx := 1, numParams := 1, numFields := 2, isUnsafe := false } ::
       { name := `OddC.cons, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.forallE (.app eEv (.bvar 1)) (.app eOd (.bvar 2)))),
         induct := `OddC, cidx := 0, numParams := 1, numFields := 2, isUnsafe := false } :: List.nil)
      ({ name := `EvenC.rec, levelParams := `u :: List.nil, type := mkCRecTy (.app eEv (.bvar 5)) 5,
         all := `EvenC :: `OddC :: List.nil, numParams := 1, numIndices := 0, numMotives := 2, numMinors := 3,
         rules :=
           { ctor := `EvenC.nil, nfields := 0, rhs := evNilRhs } ::
           { ctor := `EvenC.cons, nfields := 2, rhs := evConsRhs } :: List.nil,
         k := false, isUnsafe := false } ::
       { name := `OddC.rec, levelParams := `u :: List.nil, type := mkCRecTy (.app eOd (.bvar 5)) 4,
         all := `EvenC :: `OddC :: List.nil, numParams := 1, numIndices := 0, numMotives := 2, numMinors := 3,
         rules := { ctor := `OddC.cons, nfields := 2, rhs := odConsRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  -- Nested T | T.mk : OddC T → T; motives: mT (#2), mEv (#1), mOd (#0)
  -- Minors: hmk (#3), hevNil (#2), hevCons (#1), hodCons (#0)
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  let eEvT : Export.Expr := .app eEv eT
  let eOdT : Export.Expr := .app eOd eT
  let hmkTy : Export.Expr :=
    .forallE eOdT (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 4) (.app eTmk (.bvar 1))))
  let hevNilTy : Export.Expr := .app (.bvar 2) (.app eEvNil eT)
  let hevConsTy : Export.Expr :=
    .forallE eT (.forallE eOdT
      (.forallE (.app (.bvar 6) (.bvar 1))
        (.forallE (.app (.bvar 5) (.bvar 1))
          (.app (.bvar 7) (.app (.app (.app eEvCons eT) (.bvar 3)) (.bvar 2))))))
  let hodConsTy : Export.Expr :=
    .forallE eT (.forallE eEvT
      (.forallE (.app (.bvar 7) (.bvar 1))
        (.forallE (.app (.bvar 7) (.bvar 1))
          (.app (.bvar 7) (.app (.app (.app eOdCons eT) (.bvar 3)) (.bvar 2))))))
  let mkTRecTy (target : Export.Expr) (mIdx : Nat) : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.forallE eEvT (.sort (.param `u)))
        (.forallE (.forallE eOdT (.sort (.param `u)))
          (.forallE hmkTy (.forallE hevNilTy (.forallE hevConsTy (.forallE hodConsTy
            (.forallE target (.app (.bvar mIdx) (.bvar 0)))))))))
  let wrapT (b : Export.Expr) : Export.Expr :=
    .lam (.forallE eT (.sort (.param `u)))
      (.lam (.forallE eEvT (.sort (.param `u)))
        (.lam (.forallE eOdT (.sort (.param `u)))
          (.lam hmkTy (.lam hevNilTy (.lam hevConsTy (.lam hodConsTy b))))))
  let callRec (nm : Lean.Name) (k : Nat) (arg : Export.Expr) : Export.Expr :=
    .app (.app (.app (.app (.app (.app (.app (.app (.const nm (.param `u :: List.nil))
      (.bvar (k + 6))) (.bvar (k + 5))) (.bvar (k + 4))) (.bvar (k + 3))) (.bvar (k + 2))) (.bvar (k + 1))) (.bvar k)) arg
  let tMkRhs := wrapT (.lam eOdT (.app (.app (.bvar 4) (.bvar 0)) (callRec `T.rec_2 1 (.bvar 0))))
  let tEvNilRhs := wrapT (.bvar 2)
  let tEvConsRhs := wrapT (.lam eT (.lam eOdT
    (.app (.app (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (callRec `T.rec 2 (.bvar 1))) (callRec `T.rec_2 2 (.bvar 0)))))
  let tOdConsRhs := wrapT (.lam eT (.lam eEvT
    (.app (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (callRec `T.rec 2 (.bvar 1))) (callRec `T.rec_1 2 (.bvar 0)))))
  let tDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType,
         numParams := 0, numIndices := 0, all := `T :: List.nil, ctors := `T.mk :: List.nil,
         numNested := 2, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := .forallE eOdT eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := mkTRecTy eT 7,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 3, numMinors := 4,
         rules := { ctor := `T.mk, nfields := 1, rhs := tMkRhs } :: List.nil,
         k := false, isUnsafe := false } ::
       { name := `T.rec_1, levelParams := `u :: List.nil, type := mkTRecTy eEvT 6,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 3, numMinors := 4,
         rules :=
           { ctor := `EvenC.nil, nfields := 0, rhs := tEvNilRhs } ::
           { ctor := `EvenC.cons, nfields := 2, rhs := tEvConsRhs } :: List.nil,
         k := false, isUnsafe := false } ::
       { name := `T.rec_2, levelParams := `u :: List.nil, type := mkTRecTy eOdT 5,
         all := `T :: List.nil, numParams := 0, numIndices := 0, numMotives := 3, numMinors := 4,
         rules := { ctor := `OddC.cons, nfields := 2, rhs := tOdConsRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  (checkRawDecls 500 (eoDecl :: tDecl :: List.nil)).isOk
#guard testRawMutualContainerAuxOrder

/-- `numNested` mismatch and raw `axiom` / `theorem` / `opaque` admission
and rejection (asserting exact failure constructors). -/
def testRawNumNestedAndConstants : Bool :=
  let badNumNestedNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      (rawNatRec :: List.nil)
  let numNestedRej := failsWith (checkRawDecls 200 (badNumNestedNat :: List.nil)) (.reject .shape)
  let safeAx : Export.Decl :=
    Export.Decl.«axiom» { name := `MyAx, levelParams := List.nil, type := eType } false
  let unsafeAx : Export.Decl :=
    Export.Decl.«axiom» { name := `BadAx, levelParams := List.nil, type := eType } true
  let safeThm : Export.Decl :=
    Export.Decl.«theorem» ({ name := `MyThm, levelParams := List.nil, type := .forallE eProp (.forallE (.bvar 0) (.bvar 1)) })
      (.lam eProp (.lam (.bvar 0) (.bvar 0)))
  let nonPropThm : Export.Decl :=
    Export.Decl.«theorem» { name := `BadThm, levelParams := List.nil, type := eNat } eNatZero
  let safeOpq : Export.Decl :=
    Export.Decl.«opaque» { name := `MyOpq, levelParams := List.nil, type := eNat } eNatZero false
  let unsafeOpq : Export.Decl :=
    Export.Decl.«opaque» { name := `BadOpqU, levelParams := List.nil, type := eNat } eNatZero true
  let illTypedOpq : Export.Decl :=
    Export.Decl.«opaque» { name := `BadOpqT, levelParams := List.nil, type := eNat } eProp false
  let constantsOk := (checkRawDecls 200 (rawNatDecl :: safeAx :: safeThm :: safeOpq :: List.nil)).isOk
  let unsafeAxRej := failsWith (checkRawDecls 200 (unsafeAx :: List.nil)) (.decline .«unsafe»)
  let nonPropThmRej := failsWith (checkRawDecls 200 (rawNatDecl :: nonPropThm :: List.nil)) (.reject .shape)
  let unsafeOpqRej := failsWith (checkRawDecls 200 (rawNatDecl :: unsafeOpq :: List.nil)) (.decline .«unsafe»)
  let illTypedOpqRej := failsWith (checkRawDecls 200 (rawNatDecl :: illTypedOpq :: List.nil)) (.reject .shape)
  numNestedRej && constantsOk && unsafeAxRej && nonPropThmRej && unsafeOpqRej && illTypedOpqRej
#guard testRawNumNestedAndConstants

/-- Stage 5 syntactic analysis checks: syntactic constructor telescope peeling,
syntactic nested replacement (including dead `let`), and syntactic parameter uniformity.
1. Alias arrow: `def Arrow A B := A → B; T.mk : Arrow Nat T` → `.reject .shape`.
2. Alias container: `def F α := Box α; T.mk : F T → T` → `.reject .positivity`.
3. Control: `def Id α := α; T.mk : Id T → T` → `.ok` (field positivity still reduces).
4. Dead `let` nested mention: `T.mk : let X : Type := Box T; T` (return head, `numNested = 0`) → `.reject .shape`,
   and `T.mk : (let X : Type := Box T; Nat) → T` (field, `numNested = 0`) → `.reject .shape`.
5. Non-uniform dead `let`: `T : Type → Type | T.mk : (α : Type) → (let X : Type := T Prop; T α)` → `.reject .positivity`. -/
def testRawStage5SyntacticAnalysis : Bool :=
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  let eBox : Export.Expr := .const `Box List.nil
  let eBoxMk : Export.Expr := .const `Box.mk List.nil
  let boxRecTy : Export.Expr :=
    .forallE eType
      (.forallE (.forallE (.app eBox (.bvar 0)) (.sort (.param `u)))
        (.forallE (.forallE (.bvar 1) (.app (.bvar 1) (.app (.app eBoxMk (.bvar 2)) (.bvar 0))))
          (.forallE (.app eBox (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))
  let boxRhs : Export.Expr :=
    .lam eType
      (.lam (.forallE (.app eBox (.bvar 0)) (.sort (.param `u)))
        (.lam (.forallE (.bvar 1) (.app (.bvar 1) (.app (.app eBoxMk (.bvar 2)) (.bvar 0))))
          (.lam (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
  let boxDecl : Export.Decl :=
    .inductive
      ({ name := `Box, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `Box :: List.nil, ctors := `Box.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Box.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.app eBox (.bvar 1))),
         induct := `Box, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Box.rec, levelParams := `u :: List.nil, type := boxRecTy,
         all := `Box :: List.nil, numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `Box.mk, nfields := 1, rhs := boxRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  -- 1. Alias arrow: `Arrow Nat T`
  let arrowDef : Export.Decl :=
    .def { name := `Arrow, levelParams := List.nil, type := .forallE eType (.forallE eType eType) }
      (.lam eType (.lam eType (.forallE (.bvar 1) (.bvar 1)))) .safe .abbrev
  let arrowT : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .app (.app (.const `Arrow List.nil) eNat) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let f1ArrowRej := failsWith (checkRawDecls 300 (rawNatDecl :: arrowDef :: arrowT :: List.nil)) (.reject .shape)
  -- 2. Alias container: `F T → T` where `F α := Box α`
  let fDef : Export.Decl :=
    .def { name := `F, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType (.app eBox (.bvar 0))) .safe .abbrev
  let fNestedT : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `F List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let f1AliasNestedRej := failsWith (checkRawDecls 300 (boxDecl :: fDef :: fNestedT :: List.nil)) (.reject .positivity)
  -- 3. Control: `Id T → T` where `Id α := α` is accepted
  let idDef : Export.Decl :=
    .def { name := `IdT, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType (.bvar 0)) .safe .abbrev
  let idRecT : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `IdT List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let idControlOk := (checkRawDecls 300 (idDef :: idRecT :: List.nil)).isOk
  -- 4. Dead `let X : Type := Box T` in return head and in field with `numNested = 0`
  let a2RetDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .letE eType (.app eBox eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let a2FieldDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.letE eType (.app eBox eT) eNat) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let a2RetRej := failsWith (checkRawDecls 300 (boxDecl :: a2RetDecl :: List.nil)) (.reject .shape)
  let a2FieldRej := failsWith (checkRawDecls 300 (rawNatDecl :: boxDecl :: a2FieldDecl :: List.nil)) (.reject .shape)
  -- 5. Non-uniform dead `let`: `T : Type → Type | T.mk : (α : Type) → (let X : Type := T Prop; T α)`
  let a3Decl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .forallE eType eType, numParams := 1, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE eType (.letE eType (.app eT eProp) (.app eT (.bvar 1))),
         induct := `T, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let a3UniformRej := failsWith (checkRawDecls 300 (a3Decl :: List.nil)) (.reject .positivity)
  let _ := eTmk
  f1ArrowRej && f1AliasNestedRej && idControlOk && a2RetRej && a2FieldRej && a3UniformRej
#guard testRawStage5SyntacticAnalysis

/-- Stage 5 metadata, quotient signature, and partial-recursor checks:
1. Quotient structural signature rejects convertible non-canonical `Quot` type with `.reject .shape`.
2. Reserved names (`axiom Quot : Type`, `_nested` def/inductive) and bad constructor/inductive
   metadata (`isUnsafe`, `cidx`, `numFields`, `isRec`, `all`, `isReflexive`) reject with exact
   failure constructors.
3. Partial/omitted recursors accepted when independent (`Nat` with `recs = []`, leaving `Nat.rec`
   unbound in `st.table`). -/
def testRawStage5MetadataQuotPartialRec : Bool :=
  -- 1. Convertible non-canonical `Quot` type
  let eEq (u : Export.Level) : Export.Expr := .const `Eq (u :: List.nil)
  let eqDecl : Export.Decl :=
    .inductive
      ({ name := `Eq, levelParams := `u_1 :: List.nil,
         type := .forallE (.sort (.param `u_1)) (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)),
         numParams := 2, numIndices := 1, all := `Eq :: List.nil, ctors := `Eq.refl :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Eq.refl, levelParams := `u_1 :: List.nil,
         type := .forallE (.sort (.param `u_1)) (.forallE (.bvar 0)
           (.app (.app (.app (eEq (.param `u_1)) (.bvar 1)) (.bvar 0)) (.bvar 0))),
         induct := `Eq, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let nonCanonQuotTy : Export.Expr :=
    .forallE (.sort (.param `u))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.letE eType eProp (.bvar 0))))
        (.sort (.param `u)))
  let badQuotDecl : Export.Decl :=
    .quot { name := `Quot, levelParams := `u :: List.nil, type := nonCanonQuotTy } .type
  let a4QuotRej := failsWith (checkRawDecls 300 (eqDecl :: badQuotDecl :: List.nil)) (.reject .shape)
  -- 2. Reserved names & bad metadata
  let axQuot : Export.Decl := .axiom { name := `Quot, levelParams := List.nil, type := eType } false
  let defNested : Export.Decl :=
    .def { name := Lean.Name.str (Lean.Name.str .anonymous "_nested") "foo",
           levelParams := List.nil, type := eNat } eNatZero .safe .opaque
  let indNested : Export.Decl :=
    .inductive
      ({ name := Lean.Name.str (Lean.Name.str .anonymous "_nested") "T",
         levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := Lean.Name.str (Lean.Name.str .anonymous "_nested") "T" :: List.nil,
         ctors := List.nil, numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let unsafeCtorNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := true } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let badCidxNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let badNumFieldsNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 2, isUnsafe := false } :: List.nil)
      List.nil
  let badIsRecNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let badAllNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `WrongAll :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let badIsReflexiveNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let mkReflDecl (isRefl : Bool) : Export.Decl :=
    .inductive
      ({ name := `ReflT, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `ReflT :: List.nil, ctors := `ReflT.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := isRefl, isUnsafe := false } :: List.nil)
      ({ name := `ReflT.mk, levelParams := List.nil,
         type := .forallE (.forallE eNat (.const `ReflT List.nil)) (.const `ReflT List.nil),
         induct := `ReflT, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let axQuotRej := failsWith (checkRawDecls 200 (axQuot :: List.nil)) (.reject .shape)
  let defNestedRej := failsWith (checkRawDecls 200 (rawNatDecl :: defNested :: List.nil)) (.reject .shape)
  let indNestedRej := failsWith (checkRawDecls 200 (indNested :: List.nil)) (.reject .shape)
  let unsafeCtorRej := failsWith (checkRawDecls 200 (unsafeCtorNat :: List.nil)) (.reject .shape)
  let badCidxRej := failsWith (checkRawDecls 200 (badCidxNat :: List.nil)) (.reject .shape)
  let badNumFieldsRej := failsWith (checkRawDecls 200 (badNumFieldsNat :: List.nil)) (.reject .shape)
  let badIsRecRej := failsWith (checkRawDecls 200 (badIsRecNat :: List.nil)) (.reject .shape)
  let badAllRej := failsWith (checkRawDecls 200 (badAllNat :: List.nil)) (.reject .shape)
  let badIsReflTrueRej := failsWith (checkRawDecls 200 (badIsReflexiveNat :: List.nil)) (.reject .shape)
  let badIsReflFalseRej := failsWith (checkRawDecls 200 (rawNatDecl :: mkReflDecl false :: List.nil)) (.reject .shape)
  let goodIsReflOk := (checkRawDecls 200 (rawNatDecl :: mkReflDecl true :: List.nil)).isOk
  -- 3. Partial/omitted recursors accepted when independent (`Nat` with `recs = []`)
  let natNoRecs : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat,
         induct := ``Nat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let a6OmittedOk := match checkRawDecls 200 (natNoRecs :: List.nil) with
    | .ok st => match st.table.get? ``Nat.rec with | some .reserved => true | _ => false
    | .error _ => false
  a4QuotRej && axQuotRej && defNestedRej && indNestedRej && unsafeCtorRej &&
  badCidxRej && badNumFieldsRej && badIsRecRej && badAllRej &&
  badIsReflTrueRej && badIsReflFalseRej && goodIsReflOk && a6OmittedOk
#guard testRawStage5MetadataQuotPartialRec

/-- Fuel or probe-budget exhaustion inside the primary K-like handler
must not record a stale negative entry in `unequalCache` or a stuck WHNF in `whnfCache`;
retrying the same pair in the returned store at higher fuel / without probe cap must succeed. -/
def testStaleNegativeKFuel2 : Bool :=
  let eP : Export.Expr := .const `P List.nil
  let pDecl : Export.Decl :=
    .inductive
      ({ name := `P, levelParams := List.nil, type := .forallE eNat eProp, numParams := 0, numIndices := 1,
         all := `P :: List.nil, ctors := `P.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `P.mk, levelParams := List.nil, type := .app eP eNatZero,
         induct := `P, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let zDecl : Export.Decl :=
    .def { name := `myZero, levelParams := List.nil, type := eNat } eNatZero .safe (.regular 0)
  match checkRawDecls 200 (rawNatDecl :: pDecl :: zDecl :: List.nil) with
  | .error _ => false
  | .ok stRaw =>
    let kE := stRaw.kE
    let ka := stRaw.ka
    match stRaw.table.get? ``Nat, stRaw.table.get? `P, stRaw.table.get? `myZero with
    | some (.ind natPos _), some (.ind pPos _), some (.const zPos _) =>
      let vZero : Val := .neutral (.head (.ctor natPos 0 0 #[])) List.nil
      let vMyZero : Val := .neutral (.const zPos #[]) List.nil
      let vPmk : Val := .neutral (.head (.ctor pPos 0 0 #[])) List.nil
      let vMotive : Val := .lam (.ind natPos 0 #[] #[] #[]) (VEnv.mk #[] List.nil)
        (.lam (.ind pPos 0 #[] #[] #[.bvar 0]) (.sort (.succ .zero)))
      let vMinor : Val := .sort .zero
      -- Saturated primary K-redex `P.rec.{1} motive Prop Nat.zero P.mk` vs `Prop` (low fuel)
      let vRedex : Val := .neutral (.head (.recr pPos (.inl 0) #[] (.succ .zero)))
        (vPmk :: vZero :: vMinor :: vMotive :: List.nil)
      let (rLow, stLow) := convM kE ka 0 2 VCtx.empty vRedex (.sort .zero) Store.empty
      let (rHigh, _) := convM kE ka 0 50 VCtx.empty vRedex (.sort .zero) stLow
      -- Same K-redex with reducible index `myZero` under exhausted probe budget `probeLeft := some 0`
      let vRedexZ : Val := .neutral (.head (.recr pPos (.inl 0) #[] (.succ .zero)))
        (vPmk :: vMyZero :: vMinor :: vMotive :: List.nil)
      let stP0 : Store := { Store.empty with probeLeft := some 0 }
      let (rP0, stAfterP0) := convM kE ka 0 50 VCtx.empty vRedexZ (.sort .zero) stP0
      let stReset : Store := { stAfterP0 with probeLeft := none, hitFuel := false }
      let (rRetry, _) := convM kE ka 0 50 VCtx.empty vRedexZ (.sort .zero) stReset
      !rLow && stLow.hitFuel && stLow.unequalCache.isEmpty && rHigh &&
      !rP0 && stAfterP0.hitFuel && stAfterP0.whnfCache.isEmpty && stAfterP0.unequalCache.isEmpty && rRetry
    | _, _, _ => false
#guard testStaleNegativeKFuel2

/-- `lab/ideas/kernel-soundness/inductive-admission.md` Steps 1–4 regression suite:
1. Omitted `T.rec` freshness collision, `_nested` in def value, mixed vs uniform safety.
2. Non-literal first former param rejected; former index tail behind `Nat.rec` accepted via full
   kernel WHNF in `E`; canonical `outParam` gadget accepted; `IdT Type ≡ Type` ctor param domain
   accepted; dead mention of new family `T` in ctor param domain rejected.
3. `Nat` literal dependency in `Nat` constructor rejected; dead-`let` nonuniformity rejected.
4. Non-literal ctor telescope/return rejected; `Store.staged` disables new-block ι while
   `Store.empty` enables it. -/
def testAdmissionSteps1to4 : Bool :=
  let eT := Export.Expr.const `T List.nil
  let eNestedConst := Export.Expr.const (Lean.Name.str (Lean.Name.str .anonymous "_nested") "0") List.nil
  -- Step 1a: omitted `T.rec` collides with existing axiom `T.rec`
  let axTRec : Export.Decl := .axiom { name := `T.rec, levelParams := List.nil, type := eType } false
  let tNoRec : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s1OmittedRecRej := failsWith (checkRawDecls 200 (axTRec :: tNoRec :: List.nil)) (.reject .duplicateName)
  -- Step 1b: `_nested` inside a `.def` value (dead `let`) rejected via `TableNoNested` (`unknownName`)
  let defNestedVal : Export.Decl :=
    .def { name := `goodName, levelParams := List.nil, type := eNat }
      (.letE eType eNestedConst eNatZero) .safe (.regular 0)
  let s1DefNestedValRej :=
    failsWith (checkRawDecls 200 (rawNatDecl :: defNestedVal :: List.nil))
      (.reject (.unknownName (Lean.Name.str (Lean.Name.str .anonymous "_nested") "0")))
  -- Step 1c: uniformly unsafe block declines `.decline .unsafe` (while mixed safety above rejects `.reject .shape`)
  let allUnsafeNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := true } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := true } :: List.nil)
      List.nil
  let s1UniformUnsafeDecline := failsWith (checkRawDecls 200 (allUnsafeNat :: List.nil)) (.decline .unsafe)
  -- Step 2a: non-literal first former param (`MyFormer := Type → Type`, `numParams := 1`) rejected
  let myFormerDef : Export.Decl :=
    .def { name := `MyFormer, levelParams := List.nil, type := .sort (.succ (.succ .zero)) }
      (.forallE eType eType) .safe (.regular 0)
  let tNonLitParam : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .const `MyFormer List.nil, numParams := 1, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := .forallE eType (.app eT (.bvar 0)),
         induct := `T, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s2NonLitFirstParamRej :=
    failsWith (checkRawDecls 200 (myFormerDef :: tNonLitParam :: List.nil)) (.reject .arity)
  -- Step 2b: former index tail computed by `Nat.rec` in `E` accepted via full kernel WHNF
  -- `IdxTail := Nat.rec.{3} (fun _ => Type 1) (Nat → Type) (fun _ _ => Type) Nat.zero` (reduces by ι to `Nat → Type`)
  let eNatRec3 := Export.Expr.const ``Nat.rec (.succ (.succ (.succ .zero)) :: List.nil)
  let eType1 := Export.Expr.sort (.succ (.succ .zero))
  let idxTailVal : Export.Expr :=
    .app (.app (.app (.app eNatRec3 (.lam eNat eType1)) (.forallE eNat eType))
      (.lam eNat (.lam eType1 eType))) eNatZero
  let idxTailDef : Export.Decl :=
    .def { name := `IdxTail, levelParams := List.nil, type := eType1 } idxTailVal .safe (.regular 0)
  let tRecIdxTail : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .const `IdxTail List.nil, numParams := 0, numIndices := 1,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := .app eT eNatZero,
         induct := `T, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s2RecIdxTailOk := (checkRawDecls 300 (rawNatDecl :: idxTailDef :: tRecIdxTail :: List.nil)).isOk
  -- Step 2c: canonical `outParam` gadget on first former param accepted; `IdT Type ≡ Type` on ctor param accepted
  let outParamDef : Export.Decl :=
    .def { name := `outParam, levelParams := `u :: List.nil,
           type := .forallE (.sort (.param `u)) (.sort (.param `u)) }
      (.lam (.sort (.param `u)) (.bvar 0)) .safe .abbrev
  let idTDef : Export.Decl :=
    .def { name := `IdT, levelParams := List.nil, type := .forallE eType1 eType1 }
      (.lam eType1 (.bvar 0)) .safe (.regular 0)
  let tOutParamAndIdT : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil,
         type := .forallE (.app (.const `outParam (.succ (.succ .zero) :: List.nil)) eType) eType,
         numParams := 1, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `IdT List.nil) eType) (.app eT (.bvar 0)),
         induct := `T, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s2GadgetAndConvOk := (checkRawDecls 300 (outParamDef :: idTDef :: tOutParamAndIdT :: List.nil)).isOk
  -- Step 2d: dead mention of new family `T` in ctor parameter domain (`lab/ideas/kernel-soundness/inductive-admission.md` §2 item 4) rejected
  let tDeadMentionInParam : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .forallE eType eType, numParams := 1, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.letE (.forallE eType eType) (.lam eType (.app eT (.bvar 0))) eType) (.app eT (.bvar 0)),
         induct := `T, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s2DeadMentionInParamRej :=
    failsWith (checkRawDecls 200 (tDeadMentionInParam :: List.nil)) (.reject .positivity)
  -- Step 3: `Nat` literal inside `Nat`'s own constructor type rejected by `natLitNames` uniformity check
  let badNatLitCtor : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := ``Nat :: List.nil, ctors := ``Nat.zero :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil,
         type := .letE eNat (.natLit 0) eNat,
         induct := ``Nat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s3NatLitUniformRej := failsWith (checkRawDecls 200 (badNatLitCtor :: List.nil)) (.reject .positivity)
  -- Step 4: constructor return head hidden behind a `let` rejected
  let tLetCod : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := .letE eType eT (.bvar 0),
         induct := `T, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s4LetCodRej := failsWith (checkRawDecls 200 (tLetCod :: List.nil)) (.reject .shape)
  s1OmittedRecRej && s1DefNestedValRej && s1UniformUnsafeDecline &&
  s2NonLitFirstParamRej && s2RecIdxTailOk && s2GadgetAndConvOk && s2DeadMentionInParamRej &&
  s3NatLitUniformRej && s4LetCodRej
#guard testAdmissionSteps1to4

/-- Steps 1–4 regression witnesses (omission closure, permanent reservation, unit-η staging, fuel):
1. Omission closure: mutual block `A | mk : B → A`, `B | base : B` supplying only `A.rec` (omitting `B.rec`)
   with a self-redex RHS is REJECTED because `A.rec`'s generated rule depends on omitted `B.rec`.
2. Omitted-recursor permanent reservation: `inductive N | z` with `recs = []` blocks
   a later `axiom N.rec : Prop` (`.reject .duplicateName`) and leaves `N.rec` unresolvable in terms
   (`.reject (.unknownName `N.rec)`).
3. Unit-η staging witness: `inductive U : Type | mk : U` with `U.rec : (m : U → Sort u) →
   m U.mk → (t : U) → m U.mk` is REJECTED in constructor-only world `C` (while the standard `m t`
   codomain is ACCEPTED).
4. Fuel exhaustion: checking `T : Type | mk : T` at `fuel = 0` declines with
   `.decline .unreducedOccurrence` (not `.reject .shape`). -/
def testAdmissionReviewWitnesses : Bool :=
  -- 1. Omission closure: `mkAB` with omitted `B.rec` and self-redex RHS for `A.rec`
  let eA := Export.Expr.const `A List.nil
  let eB := Export.Expr.const `B List.nil
  let eAmk := Export.Expr.const `A.mk List.nil
  let eBbase := Export.Expr.const `B.base List.nil
  let eArec := Export.Expr.const `A.rec (.param `u :: List.nil)
  let eMotiveA := Export.Expr.forallE eA (.sort (.param `u))
  let eMotiveB := Export.Expr.forallE eB (.sort (.param `u))
  -- A.rec : (mA : A → Sort u) → (mB : B → Sort u) →
  --   ((b : B) → mB b → mA (A.mk b)) → mB B.base → (t : A) → mA t
  let aRecTy : Export.Expr :=
    .forallE eMotiveA
      (.forallE eMotiveB
        (.forallE (.forallE eB (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eAmk (.bvar 1)))))
          (.forallE (.app (.bvar 1) eBbase)
            (.forallE eA (.app (.bvar 4) (.bvar 0))))))
  -- Self-redex RHS: fun mA mB hA hB b => A.rec mA mB hA hB (A.mk b)
  let aRecSelfRhs : Export.Expr :=
    .lam eMotiveA
      (.lam eMotiveB
        (.lam (.forallE eB (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eAmk (.bvar 1)))))
          (.lam (.app (.bvar 1) eBbase)
            (.lam eB
              (.app (.app (.app (.app (.app eArec (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
                (.app eAmk (.bvar 0)))))))
  let mkAB : Export.Decl :=
    .inductive
      ({ name := `A, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `A :: `B :: List.nil, ctors := `A.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } ::
       { name := `B, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `A :: `B :: List.nil, ctors := `B.base :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `A.mk, levelParams := List.nil, type := .forallE eB eA,
         induct := `A, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } ::
       { name := `B.base, levelParams := List.nil, type := eB,
         induct := `B, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `A.rec, levelParams := `u :: List.nil, type := aRecTy,
         all := `A :: `B :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 2,
         rules := { ctor := `A.mk, nfields := 1, rhs := aRecSelfRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let a1OmitClosureRej := failsWith (checkRawDecls 200 (mkAB :: List.nil)) (.reject .shape)
  -- 2. Omitted recursor stays permanently reserved
  let nNoRec : Export.Decl :=
    .inductive
      ({ name := `N, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `N :: List.nil, ctors := `N.z :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `N.z, levelParams := List.nil, type := .const `N List.nil,
         induct := `N, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let axNRec : Export.Decl := .axiom { name := `N.rec, levelParams := List.nil, type := eProp } false
  let useNRec : Export.Decl :=
    .def { name := `useNRec, levelParams := List.nil, type := eProp } (.const `N.rec List.nil) .safe (.regular 0)
  let omittedResDupRej := failsWith (checkRawDecls 200 (nNoRec :: axNRec :: List.nil)) (.reject .duplicateName)
  let omittedResTermRej := failsWith (checkRawDecls 200 (nNoRec :: useNRec :: List.nil)) (.reject (.unknownName `N.rec))
  -- 3. Unit-η staging witness in `C`
  let eU := Export.Expr.const `U List.nil
  let eUmk := Export.Expr.const `U.mk List.nil
  let mkUnitDecl (recCod : Export.Expr) : Export.Decl :=
    let recTy : Export.Expr :=
      .forallE (.forallE eU (.sort (.param `u)))
        (.forallE (.app (.bvar 0) eUmk)
          (.forallE eU recCod))
    let recRhs : Export.Expr :=
      .lam (.forallE eU (.sort (.param `u)))
        (.lam (.app (.bvar 0) eUmk) (.bvar 0))
    .inductive
      ({ name := `U, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `U :: List.nil, ctors := `U.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `U.mk, levelParams := List.nil, type := eU,
         induct := `U, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `U.rec, levelParams := `u :: List.nil, type := recTy,
         all := `U :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `U.mk, nfields := 0, rhs := recRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  -- `m U.mk` relies on unit-η (`t ≡ U.mk`), unavailable in constructor-only world `C`
  let unitEtaRecRej := failsWith (checkRawDecls 200 (mkUnitDecl (.app (.bvar 2) eUmk) :: List.nil)) (.reject .shape)
  let unitEtaControlOk := (checkRawDecls 200 (mkUnitDecl (.app (.bvar 2) (.bvar 0)) :: List.nil)).isOk
  -- 4. Fuel exhaustion returns `.decline .unreducedOccurrence`
  let s5FuelDecline := failsWith (checkRawDecls 0 (nNoRec :: List.nil)) (.decline .unreducedOccurrence)
  a1OmitClosureRej && omittedResDupRej && omittedResTermRej &&
  unitEtaRecRej && unitEtaControlOk && s5FuelDecline
#guard testAdmissionReviewWitnesses

/-- `lab/ideas/kernel-soundness/inductive-admission.md` Steps 5–7 regression suite:
1. Step 5: field positivity behind `Nat.rec` in `F_temp` accepted; reabstracted ordinary binder
   `(n : Nat) → (let X : Type := T; Nat)` accepted; non-positive `(T → Nat) → T` rejected.
2. Step 6: dead `let` in parameter domain does not trigger nested discovery (`numNested = 0`);
   out-of-namespace container constructor (`BadC_mk` lacking prefix `BadC`) rejected when copied
   as a nested container; multi-round nested-of-nested `Opt (Box T)` accepted from `indSources`.
3. Step 7: raw-level key distinction (`Box.{u} T` vs `Box.{max u 0} T` yield 2 distinct views);
   `has_own_prefix` (`Pair T (Pair T Nat)`) declines with `.decline .nested`;
   `ordinaryGroupsAcyclic` cycle guard declines with `.decline .nested`. -/
def testAdmissionSteps5to7 : Bool :=
  let eT := Export.Expr.const `T List.nil
  let eType1 := Export.Expr.sort (.succ (.succ .zero))
  let eNatRec3 := Export.Expr.const ``Nat.rec (.succ (.succ (.succ .zero)) :: List.nil)
  -- Step 5a: `RecViaNatRec X := Nat.rec.{2} (fun _ => Type) X (fun _ _ => Nat) Nat.zero`
  -- Field `RecViaNatRec T → T` exposes `Nat.rec` via δβ and is DECLINED as unsupported (§5 rule 5)!
  let recViaNatRecDef : Export.Decl :=
    .def { name := `RecViaNatRec, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType
        (.app (.app (.app (.app (.const ``Nat.rec (.succ (.succ .zero) :: List.nil))
          (.lam eNat eType)) (.bvar 0)) (.lam eNat (.lam eType eNat))) eNatZero))
      .safe (.regular 0)
  let tNatRecField : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `RecViaNatRec List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5NatRecFieldOk :=
    failsWith (checkRawDecls 300 (rawNatDecl :: recViaNatRecDef :: tNatRecField :: List.nil))
      (.decline .unsupported)
  -- Step 5b: reabstracted binder `(n : Nat) → (let X : Type := T; Nat)` accepted as ordinary
  -- (syntactic `T` inside literal `Π` sets `isRec := true, isReflexive := true` per §9,
  -- while §5 WHNF reabstracts and classifies the field as ordinary!)
  let tReabsOrd : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.forallE eNat (.letE eType eT eNat)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5ReabsOrdOk := match checkRawDecls 300 (rawNatDecl :: tReabsOrd :: List.nil) with
    | .ok st =>
      match st.table.get? `T with
      | some (.ind pos 0) =>
        match st.kE[pos]? with
        | some (.inductive kI) =>
          match kI.ctors[0]?.bind (·[0]?) with
          | some kc => kc.ordinary.size == 1 && kc.recursive.size == 0
          | none => false
        | _ => false
      | _ => false
    | .error _ => false
  -- Step 5c: non-positive `(T → Nat) → T` rejected
  let tNeg : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.forallE eT eNat) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5NegRej := failsWith (checkRawDecls 300 (rawNatDecl :: tNeg :: List.nil)) (.reject .positivity)
  -- Helper containers `Box.{u} (α : Sort u)` and `Opt (α : Type)`
  let eBoxU (u : Export.Level) := Export.Expr.const `Box (u :: List.nil)
  let boxPolyDecl : Export.Decl :=
    .inductive
      ({ name := `Box, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (.sort (.succ (.param `u))),
         numParams := 1, numIndices := 0, all := `Box :: List.nil, ctors := `Box.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Box.mk, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (.forallE (.bvar 0) (.app (eBoxU (.param `u)) (.bvar 1))),
         induct := `Box, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let optDecl : Export.Decl :=
    .inductive
      ({ name := `Opt, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `Opt :: List.nil, ctors := `Opt.some :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Opt.some, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.app (.const `Opt List.nil) (.bvar 1))),
         induct := `Opt, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  -- Step 6a: dead `let` in parameter domain (`Box Nat`) does not trigger nested discovery (`numNested = 0`)
  let tDeadParamLet : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil,
         type := .forallE (.letE eType (.app (eBoxU .zero) eNat) eType) eType,
         numParams := 1, numIndices := 0, all := `T :: List.nil, ctors := `T.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.letE eType (.app (eBoxU .zero) eNat) eType) (.app eT (.bvar 0)),
         induct := `T, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let s6DeadParamOk :=
    (checkRawDecls 300 (rawNatDecl :: boxPolyDecl :: tDeadParamLet :: List.nil)).isOk
  -- Step 6b: container whose constructor lacks structural owner prefix `BadC` rejected when nested
  let badCDecl : Export.Decl :=
    .inductive
      ({ name := `BadC, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `BadC :: List.nil, ctors := `BadC_mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `BadC_mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.app (.const `BadC List.nil) (.bvar 1))),
         induct := `BadC, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tBadCNested : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `BadC List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s6PrefixRej :=
    (checkRawDecls 300 (badCDecl :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (badCDecl :: tBadCNested :: List.nil)) (.reject .shape)
  -- Step 6c: multi-round nested-of-nested `Opt (Box.{0} T)` accepted from retained `indSources`
  let tNested2 : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 2,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `Opt List.nil) (.app (eBoxU .zero) eT)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s6MultiRoundOk :=
    (checkRawDecls 300 (boxPolyDecl :: optDecl :: tNested2 :: List.nil)).isOk
  -- Step 7a: raw-level key distinction (`Box.{u} T.{u}` vs `Box.{max u 0} T.{u}` → 2 views, NOT 1)
  let eTU := Export.Expr.const `T (.param `u :: List.nil)
  let mkRawKeyDecl (nn : Nat) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := `u :: List.nil, type := .sort (.succ (.param `u)),
         numParams := 0, numIndices := 0, all := `T :: List.nil, ctors := `T.mk :: List.nil,
         numNested := nn, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := `u :: List.nil,
         type := .forallE (.app (eBoxU (.param `u)) eTU)
           (.forallE (.app (eBoxU (.max (.param `u) .zero)) eTU) eTU),
         induct := `T, cidx := 0, numParams := 0, numFields := 2, isUnsafe := false } :: List.nil)
      List.nil
  let s7RawKeyDistOk :=
    (checkRawDecls 300 (boxPolyDecl :: mkRawKeyDecl 2 :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (boxPolyDecl :: mkRawKeyDecl 1 :: List.nil)) (.reject .shape)
  -- Step 7b: `has_own_prefix` conservative decline (`Pair.{1} T (Pair.{0} T)` → `.decline .nested`)
  -- `Pair.{u} (α : Type) (β : Type u) : Type` so `Pair.{0} T : Type → Type : Type 1` is well-typed
  -- and its spine `[T]` is a strict prefix of `Pair.{1}`'s params `[T, Pair.{0} T]`!
  let ePairU (u : Export.Level) := Export.Expr.const `Pair (u :: List.nil)
  let pairDecl : Export.Decl :=
    .inductive
      ({ name := `Pair, levelParams := `u :: List.nil,
         type := .forallE eType (.forallE (.sort (.succ (.param `u))) eType),
         numParams := 2, numIndices := 0, all := `Pair :: List.nil, ctors := `Pair.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Pair.mk, levelParams := `u :: List.nil,
         type := .forallE eType (.forallE (.sort (.succ (.param `u)))
           (.forallE (.bvar 1) (.app (.app (ePairU (.param `u)) (.bvar 2)) (.bvar 1)))),
         induct := `Pair, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tOwnPrefix : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.app (ePairU (.succ .zero)) eT) (.app (ePairU .zero) eT)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s7OwnPrefixDecline :=
    failsWith (checkRawDecls 300 (pairDecl :: tOwnPrefix :: List.nil)) (.decline .nested)
  -- Step 7c: `ordinaryGroupsAcyclic` cycle guard declines with `.decline .nested`
  let cycGroups : Array AuxGroup := #[
    { base := 0, size := 1, containerPos := 1, isOrdinary := true, members := `C1 :: List.nil,
      levels := List.nil, params := List.nil },
    { base := 1, size := 1, containerPos := 2, isOrdinary := true, members := `C2 :: List.nil,
      levels := List.nil, params := List.nil }
  ]
  let cycAuxRepl : Array (Array Export.Expr) := #[
    #[.const (auxPlaceholderName 1) List.nil],
    #[.const (auxPlaceholderName 0) List.nil]
  ]
  let s7GroupCycleDecline :=
    failsWith (checkStep7NestedGuards cycGroups cycAuxRepl) (.decline .nested)
  let _ := eType1
  let _ := eNatRec3
  s5NatRecFieldOk && s5ReabsOrdOk && s5NegRej &&
  s6DeadParamOk && s6PrefixRej && s6MultiRoundOk &&
  s7RawKeyDistOk && s7OwnPrefixDecline && s7GroupCycleDecline
#guard testAdmissionSteps5to7

/-- `lab/ideas/kernel-soundness/inductive-admission.md` Steps 8–9 regression suite:
1. §8.1 Common semantic result level:
   - mutual primary formers at `Sort (max u 0)` vs `Sort u` accepted;
   - non-homogeneous auxiliary view (`PropBox : Type → Prop` in `T : Type`) rejected;
   - 0-constructor auxiliary view (`EmptyBox : Type → Type 1` in `T : Type`) rejected.
2. §8.2 Global field-sort disjunction (`L ≡ 0 ∨ b ≤ L`, NOT `imax b L ≤ L`):
   - `Bad.{u} : Sort u | mk : Nat → Bad.{u}` (`L = u`, `b = 1`) rejected;
   - `Nonempty.{u} (α : Sort u) : Prop | intro : α → Nonempty α` (`L = 0`) accepted;
   - `Refl.{u} : Sort u | mk : (Nat → Refl.{u}) → Refl.{u}` (`b = imax 1 u ≤ u`) accepted;
   - `ReflBig.{u} : Sort u | mk : (Type 1 → ReflBig.{u}) → ReflBig.{u}` (`b = imax 3 u ≰ u`) rejected.
3. §8.3 Homogeneous possibly-zero nested blocks decline with `.decline .nested` (not `.reject .shape`):
   - `PropBox (α : Prop) : Prop` with `TProp : Prop` → `.decline .nested`;
   - `SortBox.{u} (α : Sort u) : Sort u` with `PolySortT.{u} : Sort u` → `.decline .nested`.
4. §8.4 Expanded-block `only_prop` and `isK`:
   - single-ctor `Prop` with bare index recovery (`WrapIdx : Type → Prop | mk : (a : Type) → WrapIdx a`)
     allows large elimination (`only_prop = false`), whereas non-bare (`WrapNonBare`) requires `only_prop = true`;
   - semantically zero `P.{u} : Sort (imax u 0) | mk : P.{u}` requires `k = true` (`k = false` rejected);
   - 0-ctor mutual `Prop` (`A, B : Prop`) requires `only_prop = true` (`m + N = 2 > 1`).
5. §9 Metadata (`isRec`/`isReflexive` over expanded constructors before WHNF):
   - reflexive occurrence inside a copied auxiliary constructor (`Cont (α : Type) | mk : (Nat → α) → Cont α`,
     `T : Type | node : Cont T → T`) requires `isReflexive = true` (`false` rejected);
   - `FnAlias X := Nat → X` (`T | mk : FnAlias T → T`) requires `isReflexive = false` (`true` rejected). -/
def testAdmissionSteps8to9 : Bool :=
  let eT := Export.Expr.const `T List.nil
  let eType1 := Export.Expr.sort (.succ (.succ .zero))
  -- 8.1a: mutual primary formers at `Sort (max u 0)` vs `Sort u` accepted
  let mutSemLvl : Export.Decl :=
    .inductive
      ({ name := `M1, levelParams := `u :: List.nil, type := .sort (.max (.param `u) .zero),
         numParams := 0, numIndices := 0, all := `M1 :: `M2 :: List.nil, ctors := List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } ::
       { name := `M2, levelParams := `u :: List.nil, type := .sort (.param `u),
         numParams := 0, numIndices := 0, all := `M1 :: `M2 :: List.nil, ctors := List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let s81MutSemOk := (checkRawDecls 200 (mutSemLvl :: List.nil)).isOk
  -- 8.1b: non-homogeneous auxiliary view with constructors (`PropBox : Type → Prop` in `T : Type`) rejected
  let propBoxType : Export.Decl :=
    .inductive
      ({ name := `PropBoxT, levelParams := List.nil, type := .forallE eType eProp,
         numParams := 1, numIndices := 0, all := `PropBoxT :: List.nil, ctors := `PropBoxT.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `PropBoxT.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.app (.const `PropBoxT List.nil) (.bvar 1))),
         induct := `PropBoxT, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tNonHomCtor : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `PropBoxT List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s81NonHomRej := failsWith (checkRawDecls 300 (propBoxType :: tNonHomCtor :: List.nil)) (.reject .shape)
  -- 8.1c: 0-constructor auxiliary view at different level (`EmptyBox : Type → Type 1` in `T : Type`) rejected
  let emptyBox1 : Export.Decl :=
    .inductive
      ({ name := `EmptyBox1, levelParams := List.nil, type := .forallE eType eType1,
         numParams := 1, numIndices := 0, all := `EmptyBox1 :: List.nil, ctors := List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let tZeroCtorAuxBadLvl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `EmptyBox1 List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s81ZeroCtorAuxRej := failsWith (checkRawDecls 300 (emptyBox1 :: tZeroCtorAuxBadLvl :: List.nil)) (.reject .shape)
  -- 8.2a: `Bad.{u} : Sort u | mk : Nat → Bad.{u}` rejected (L = u, b = 1: neither u ≡ 0 nor 1 ≤ u)
  let eBadU := Export.Expr.const `Bad (.param `u :: List.nil)
  let badSortU : Export.Decl :=
    .inductive
      ({ name := `Bad, levelParams := `u :: List.nil, type := .sort (.param `u),
         numParams := 0, numIndices := 0, all := `Bad :: List.nil, ctors := `Bad.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Bad.mk, levelParams := `u :: List.nil, type := .forallE eNat eBadU,
         induct := `Bad, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s82BadSortURej := failsWith (checkRawDecls 300 (rawNatDecl :: badSortU :: List.nil)) (.reject .shape)
  -- 8.2b: `Nonempty.{u} (α : Sort u) : Prop | intro : α → Nonempty α` accepted (L = 0)
  let nonemptyDecl : Export.Decl :=
    .inductive
      ({ name := `MyNonempty, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) eProp,
         numParams := 1, numIndices := 0, all := `MyNonempty :: List.nil, ctors := `MyNonempty.intro :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `MyNonempty.intro, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0)
           (.app (.const `MyNonempty (.param `u :: List.nil)) (.bvar 1))),
         induct := `MyNonempty, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s82NonemptyOk := (checkRawDecls 300 (nonemptyDecl :: List.nil)).isOk
  -- 8.2c: `Refl.{u} : Sort u | mk : (Nat → Refl.{u}) → Refl.{u}` accepted (b = imax 1 u ≤ u)
  let eReflU := Export.Expr.const `ReflU (.param `u :: List.nil)
  let reflUDecl : Export.Decl :=
    .inductive
      ({ name := `ReflU, levelParams := `u :: List.nil, type := .sort (.param `u),
         numParams := 0, numIndices := 0, all := `ReflU :: List.nil, ctors := `ReflU.mk :: List.nil,
         numNested := 0, isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `ReflU.mk, levelParams := `u :: List.nil,
         type := .forallE (.forallE eNat eReflU) eReflU,
         induct := `ReflU, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s82ReflUOk := (checkRawDecls 300 (rawNatDecl :: reflUDecl :: List.nil)).isOk
  -- 8.2d: `ReflBig.{u} : Sort u | mk : (Type 1 → ReflBig.{u}) → ReflBig.{u}` rejected (imax 2 u ≰ u)
  let eReflBig := Export.Expr.const `ReflBig (.param `u :: List.nil)
  let reflBigDecl : Export.Decl :=
    .inductive
      ({ name := `ReflBig, levelParams := `u :: List.nil, type := .sort (.param `u),
         numParams := 0, numIndices := 0, all := `ReflBig :: List.nil, ctors := `ReflBig.mk :: List.nil,
         numNested := 0, isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `ReflBig.mk, levelParams := `u :: List.nil,
         type := .forallE (.forallE eType1 eReflBig) eReflBig,
         induct := `ReflBig, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s82ReflBigRej := failsWith (checkRawDecls 300 (reflBigDecl :: List.nil)) (.reject .shape)
  -- 8.3a: homogeneous nested `Prop` (`PropBox (α : Prop) : Prop`, `TProp : Prop`) → `.decline .nested`
  let propBoxProp : Export.Decl :=
    .inductive
      ({ name := `PropBox, levelParams := List.nil, type := .forallE eProp eProp,
         numParams := 1, numIndices := 0, all := `PropBox :: List.nil, ctors := `PropBox.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `PropBox.mk, levelParams := List.nil,
         type := .forallE eProp (.forallE (.bvar 0) (.app (.const `PropBox List.nil) (.bvar 1))),
         induct := `PropBox, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tPropNested : Export.Decl :=
    .inductive
      ({ name := `TProp, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
         all := `TProp :: List.nil, ctors := `TProp.seed :: `TProp.node :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `TProp.seed, levelParams := List.nil, type := .const `TProp List.nil,
         induct := `TProp, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := `TProp.node, levelParams := List.nil,
         type := .forallE (.app (.const `PropBox List.nil) (.const `TProp List.nil)) (.const `TProp List.nil),
         induct := `TProp, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s83PropNestedDecline :=
    failsWith (checkRawDecls 300 (propBoxProp :: tPropNested :: List.nil)) (.decline .nested)
  -- 8.3b: homogeneous nested `Sort u` (`SortBox.{u} (α : Sort u) : Sort u`, `PolySortT.{u} : Sort u`) → `.decline .nested`
  let eSBoxU := Export.Expr.const `SortBox (.param `u :: List.nil)
  let sortBoxDecl : Export.Decl :=
    .inductive
      ({ name := `SortBox, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.sort (.param `u)),
         numParams := 1, numIndices := 0, all := `SortBox :: List.nil, ctors := `SortBox.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `SortBox.mk, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0) (.app eSBoxU (.bvar 1))),
         induct := `SortBox, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let ePolyT := Export.Expr.const `PolySortT (.param `u :: List.nil)
  let polySortTDecl : Export.Decl :=
    .inductive
      ({ name := `PolySortT, levelParams := `u :: List.nil, type := .sort (.param `u),
         numParams := 0, numIndices := 0, all := `PolySortT :: List.nil, ctors := `PolySortT.node :: List.nil,
         numNested := 1, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `PolySortT.node, levelParams := `u :: List.nil,
         type := .forallE (.app eSBoxU ePolyT) ePolyT,
         induct := `PolySortT, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s83SortUNestedDecline :=
    failsWith (checkRawDecls 300 (sortBoxDecl :: polySortTDecl :: List.nil)) (.decline .nested)
  -- 8.4a: `WrapIdx : Type → Prop | mk : (a : Type) → WrapIdx a` has `largeElim = true` (bare index recovery)
  -- vs `WrapNonBare : Type → Prop | mk : (a : Type) → WrapNonBare Nat` has `largeElim = false`
  let wrapIdxDecl : Export.Decl :=
    .inductive
      ({ name := `WrapIdx, levelParams := List.nil, type := .forallE eType eProp,
         numParams := 0, numIndices := 1, all := `WrapIdx :: List.nil, ctors := `WrapIdx.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `WrapIdx.mk, levelParams := List.nil,
         type := .forallE eType (.app (.const `WrapIdx List.nil) (.bvar 0)),
         induct := `WrapIdx, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let wrapNonBareDecl : Export.Decl :=
    .inductive
      ({ name := `WrapNonBare, levelParams := List.nil, type := .forallE eType eProp,
         numParams := 0, numIndices := 1, all := `WrapNonBare :: List.nil, ctors := `WrapNonBare.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `WrapNonBare.mk, levelParams := List.nil,
         type := .forallE eType (.app (.const `WrapNonBare List.nil) eNat),
         induct := `WrapNonBare, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s84BareIdxOk := match checkRawDecls 300 (rawNatDecl :: wrapIdxDecl :: wrapNonBareDecl :: List.nil) with
    | .ok st =>
      match st.table.get? `WrapIdx, st.table.get? `WrapNonBare with
      | some (.ind p1 0), some (.ind p2 0) =>
        match st.kE[p1]?, st.kE[p2]? with
        | some (.inductive k1), some (.inductive k2) => k1.largeElim && !k2.largeElim
        | _, _ => false
      | _, _ => false
    | .error _ => false
  -- 8.4b: semantically zero `P.{u} : Sort (imax u 0) | mk : P.{u}` requires `k = true`
  let ePU := Export.Expr.const `PZero (.param `u :: List.nil)
  let ePUmk := Export.Expr.const `PZero.mk (.param `u :: List.nil)
  let mkPZero (kFlag : Bool) : Export.Decl :=
    let recTy : Export.Expr :=
      .forallE (.forallE ePU (.sort (.param `elim)))
        (.forallE (.app (.bvar 0) ePUmk)
          (.forallE ePU (.app (.bvar 2) (.bvar 0))))
    let recRhs : Export.Expr :=
      .lam (.forallE ePU (.sort (.param `elim)))
        (.lam (.app (.bvar 0) ePUmk) (.bvar 0))
    .inductive
      ({ name := `PZero, levelParams := `u :: List.nil, type := .sort (.imax (.param `u) .zero),
         numParams := 0, numIndices := 0, all := `PZero :: List.nil, ctors := `PZero.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `PZero.mk, levelParams := `u :: List.nil, type := ePU,
         induct := `PZero, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      ({ name := `PZero.rec, levelParams := `elim :: `u :: List.nil, type := recTy,
         all := `PZero :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `PZero.mk, nfields := 0, rhs := recRhs } :: List.nil,
         k := kFlag, isUnsafe := false } :: List.nil)
  let s84SemZeroKOk :=
    (checkRawDecls 300 (mkPZero true :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (mkPZero false :: List.nil)) (.reject .shape)
  -- 9a: reflexive occurrence ONLY inside a copied auxiliary constructor (`Cont (α : Type) | mk : (Nat → α) → Cont α`)
  let contDecl : Export.Decl :=
    .inductive
      ({ name := `Cont, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `Cont :: List.nil, ctors := `Cont.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Cont.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.forallE eNat (.bvar 1)) (.app (.const `Cont List.nil) (.bvar 1))),
         induct := `Cont, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let mkContNested (isRefl : Bool) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.node :: List.nil, numNested := 1,
         isRec := true, isReflexive := isRefl, isUnsafe := false } :: List.nil)
      ({ name := `T.node, levelParams := List.nil,
         type := .forallE (.app (.const `Cont List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s9AuxReflOk :=
    (checkRawDecls 300 (rawNatDecl :: contDecl :: mkContNested true :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (rawNatDecl :: contDecl :: mkContNested false :: List.nil)) (.reject .shape)
  -- 9b: `FnAlias X := Nat → X` contributes NO literal Π to `isReflexive` before WHNF
  let fnAliasDef : Export.Decl :=
    .def { name := `FnAlias, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType (.forallE eNat (.bvar 1))) .safe .abbrev
  let mkFnAliasT (isRefl : Bool) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := isRefl, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `FnAlias List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s9FnAliasOk :=
    (checkRawDecls 300 (rawNatDecl :: fnAliasDef :: mkFnAliasT false :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (rawNatDecl :: fnAliasDef :: mkFnAliasT true :: List.nil)) (.reject .shape)
  -- 8.4c: 0-ctor mutual `Prop` (`A, B : Prop`) requires `only_prop = true` (arity 0 accepted, arity 1 rejected)
  let eMutA : Export.Expr := .const `MutPropA List.nil
  let eMutB : Export.Expr := .const `MutPropB List.nil
  let mkMutPropZeroCtor (large : Bool) : Export.Decl :=
    let recLps := if large then `u :: List.nil else List.nil
    let motLvl := if large then Export.Level.param `u else .zero
    let aRecTy : Export.Expr :=
      .forallE (.forallE eMutA (.sort motLvl))
        (.forallE (.forallE eMutB (.sort motLvl))
          (.forallE eMutA (.app (.bvar 2) (.bvar 0))))
    .inductive
      ({ name := `MutPropA, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
         all := `MutPropA :: `MutPropB :: List.nil, ctors := List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } ::
       { name := `MutPropB, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
         all := `MutPropA :: `MutPropB :: List.nil, ctors := List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil
      ({ name := `MutPropA.rec, levelParams := recLps, type := aRecTy,
         all := `MutPropA :: `MutPropB :: List.nil, numParams := 0, numIndices := 0,
         numMotives := 2, numMinors := 0, rules := List.nil, k := false, isUnsafe := false } :: List.nil)
  let s84MutPropZeroCtorOk :=
    (checkRawDecls 200 (mkMutPropZeroCtor false :: List.nil)).isOk &&
    failsWith (checkRawDecls 200 (mkMutPropZeroCtor true :: List.nil)) (.reject .shape)
  s81MutSemOk && s81NonHomRej && s81ZeroCtorAuxRej &&
  s82BadSortURej && s82NonemptyOk && s82ReflUOk && s82ReflBigRej &&
  s83PropNestedDecline && s83SortUNestedDecline &&
  s84BareIdxOk && s84SemZeroKOk && s84MutPropZeroCtorOk &&
  s9AuxReflOk && s9FnAliasOk
#guard testAdmissionSteps8to9

/-- Steps 5–7 regression witnesses (positivity, sibling prefix, positional levels, ι decline, fuel):
1. Unreduced `let` in exposed Π domain: `T.mk : ((x : (let X : Type := T; Nat)) → T) → T` REJECTED (`.reject .positivity`).
2. Unreduced β-redex in exposed Π domain: `T.mk : ((Nat → (fun _ : Type => Nat) T) → Nat) → T` REJECTED (`.reject .positivity`).
3. Annotation in exposed Π domain: `T.mk : (optParam Nat (g T) → T) → T` REJECTED before annotation stripping.
4. Unreduced β-redex in recursive leaf index: `T : Nat → Type | mk : T ((fun _ : Type => Nat.zero) (T Nat.zero)) → T Nat.zero` REJECTED.
5. Non-literal sibling prefix: copying mutual sibling `B : Fam` REJECTED (`.reject .shape`).
6. Positional level alpha-invariance: `C.{v}` vs `C.{u}` with `Box.{max v 0} α` produce identical 3 views (positional unchanged-child test).
7. Copied field needing ι (`R X := Nat.rec (fun _ => Type) X (fun _ _ => Nat) Nat.zero`) DECLINED (`.decline .unsupported`).
8. Positive-fuel exhaustion: `T (α : Type) : Type` at `fuel = 1` returns `.decline .unreducedOccurrence` (not `.reject`). -/
def testAdmissionReview5to7Witnesses : Bool :=
  let eT : Export.Expr := .const `T List.nil
  -- 1. Unreduced `let` in exposed Π domain
  let d1Decl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.forallE (.letE eType eT eNat) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let d1Rej := failsWith (checkRawDecls 300 (rawNatDecl :: d1Decl :: List.nil)) (.reject .positivity)
  -- 2. Unreduced β-redex in exposed Π domain
  let p1aDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.forallE (.forallE eNat (.app (.lam eType eNat) eT)) eNat) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let p1aRej := failsWith (checkRawDecls 300 (rawNatDecl :: p1aDecl :: List.nil)) (.reject .positivity)
  -- 3. `optParam Nat (g T)` in exposed Π domain rejected BEFORE `unannotatedK`
  let optParamDef : Export.Decl :=
    .def { name := `optParam, levelParams := `u :: List.nil,
           type := .forallE (.sort (.param `u)) (.forallE (.bvar 0) (.sort (.param `u))) }
      (.lam (.sort (.param `u)) (.lam (.bvar 0) (.bvar 1))) .safe .abbrev
  let gAx : Export.Decl :=
    .axiom { name := `g, levelParams := List.nil, type := .forallE eType eNat } false
  let eOpt : Export.Expr := .const `optParam (.succ .zero :: List.nil)
  let p1bDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.forallE (.app (.app eOpt eNat) (.app (.const `g List.nil) eT)) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let p1bRej := failsWith (checkRawDecls 300 (rawNatDecl :: optParamDef :: gAx :: p1bDecl :: List.nil))
    (.reject .positivity)
  -- 4. Unreduced β-redex in recursive leaf index
  let p1cDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .forallE eNat eType, numParams := 0, numIndices := 1,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app eT (.app (.lam eType eNatZero) (.app eT eNatZero))) (.app eT eNatZero),
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let p1cRej := failsWith (checkRawDecls 300 (rawNatDecl :: p1cDecl :: List.nil)) (.reject .positivity)
  -- 5. Copying mutual sibling `B : Fam` (non-literal parameter prefix) rejected
  let famDef : Export.Decl :=
    .def { name := `Fam, levelParams := List.nil, type := .sort (.succ (.succ .zero)) }
      (.forallE eType eType) .safe .abbrev
  let eA : Export.Expr := .const `A List.nil
  let eB : Export.Expr := .const `B List.nil
  let mutAB : Export.Decl :=
    .inductive
      ({ name := `A, levelParams := List.nil, type := .forallE eType eType, numParams := 1, numIndices := 0,
         all := `A :: `B :: List.nil, ctors := `A.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } ::
       { name := `B, levelParams := List.nil, type := .const `Fam List.nil, numParams := 1, numIndices := 0,
         all := `A :: `B :: List.nil, ctors := `B.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `A.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.app eA (.bvar 1))),
         induct := `A, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } ::
       { name := `B.mk, levelParams := List.nil,
         type := .forallE eType (.app eB (.bvar 0)),
         induct := `B, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let tCopyBadSib : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 2,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := .forallE (.app eA eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let d2Rej := failsWith (checkRawDecls 300 (famDef :: mutAB :: tCopyBadSib :: List.nil)) (.reject .shape)
  -- 6. `C.{v}` vs `C.{u}` with `Box.{max v 0} α` produce identical 3 views
  let boxU : Export.Decl :=
    .inductive
      ({ name := `Box, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (.sort (.succ (.param `u))),
         numParams := 1, numIndices := 0, all := `Box :: List.nil, ctors := `Box.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Box.mk, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u)))
           (.forallE (.bvar 0) (.app (.const `Box (.param `u :: List.nil)) (.bvar 1))),
         induct := `Box, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let mkContLvl (lp : Lean.Name) (cName : Lean.Name) : Export.Decl :=
    let eBox1 : Export.Expr := .const `Box (.max (.param lp) .zero :: List.nil)
    let eBox2 : Export.Expr := .const `Box (.param lp :: List.nil)
    let eC : Export.Expr := .const cName (.param lp :: List.nil)
    .inductive
      ({ name := cName, levelParams := lp :: List.nil,
         type := .forallE (.sort (.succ (.param lp))) (.sort (.succ (.param lp))),
         numParams := 1, numIndices := 0, all := cName :: List.nil,
         ctors := (Lean.Name.str cName "mk") :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := Lean.Name.str cName "mk", levelParams := lp :: List.nil,
         type := .forallE (.sort (.succ (.param lp)))
           (.forallE (.app eBox1 (.bvar 0)) (.forallE (.app eBox2 (.bvar 1)) (.app eC (.bvar 2)))),
         induct := cName, cidx := 0, numParams := 1, numFields := 2, isUnsafe := false } :: List.nil)
      List.nil
  let mkNestedLvl (cName : Lean.Name) : Export.Decl :=
    let eTU : Export.Expr := .const `T (.param `u :: List.nil)
    .inductive
      ({ name := `T, levelParams := `u :: List.nil, type := .sort (.succ (.param `u)),
         numParams := 0, numIndices := 0, all := `T :: List.nil, ctors := `T.mk :: List.nil,
         numNested := 3, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := `u :: List.nil,
         type := .forallE (.app (.const cName (.param `u :: List.nil)) eTU) eTU,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let d3PositionalOk :=
    (checkRawDecls 300 (boxU :: mkContLvl `v `Cv :: mkNestedLvl `Cv :: List.nil)).isOk &&
    (checkRawDecls 300 (boxU :: mkContLvl `u `Cu :: mkNestedLvl `Cu :: List.nil)).isOk
  -- 7. Copied field needing ι (`R X := Nat.rec (fun _ => Type) X (fun _ _ => Nat) Nat.zero`)
  -- exposes `Nat.rec` via δβ and is DECLINED as unsupported (§5 rule 5).
  let rIotaDef : Export.Decl :=
    .def { name := `R, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType
        (.app (.app (.app (.app (.const ``Nat.rec (.succ (.succ .zero) :: List.nil))
          (.lam eNat eType)) (.bvar 0)) (.lam eNat (.lam eType eNat))) eNatZero))
      .safe (.regular 1)
  let cIotaDecl : Export.Decl :=
    .inductive
      ({ name := `C, levelParams := List.nil, type := .forallE eType eType, numParams := 1, numIndices := 0,
         all := `C :: List.nil, ctors := `C.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `C.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.app (.const `R List.nil) (.bvar 0)) (.app (.const `C List.nil) (.bvar 1))),
         induct := `C, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tIotaNested : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `C List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let d4IotaCheckOk :=
    failsWith (checkRawDecls 300 (rawNatDecl :: rIotaDef :: cIotaDecl :: tIotaNested :: List.nil))
      (.decline .unsupported)
  -- 8. Positive-fuel exhaustion (`fuel = 1`) declines with `.decline .unreducedOccurrence`
  let tParamEmpty : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .forallE eType eType, numParams := 1, numIndices := 0,
         all := `T :: List.nil, ctors := List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let d5FuelDecline := failsWith (checkRawDecls 1 (tParamEmpty :: List.nil)) (.decline .unreducedOccurrence)
  d1Rej && p1aRej && p1bRej && p1cRej &&
  d2Rej && d3PositionalOk && d4IotaCheckOk && d5FuelDecline
#guard testAdmissionReview5to7Witnesses

/-- `lab/ideas/kernel-soundness/inductive-admission.md` Steps 10–13 regression suite:
1. §10a Self-redex rule (`Or.rec a b M l r (Or.inl a b h)`) REJECTED by exact structural
   `eqProjExpr` (while canonical `l h` is ACCEPTED).
2. §10b Dead projection in a supplied rule RHS REJECTED (even though convertible to the canonical RHS).
3. §10c Non-canonical β-expanded `rec.type` REJECTED (while alpha-renamed rec universe param ACCEPTED).
4. §10d Nested `Tree` with `List` recursors (`Tree.rec`, `Tree.rec_1`) ACCEPTED, and mutating a rule
   RHS on `Tree.rec_1` REJECTED.
5. §11 `instExportLevel` preserves unchanged positional `max u 0` while simplifying changed nodes.
6. §12 `Quot` requires canonical `Eq`/`Eq.refl` and sequential prerequisites.
7. §13 Reserved 23-name builtin manifest rejects malformed `axiom`/`def`/`inductive` and recursor
   collisions, while accepting canonical prelude builtins (`False`, `True`, `Eq`, `Nat`, `Bool`,
   `Nonempty`, `Iff`, `propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`). -/
def testAdmissionSteps10to13 : Bool :=
  let eOr : Export.Expr := .const `Or List.nil
  let eOrInl : Export.Expr := .const `Or.inl List.nil
  let eOrInr : Export.Expr := .const `Or.inr List.nil
  let eOrRec : Export.Expr := .const `Or.rec List.nil
  let orRecTy : Export.Expr :=
    .forallE eProp (.forallE eProp
      (.forallE (.forallE (.app (.app eOr (.bvar 1)) (.bvar 0)) eProp)
        (.forallE (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eOrInl (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE (.forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app eOrInr (.bvar 4)) (.bvar 3)) (.bvar 0))))
            (.forallE (.app (.app eOr (.bvar 4)) (.bvar 3)) (.app (.bvar 3) (.bvar 0)))))))
  let orWrapLam (body : Export.Expr) : Export.Expr :=
    .lam eProp (.lam eProp
      (.lam (.forallE (.app (.app eOr (.bvar 1)) (.bvar 0)) eProp)
        (.lam (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eOrInl (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.lam (.forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app eOrInr (.bvar 4)) (.bvar 3)) (.bvar 0))))
            body))))
  let orInlCanon := orWrapLam (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))
  let orInrCanon := orWrapLam (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0)))
  let orInlSelfRedex := orWrapLam (.lam (.bvar 4)
    (.app (.app (.app (.app (.app (.app eOrRec (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.app (.app eOrInl (.bvar 5)) (.bvar 4)) (.bvar 0))))
  let mkOrDecl (inlRhs : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `Or, levelParams := List.nil, type := .forallE eProp (.forallE eProp eProp),
         numParams := 2, numIndices := 0, all := `Or :: List.nil, ctors := `Or.inl :: `Or.inr :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Or.inl, levelParams := List.nil,
         type := .forallE eProp (.forallE eProp (.forallE (.bvar 1) (.app (.app eOr (.bvar 2)) (.bvar 1)))),
         induct := `Or, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false } ::
       { name := `Or.inr, levelParams := List.nil,
         type := .forallE eProp (.forallE eProp (.forallE (.bvar 0) (.app (.app eOr (.bvar 2)) (.bvar 1)))),
         induct := `Or, cidx := 1, numParams := 2, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Or.rec, levelParams := List.nil, type := orRecTy,
         all := `Or :: List.nil, numParams := 2, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := `Or.inl, nfields := 1, rhs := inlRhs } ::
           { ctor := `Or.inr, nfields := 1, rhs := orInrCanon } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let s10aSelfRedexRej :=
    (checkRawDecls 300 (mkOrDecl orInlCanon :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (mkOrDecl orInlSelfRedex :: List.nil)) (.reject .shape)
  -- 10b: Dead projection in rule RHS rejected
  let eBox : Export.Expr := .const `Box List.nil
  let eBoxMk : Export.Expr := .const `Box.mk List.nil
  let boxRecTy : Export.Expr :=
    .forallE (.forallE eBox (.sort (.param `u)))
      (.forallE (.forallE eNat (.app (.bvar 1) (.app eBoxMk (.bvar 0))))
        (.forallE eBox (.app (.bvar 2) (.bvar 0))))
  let boxCanonRhs : Export.Expr :=
    .lam (.forallE eBox (.sort (.param `u)))
      (.lam (.forallE eNat (.app (.bvar 1) (.app eBoxMk (.bvar 0))))
        (.lam eNat (.app (.bvar 1) (.bvar 0))))
  let boxDeadProjRhs : Export.Expr :=
    .lam (.forallE eBox (.sort (.param `u)))
      (.lam (.forallE eNat (.app (.bvar 1) (.app eBoxMk (.bvar 0))))
        (.lam eNat (.letE eNat (.proj `Box 0 (.app eBoxMk (.bvar 0))) (.app (.bvar 2) (.bvar 1)))))
  let mkBoxDecl (rhs : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `Box, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `Box :: List.nil, ctors := `Box.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Box.mk, levelParams := List.nil, type := .forallE eNat eBox,
         induct := `Box, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Box.rec, levelParams := `u :: List.nil, type := boxRecTy,
         all := `Box :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `Box.mk, nfields := 1, rhs := rhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let s10bDeadProjRej :=
    (checkRawDecls 300 (rawNatDecl :: mkBoxDecl boxCanonRhs :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (rawNatDecl :: mkBoxDecl boxDeadProjRhs :: List.nil)) (.reject .shape)
  -- 10c: Non-canonical β-expanded `rec.type` rejected; alpha-renamed rec universe param accepted
  let boxBetaRecTy : Export.Expr := .app (.lam eType (.bvar 0)) boxRecTy
  let boxBetaDecl : Export.Decl :=
    .inductive
      ({ name := `Box, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `Box :: List.nil, ctors := `Box.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Box.mk, levelParams := List.nil, type := .forallE eNat eBox,
         induct := `Box, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Box.rec, levelParams := `u :: List.nil, type := boxBetaRecTy,
         all := `Box :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `Box.mk, nfields := 1, rhs := boxCanonRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let boxAlphaRecTy : Export.Expr :=
    .forallE (.forallE eBox (.sort (.param `motive_u)))
      (.forallE (.forallE eNat (.app (.bvar 1) (.app eBoxMk (.bvar 0))))
        (.forallE eBox (.app (.bvar 2) (.bvar 0))))
  let boxAlphaRhs : Export.Expr :=
    .lam (.forallE eBox (.sort (.param `motive_u)))
      (.lam (.forallE eNat (.app (.bvar 1) (.app eBoxMk (.bvar 0))))
        (.lam eNat (.app (.bvar 1) (.bvar 0))))
  let boxAlphaDecl : Export.Decl :=
    .inductive
      ({ name := `Box, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `Box :: List.nil, ctors := `Box.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Box.mk, levelParams := List.nil, type := .forallE eNat eBox,
         induct := `Box, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Box.rec, levelParams := `motive_u :: List.nil, type := boxAlphaRecTy,
         all := `Box :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1,
         rules := { ctor := `Box.mk, nfields := 1, rhs := boxAlphaRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let s10cRecTypeOk :=
    failsWith (checkRawDecls 300 (rawNatDecl :: boxBetaDecl :: List.nil)) (.reject .shape) &&
    (checkRawDecls 300 (rawNatDecl :: boxAlphaDecl :: List.nil)).isOk
  -- 11: `instExportLevel` positional unchanged-child preservation vs changed simplification
  let lMaxU0 : Export.Level := .max (.param `u) .zero
  let s11InstOk :=
    (instExportLevel (`u :: List.nil) (`v :: List.nil) (fun _ => .param `v) lMaxU0 == .max (.param `v) .zero) &&
    (instExportLevel (`u :: List.nil) (`v :: List.nil) (fun _ => .succ (.param `v)) lMaxU0 == .succ (.param `v))
  -- 13: Reserved 23-name builtin manifest rejections & canonical prelude acceptance
  let badAxNat : Export.Decl := .axiom { name := `Nat, levelParams := List.nil, type := eType } false
  let badDefFalse : Export.Decl := .def { name := `False, levelParams := List.nil, type := eType } eProp .safe .abbrev
  let badAxPropext : Export.Decl := .axiom { name := `propext, levelParams := List.nil, type := eProp } false
  let badAxTrust : Export.Decl := .axiom { name := `Lean.trustCompiler, levelParams := List.nil, type := eProp } false
  let canonFalse : Export.Decl :=
    .inductive
      ({ name := `False, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
         all := `False :: List.nil, ctors := List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let canonTrue : Export.Decl :=
    .inductive
      ({ name := `True, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
         all := `True :: List.nil, ctors := `True.intro :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `True.intro, levelParams := List.nil, type := .const `True List.nil,
         induct := `True, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let canonTrust : Export.Decl :=
    .axiom { name := `Lean.trustCompiler, levelParams := List.nil, type := .const `True List.nil } false
  let s13ManifestOk :=
    failsWith (checkRawDecls 200 (badAxNat :: List.nil)) (.reject .shape) &&
    failsWith (checkRawDecls 200 (badDefFalse :: List.nil)) (.reject .shape) &&
    failsWith (checkRawDecls 200 (badAxPropext :: List.nil)) (.reject .shape) &&
    failsWith (checkRawDecls 200 (badAxTrust :: List.nil)) (.reject .shape) &&
    (checkRawDecls 200 (canonFalse :: canonTrue :: canonTrust :: List.nil)).isOk
  s10aSelfRedexRej && s10bDeadProjRej && s10cRecTypeOk && s11InstOk && s13ManifestOk
#guard testAdmissionSteps10to13

/-- New §5 (`exposeHead` source β/ζ/δ) & §9 (`isRec` structure-shortcut gating) regression suite:
1. `Ignore (T p)` with `Ignore _ := Unit` classified ordinary by δβ.
2. `NatOf (T_OK α)` with `NatOf F := F Nat` classified recursive by δβ (with generated recursor verified).
3. `H ((fun _ : Type => Nat) T)` under rigid axiom `H : Type → Type` REJECTED (`.reject .positivity`).
4. Projection-headed copied field `R X := (Pack.mk X).carrier` DECLINED (`.decline .unsupported`).
5. Family-free field mentioning an earlier recursive local erased by δβ (`IgnoreVal x`) ACCEPTED ordinary.
6. `DTreeMap`-style copied container field needing one head β (`C F | mk : F Nat → C F` at `fun _ => T`) ACCEPTED.
7. §9 `isRec` gating: `T | mk : ((n : Nat) → (let X : Type := T; Nat)) → T` has `kI.isRec = true`,
   `kI.isStructure = false`, structure η REJECTED, primitive `.proj T 0` ACCEPTED. -/
def testAdmissionStep5ExposeHeadAndStep9IsRec : Bool :=
  let eType1 : Export.Expr := .sort (.succ (.succ .zero))
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  let eEq : Export.Expr := .const `Eq (.succ .zero :: List.nil)
  let eEqRefl : Export.Expr := .const `Eq.refl (.succ .zero :: List.nil)
  let canonEqDecl : Export.Decl :=
    .inductive
      ({ name := `Eq, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)),
         numParams := 2, numIndices := 1, all := `Eq :: List.nil, ctors := `Eq.refl :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Eq.refl, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0)
           (.app (.app (.app (.const `Eq (.param `u :: List.nil)) (.bvar 1)) (.bvar 0)) (.bvar 0))),
         induct := `Eq, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  -- 1. `Ignore (T p)` ordinary by δβ
  let ignoreDef : Export.Decl :=
    .def { name := `Ignore, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType eNat) .safe .abbrev
  let tIgnoreDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `T :: List.nil, ctors := `T.mk :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.app (.const `Ignore List.nil) (.app eT (.bvar 0))) (.app eT (.bvar 1))),
         induct := `T, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5IgnoreOk := match checkRawDecls 300 (rawNatDecl :: ignoreDef :: tIgnoreDecl :: List.nil) with
    | .ok st =>
      match st.table.get? `T with
      | some (.ind pos 0) =>
        match st.kE[pos]? with
        | some (.inductive kI) =>
          kI.isRec && !kI.isStructure &&
          (match kI.ctors[0]?.bind (·[0]?) with
           | some kc => kc.ordinary.size == 1 && kc.recursive.size == 0
           | none => false)
        | _ => false
      | _ => false
    | .error _ => false
  -- 2. `NatOf (T_OK α)` recursive by δβ (`NatOf F := F Nat`), with supplied recursor verified by §10!
  let natOfDef : Export.Decl :=
    .def { name := `NatOf, levelParams := List.nil, type := .forallE (.forallE eNat eType) eType }
      (.lam (.forallE eNat eType) (.app (.bvar 0) eNatZero)) .safe .abbrev
  let eTOk : Export.Expr := .const `T_OK List.nil
  let eTOkMk : Export.Expr := .const `T_OK.mk List.nil
  let tOkRecTy : Export.Expr :=
    -- (α : Type) (M : (n : Nat) → T_OK α n → Sort u)
    -- (h : (f : NatOf (T_OK α)) → M Nat.zero f → M Nat.zero (T_OK.mk α f))
    -- (n : Nat) (z : T_OK α n) → M n z
    .forallE eType
      (.forallE (.forallE eNat (.forallE (.app (.app eTOk (.bvar 1)) (.bvar 0)) (.sort (.param `u))))
        (.forallE
          (.forallE (.app (.const `NatOf List.nil) (.app eTOk (.bvar 1)))
            (.forallE (.app (.app (.bvar 1) eNatZero) (.bvar 0))
              (.app (.app (.bvar 2) eNatZero) (.app (.app eTOkMk (.bvar 3)) (.bvar 1)))))
          (.forallE eNat
            (.forallE (.app (.app eTOk (.bvar 3)) (.bvar 0))
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))
  let tOkRecRhs : Export.Expr :=
    .lam eType
      (.lam (.forallE eNat (.forallE (.app (.app eTOk (.bvar 1)) (.bvar 0)) (.sort (.param `u))))
        (.lam
          (.forallE (.app (.const `NatOf List.nil) (.app eTOk (.bvar 1)))
            (.forallE (.app (.app (.bvar 1) eNatZero) (.bvar 0))
              (.app (.app (.bvar 2) eNatZero) (.app (.app eTOkMk (.bvar 3)) (.bvar 1)))))
          (.lam (.app (.const `NatOf List.nil) (.app eTOk (.bvar 2)))
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.app (.const `T_OK.rec (.param `u :: List.nil))
                (.bvar 3)) (.bvar 2)) (.bvar 1)) eNatZero) (.bvar 0))))))
  let tOkDecl : Export.Decl :=
    .inductive
      ({ name := `T_OK, levelParams := List.nil, type := .forallE eType (.forallE eNat eType),
         numParams := 1, numIndices := 1, all := `T_OK :: List.nil, ctors := `T_OK.mk :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T_OK.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.app (.const `NatOf List.nil) (.app eTOk (.bvar 0)))
           (.app (.app eTOk (.bvar 1)) eNatZero)),
         induct := `T_OK, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `T_OK.rec, levelParams := `u :: List.nil, type := tOkRecTy,
         all := `T_OK :: List.nil, numParams := 1, numIndices := 1, numMotives := 1, numMinors := 1,
         rules := { ctor := `T_OK.mk, nfields := 1, rhs := tOkRecRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let s5NatOfOk := (checkRawDecls 300 (rawNatDecl :: natOfDef :: tOkDecl :: List.nil)).isOk
  -- 3. Rigid axiom `H : Type → Type`: `T | mk : H ((fun _ : Type => Nat) T) → T` REJECTED
  let hAx : Export.Decl :=
    .axiom { name := `H, levelParams := List.nil, type := .forallE eType eType } false
  let tRigidH : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `H List.nil) (.app (.lam eType eNat) eT)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5RigidHRej :=
    failsWith (checkRawDecls 300 (rawNatDecl :: hAx :: tRigidH :: List.nil)) (.reject .positivity)
  -- 4. Projection-headed copied field `R X := (Pack.mk X).carrier` DECLINED as unsupported
  let ePack : Export.Expr := .const `Pack List.nil
  let ePackMk : Export.Expr := .const `Pack.mk List.nil
  let packDecl : Export.Decl :=
    .inductive
      ({ name := `Pack, levelParams := List.nil, type := eType1, numParams := 0, numIndices := 0,
         all := `Pack :: List.nil, ctors := `Pack.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Pack.mk, levelParams := List.nil, type := .forallE eType ePack,
         induct := `Pack, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let rProjDef : Export.Decl :=
    .def { name := `RProj, levelParams := List.nil, type := .forallE eType eType }
      (.lam eType (.proj `Pack 0 (.app ePackMk (.bvar 0)))) .safe (.regular 0)
  let cProjDecl : Export.Decl :=
    .inductive
      ({ name := `CProj, levelParams := List.nil, type := .forallE eType eType, numParams := 1, numIndices := 0,
         all := `CProj :: List.nil, ctors := `CProj.mk :: List.nil, numNested := 0,
         isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `CProj.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.app (.const `RProj List.nil) (.bvar 0)) (.app (.const `CProj List.nil) (.bvar 1))),
         induct := `CProj, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tProjNested : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `CProj List.nil) eT) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5ProjDecline :=
    failsWith (checkRawDecls 300 (packDecl :: rProjDef :: cProjDecl :: tProjNested :: List.nil))
      (.decline .unsupported)
  -- 5. Family-free field mentioning earlier recursive local `x : T`, erased by δβ (`IgnoreVal T x`)
  let ignoreValDef : Export.Decl :=
    .def { name := `IgnoreVal, levelParams := List.nil,
           type := .forallE eType (.forallE (.bvar 0) eType) }
      (.lam eType (.lam (.bvar 0) eNat)) .safe .abbrev
  let tRecLocalErased : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE eT (.forallE (.app (.app (.const `IgnoreVal List.nil) eT) (.bvar 0)) eT),
         induct := `T, cidx := 0, numParams := 0, numFields := 2, isUnsafe := false } :: List.nil)
      List.nil
  let s5RecLocalErasedOk :=
    (checkRawDecls 300 (rawNatDecl :: ignoreValDef :: tRecLocalErased :: List.nil)).isOk
  -- 6. `DTreeMap`-style copied container field needing one head β (`C F | mk : F Nat → C F` at `fun _ => T`)
  let cBetaDecl : Export.Decl :=
    .inductive
      ({ name := `CBeta, levelParams := List.nil, type := .forallE (.forallE eNat eType) eType,
         numParams := 1, numIndices := 0, all := `CBeta :: List.nil, ctors := `CBeta.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `CBeta.mk, levelParams := List.nil,
         type := .forallE (.forallE eNat eType) (.forallE (.app (.bvar 0) eNatZero) (.app (.const `CBeta List.nil) (.bvar 1))),
         induct := `CBeta, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tBetaNested : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 1,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.app (.const `CBeta List.nil) (.lam eNat eT)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let s5DTreeMapBetaOk :=
    (checkRawDecls 300 (rawNatDecl :: cBetaDecl :: tBetaNested :: List.nil)).isOk
  -- 7. §9 `isRec` gating: `T | mk : ((n : Nat) → (let X : Type := T; Nat)) → T`
  -- has `isRec = true`, `isStructure = false`: structure η rejected, primitive `.proj T 0` accepted!
  let tReabsDecl : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `T :: List.nil, ctors := `T.mk :: List.nil, numNested := 0,
         isRec := true, isReflexive := true, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil,
         type := .forallE (.forallE eNat (.letE eType eT eNat)) eT,
         induct := `T, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let tProjDef : Export.Decl :=
    .def { name := `getFn, levelParams := List.nil, type := .forallE eT (.forallE eNat eNat) }
      (.lam eT (.proj `T 0 (.bvar 0))) .safe (.regular 0)
  let tEtaAttempt : Export.Decl :=
    .theorem { name := `tEta, levelParams := List.nil,
               type := .forallE eT (.app (.app (.app eEq eT) (.bvar 0)) (.app eTmk (.proj `T 0 (.bvar 0)))) }
      (.lam eT (.app (.app eEqRefl eT) (.bvar 0)))
  let s9IsRecGateOk :=
    (checkRawDecls 300 (rawNatDecl :: canonEqDecl :: tReabsDecl :: tProjDef :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (rawNatDecl :: canonEqDecl :: tReabsDecl :: tEtaAttempt :: List.nil))
      (.reject .shape)
  s5IgnoreOk && s5NatOfOk && s5RigidHRej && s5ProjDecline &&
  s5RecLocalErasedOk && s5DTreeMapBetaOk && s9IsRecGateOk
#guard testAdmissionStep5ExposeHeadAndStep9IsRec

/-- Exhaustion-flag (`Except Bool`, no rerun), §10d nested recursor package (`Tree.rec` + `Tree.rec_1`),
and §12 quotient admission regression suite:
1. Positive-fuel exhaustion witness: `fuel = 1` on `inductive T (z : D) : Type` with `D` = 300 nested arrows
   declines `.decline .unreducedOccurrence` (NOT `.reject .shape`), and succeeds at `fuel = 400`.
2. §10d nested `Tree` (`List Tree → Tree`) with BOTH `Tree.rec` and `Tree.rec_1` accepted, and
   mutating a `Tree.rec_1` rule RHS rejected (`.reject .shape`).
3. §12 canonical `Eq` + `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` accepted; out-of-order `Quot.lift`
   before `Quot.mk` rejected; non-canonical `Eq` rejected. -/
def testAdmissionExhaustionAndStep10d12 : Bool :=
  -- 1. Positive-fuel exhaustion witness: 300 nested arrows at fuel = 1 must decline `.unreducedOccurrence` (not reject).
  let rec mkDeepArrows : Nat → Export.Expr
    | 0 => eProp
    | n + 1 => .forallE eProp (mkDeepArrows n)
  let dDeep := mkDeepArrows 300
  let tDeepDecl : Export.Decl :=
    .inductive
      ({ name := `TDeep, levelParams := List.nil, type := .forallE dDeep eType,
         numParams := 1, numIndices := 0, all := `TDeep :: List.nil, ctors := List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let s3ExhaustionOk :=
    failsWith (checkRawDecls 1 (tDeepDecl :: List.nil)) (.decline .unreducedOccurrence) &&
    (checkRawDecls 400 (tDeepDecl :: List.nil)).isOk
  -- 2. §10d nested `Tree` with `List` recursors (`Tree.rec` + `Tree.rec_1`)
  let eList : Export.Expr := .const `List List.nil
  let eListNil : Export.Expr := .const `List.nil List.nil
  let eListCons : Export.Expr := .const `List.cons List.nil
  let listDecl : Export.Decl :=
    .inductive
      ({ name := `List, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `List :: List.nil,
         ctors := `List.nil :: `List.cons :: List.nil,
         numNested := 0, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `List.nil, levelParams := List.nil,
         type := .forallE eType (.app eList (.bvar 0)),
         induct := `List, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false } ::
       { name := `List.cons, levelParams := List.nil,
         type := .forallE eType (.forallE (.bvar 0) (.forallE (.app eList (.bvar 1)) (.app eList (.bvar 2)))),
         induct := `List, cidx := 1, numParams := 1, numFields := 2, isUnsafe := false } :: List.nil)
      List.nil
  let eTree : Export.Expr := .const `Tree List.nil
  let eTreeNode : Export.Expr := .const `Tree.node List.nil
  let eListTree : Export.Expr := .app eList eTree
  let eTreeRec : Export.Expr := .const `Tree.rec (.param `u :: List.nil)
  let eTreeRec1 : Export.Expr := .const `Tree.rec_1 (.param `u :: List.nil)
  let su : Export.Expr := .sort (.param `u)
  let m1Ty : Export.Expr := .forallE eTree su
  let m2Ty : Export.Expr := .forallE eListTree su
  -- Under m1, m2:
  let minorNodeTy : Export.Expr :=
    .forallE eListTree (.forallE (.app (.bvar 1) (.bvar 0)) (.app (.bvar 3) (.app eTreeNode (.bvar 1))))
  -- Under m1, m2, minorNode:
  let minorNilTy : Export.Expr :=
    .app (.bvar 1) (.app eListNil eTree)
  -- Under m1, m2, minorNode, minorNil:
  let minorConsTy : Export.Expr :=
    .forallE eTree
      (.forallE eListTree
        (.forallE (.app (.bvar 5) (.bvar 1))
          (.forallE (.app (.bvar 5) (.bvar 1))
            (.app (.bvar 6) (.app (.app (.app eListCons eTree) (.bvar 3)) (.bvar 2))))))
  let wrapPi (body : Export.Expr) : Export.Expr :=
    .forallE m1Ty (.forallE m2Ty (.forallE minorNodeTy (.forallE minorNilTy (.forallE minorConsTy body))))
  let wrapLam (body : Export.Expr) : Export.Expr :=
    .lam m1Ty (.lam m2Ty (.lam minorNodeTy (.lam minorNilTy (.lam minorConsTy body))))
  let treeRecTy : Export.Expr := wrapPi (.forallE eTree (.app (.bvar 5) (.bvar 0)))
  let treeRec1Ty : Export.Expr := wrapPi (.forallE eListTree (.app (.bvar 4) (.bvar 0)))
  let app5 (f : Export.Expr) (k : Nat) : Export.Expr :=
    .app (.app (.app (.app (.app f (.bvar (k + 4))) (.bvar (k + 3))) (.bvar (k + 2))) (.bvar (k + 1))) (.bvar k)
  let rhsNode : Export.Expr :=
    wrapLam (.lam eListTree (.app (.app (.bvar 3) (.bvar 0)) (.app (app5 eTreeRec1 1) (.bvar 0))))
  let rhsNil : Export.Expr := wrapLam (.bvar 1)
  let rhsCons : Export.Expr :=
    wrapLam (.lam eTree (.lam eListTree
      (.app (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (app5 eTreeRec 2) (.bvar 1)))
        (.app (app5 eTreeRec1 2) (.bvar 0)))))
  -- Mutated `rhsCons` with a beta-redex wrapper (convertible, NOT structurally equal)
  let rhsConsBad : Export.Expr :=
    wrapLam (.lam eTree (.lam eListTree
      (.app (.lam eTree
        (.app (.app (.app (.app (.bvar 3) (.bvar 0)) (.bvar 1))
          (.app (app5 eTreeRec 3) (.bvar 0)))
          (.app (app5 eTreeRec1 3) (.bvar 1)))) (.bvar 1))))
  let mkTreeDecl (consRhs : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `Tree, levelParams := List.nil, type := eType,
         numParams := 0, numIndices := 0, all := `Tree :: List.nil, ctors := `Tree.node :: List.nil,
         numNested := 1, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Tree.node, levelParams := List.nil, type := .forallE eListTree eTree,
         induct := `Tree, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `Tree.rec, levelParams := `u :: List.nil, type := treeRecTy,
         all := `Tree :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 3,
         rules := { ctor := `Tree.node, nfields := 1, rhs := rhsNode } :: List.nil,
         k := false, isUnsafe := false } ::
       { name := `Tree.rec_1, levelParams := `u :: List.nil, type := treeRec1Ty,
         all := `Tree :: List.nil, numParams := 0, numIndices := 0, numMotives := 2, numMinors := 3,
         rules := { ctor := `List.nil, nfields := 0, rhs := rhsNil } ::
                  { ctor := `List.cons, nfields := 2, rhs := consRhs } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  let s10dNestedRecsOk :=
    (checkRawDecls 400 (listDecl :: mkTreeDecl rhsCons :: List.nil)).isOk &&
    failsWith (checkRawDecls 400 (listDecl :: mkTreeDecl rhsConsBad :: List.nil)) (.reject .shape)
  -- 3. §12 Quotient declarations: canonical accept, out-of-order reject, non-canonical Eq reject
  let canonEqDecl : Export.Decl :=
    .inductive
      ({ name := `Eq, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)),
         numParams := 2, numIndices := 1, all := `Eq :: List.nil, ctors := `Eq.refl :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Eq.refl, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0)
           (.app (.app (.app (.const `Eq (.param `u :: List.nil)) (.bvar 1)) (.bvar 0)) (.bvar 0))),
         induct := `Eq, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let badEqDecl : Export.Decl :=
    .inductive
      ({ name := `Eq, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)),
         numParams := 2, numIndices := 1, all := `Eq :: List.nil, ctors := `Eq.refl :: `Eq.extra :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `Eq.refl, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0)
           (.app (.app (.app (.const `Eq (.param `u :: List.nil)) (.bvar 1)) (.bvar 0)) (.bvar 0))),
         induct := `Eq, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false } ::
       { name := `Eq.extra, levelParams := `u :: List.nil,
         type := .forallE (.sort (.param `u)) (.forallE (.bvar 0)
           (.app (.app (.app (.const `Eq (.param `u :: List.nil)) (.bvar 1)) (.bvar 0)) (.bvar 0))),
         induct := `Eq, cidx := 1, numParams := 2, numFields := 0, isUnsafe := false } :: List.nil)
      List.nil
  let quotTy : Export.Expr :=
    match expectedQuotType .type (`u :: List.nil) with | .ok e => e | .error _ => eProp
  let quotMkTy : Export.Expr :=
    match expectedQuotType .ctor (`u :: List.nil) with | .ok e => e | .error _ => eProp
  let quotLiftTy : Export.Expr :=
    match expectedQuotType .lift (`u :: `v :: List.nil) with | .ok e => e | .error _ => eProp
  let quotIndTy : Export.Expr :=
    match expectedQuotType .ind (`u :: List.nil) with | .ok e => e | .error _ => eProp
  let dQuot : Export.Decl := .quot { name := `Quot, levelParams := `u :: List.nil, type := quotTy } .type
  let dQuotMk : Export.Decl := .quot { name := `Quot.mk, levelParams := `u :: List.nil, type := quotMkTy } .ctor
  let dQuotLift : Export.Decl := .quot { name := `Quot.lift, levelParams := `u :: `v :: List.nil, type := quotLiftTy } .lift
  let dQuotInd : Export.Decl := .quot { name := `Quot.ind, levelParams := `u :: List.nil, type := quotIndTy } .ind
  let s12QuotOk :=
    (checkRawDecls 300 (canonEqDecl :: dQuot :: dQuotMk :: dQuotLift :: dQuotInd :: List.nil)).isOk &&
    failsWith (checkRawDecls 300 (canonEqDecl :: dQuot :: dQuotLift :: List.nil)) (.reject .shape) &&
    failsWith (checkRawDecls 300 (dQuot :: List.nil)) (.reject .eqShape) &&
    failsWith (checkRawDecls 300 (badEqDecl :: dQuot :: List.nil)) (.reject .shape)
  s3ExhaustionOk && s10dNestedRecsOk && s12QuotOk
#guard testAdmissionExhaustionAndStep10d12

/-- Nested auxiliary whose container parameter telescope mentions a definition whose body
contains a generalized `.proj` (exact `Lean.Json` / `Std.TreeMap.Raw` / `Ord.compare` shape):
`noRecInferWhnf` must keep `.const` rather than returning the `.proj`-containing body and
tripping `guard w.noProj`. -/
def testNestedAuxProjDefParam : Bool :=
  let eType : Export.Expr := .sort (.succ .zero)
  let eNat : Export.Expr := .const `Nat List.nil
  let eOrd : Export.Expr := .const `MyOrd List.nil
  let eCmp : Export.Expr := .const `MyOrd.cmp List.nil
  let eInst : Export.Expr := .const `instMyOrdNat List.nil
  let eMap : Export.Expr := .const `MyMap List.nil
  let eJ : Export.Expr := .const `MyJson List.nil
  let ordDecl : Export.Decl :=
    .inductive
      ({ name := `MyOrd, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, all := `MyOrd :: List.nil, ctors := `MyOrd.mk :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `MyOrd.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eNat))
           (.app eOrd (.bvar 1))),
         induct := `MyOrd, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  let cmpDef : Export.Decl :=
    .def
      { name := `MyOrd.cmp, levelParams := List.nil,
        type := .forallE eType (.forallE (.app eOrd (.bvar 0))
          (.forallE (.bvar 1) (.forallE (.bvar 2) eNat))) }
      (.lam eType (.lam (.app eOrd (.bvar 0)) (.proj `MyOrd 0 (.bvar 0))))
      .safe .abbrev
  let instAx : Export.Decl :=
    .axiom { name := `instMyOrdNat, levelParams := List.nil, type := .app eOrd eNat } false
  let mapDecl : Export.Decl :=
    .inductive
      ({ name := `MyMap, levelParams := List.nil,
         type := .forallE eType (.forallE eType
           (.forallE (.forallE (.bvar 1) (.forallE (.bvar 2) eNat)) eType)),
         numParams := 3, numIndices := 0, all := `MyMap :: List.nil,
         ctors := `MyMap.empty :: `MyMap.entry :: List.nil,
         numNested := 0, isRec := false, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `MyMap.empty, levelParams := List.nil,
         type := .forallE eType (.forallE eType
           (.forallE (.forallE (.bvar 1) (.forallE (.bvar 2) eNat))
             (.app (.app (.app eMap (.bvar 2)) (.bvar 1)) (.bvar 0)))),
         induct := `MyMap, cidx := 0, numParams := 3, numFields := 0, isUnsafe := false } ::
       { name := `MyMap.entry, levelParams := List.nil,
         type := .forallE eType (.forallE eType
           (.forallE (.forallE (.bvar 1) (.forallE (.bvar 2) eNat))
             (.forallE (.bvar 2) (.forallE (.bvar 2)
               (.app (.app (.app eMap (.bvar 4)) (.bvar 3)) (.bvar 2)))))),
         induct := `MyMap, cidx := 1, numParams := 3, numFields := 2, isUnsafe := false } :: List.nil)
      List.nil
  let eMapJson : Export.Expr :=
    .app (.app (.app eMap eNat) eJ) (.app (.app eCmp eNat) eInst)
  let jsonDecl : Export.Decl :=
    .inductive
      ({ name := `MyJson, levelParams := List.nil, type := eType,
         numParams := 0, numIndices := 0, all := `MyJson :: List.nil,
         ctors := `MyJson.null :: `MyJson.obj :: List.nil,
         numNested := 1, isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `MyJson.null, levelParams := List.nil, type := eJ,
         induct := `MyJson, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := `MyJson.obj, levelParams := List.nil, type := .forallE eMapJson eJ,
         induct := `MyJson, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      List.nil
  (checkRawDecls 400 (rawNatDecl :: ordDecl :: cmpDef :: instAx :: mapDecl :: jsonDecl :: List.nil)).isOk
#guard testNestedAuxProjDefParam

/-- Unbound universe check: a supplied recursor rule whose body mentions an unbound universe
parameter (spelling matching the generator's `u`, while the supplied recursor binds `v`)
must be rejected by `levelEqPositional` (`.reject .shape`). -/
def testUnboundLevelInSuppliedRule : Bool :=
  let eType : Export.Expr := .sort (.succ .zero)
  let eN : Export.Expr := .const `UNat List.nil
  let eZ : Export.Expr := .const `UNat.z List.nil
  let eS : Export.Expr := .const `UNat.s List.nil
  let mkRecTy (lv : Lean.Name) : Export.Expr :=
    .forallE (.forallE eN (.sort (.param lv)))
      (.forallE (.app (.bvar 0) eZ)
        (.forallE (.forallE eN (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
          (.forallE eN (.app (.bvar 3) (.bvar 0)))))
  let mkZRhs (lv : Lean.Name) : Export.Expr :=
    .lam (.forallE eN (.sort (.param lv)))
      (.lam (.app (.bvar 0) eZ)
        (.lam (.forallE eN (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
          (.bvar 1)))
  let mkSRhs (binderLv recUseLv : Lean.Name) : Export.Expr :=
    .lam (.forallE eN (.sort (.param binderLv)))
      (.lam (.app (.bvar 0) eZ)
        (.lam (.forallE eN (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
          (.lam eN
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const `UNat.rec (.param recUseLv :: List.nil)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))
  let mkDecl (recUseLv : Lean.Name) : Export.Decl :=
    .inductive
      ({ name := `UNat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         all := `UNat :: List.nil, ctors := `UNat.z :: `UNat.s :: List.nil, numNested := 0,
         isRec := true, isReflexive := false, isUnsafe := false } :: List.nil)
      ({ name := `UNat.z, levelParams := List.nil, type := eN,
         induct := `UNat, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false } ::
       { name := `UNat.s, levelParams := List.nil, type := .forallE eN eN,
         induct := `UNat, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false } :: List.nil)
      ({ name := `UNat.rec, levelParams := `v :: List.nil, type := mkRecTy `v,
         all := `UNat :: List.nil, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2,
         rules :=
           { ctor := `UNat.z, nfields := 0, rhs := mkZRhs `v } ::
           { ctor := `UNat.s, nfields := 1, rhs := mkSRhs `v recUseLv } :: List.nil,
         k := false, isUnsafe := false } :: List.nil)
  (checkRawDecls 200 (mkDecl `v :: List.nil)).isOk &&
  failsWith (checkRawDecls 200 (mkDecl `u :: List.nil)) (.reject .shape)
#guard testUnboundLevelInSuppliedRule

end Metalean.Checker.Value.Test
