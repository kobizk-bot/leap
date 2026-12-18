/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Raw

/-!
# Declarative Specification of Declaration Admission (`lab/ideas/kernel-soundness/inductive-admission.md`)

States the source-level admission specification directly on submitted `Export.Decl` terms,
one clause per step of `lab/ideas/kernel-soundness/inductive-admission.md` §§1–13:

- Step 1 (`AdmitStep1Decl`, `AdmitStep1Ind`): names, safety, `_nested` table invariant,
  generated-rule omission closure, and permanent reservation of omitted recursor names.
- Step 2 (`AdmitStep2Formers`): first former literal shared parameters, raw `E`-scope of
  written parameter domains, predecessor typing and conversion of formers and constructor
  parameters in `E₀`, pinned to the installed `KInductive` components.
- Step 3 (`AdmitStep3Uniformity`): exact syntactic uniformity walk with own-projection and
  `Nat`/`String` literal-dependency checks.
- Step 4 (`AdmitStep4CtorShape`): literal constructor telescopes and written codomains,
  constructor typing in the family-only axiom world `E_F`, and supplied recursor typing
  and comparison against `buildExpectedRecTyInC` in the constructor-only axiom world `E_C`.
- Step 5 (`AdmitStep5Positivity`): per-field classification (raw fast path or certified
  definitional equality in `E_Ftemp`) pinned to the installed `kI.ctors`, `st'.ctorOrders`,
  and `kI.auxSorts`, plus primary and copied target-index recursive-field independence.
- Step 6 (`AdmitStep6NestedDiscovery`): syntactic source nested discovery over retained public
  `indSources`, structural owner-prefix and literal parameter prefix on copied siblings,
  typing of all dropped container arguments `d_j` in `E_F`, and auxiliary view identity.
- Step 7 (`AdmitStep7KeysAndPresentation`): structural raw-level keys (`RawAuxKey`), full
  disjoint contiguous sibling partition of `[0, N)`, 256-view cap, and both conservative
  unsupported-fragment guards (`has_own_prefix` and `group_order` acyclicity).
- Step 8 (`AdmitStep8Universes`): common semantic result level across primary formers and
  all auxiliary views, global field-sort disjunction `L ≡ 0 ∨ b ≤ L` in `E_Ftemp`, and
  supplied-recursor agreement with `kI.largeElim`/`kI.isK`.
- Step 9 (`AdmitStep9Metadata`): `isRec`/`isReflexive` agreement before WHNF and every
  primary family, constructor, and supplied recursor metadata field and rule summary.
- Step 10 (`AdmitStep10RecursorGen`): canonical recursor-package generation and capture-avoiding
  restoration free of `_nested`, checking every restored recursor type in `E_C` and every
  generated rule RHS against its symbolic redex in `E_R0` (opaque recursors, zero new ι rules),
  and exact structural `eqProjExpr` agreement of supplied recursor types and ordered rule RHSs.
- Step 11 (`instExportLevel_eval`): exact structural `Export.Level` tree equality and semantic
  valuation soundness of simultaneous level specialization `instExportLevel`.
- Step 12 (`AdmitStep12Quotient`): sequential quotient-package admission (`Eq` → `Quot` →
  `Quot.mk` → `{Quot.lift, Quot.ind}`), structural `Eq`/`Eq.refl` source verification alongside
  `KEq.isEq`, canonical `eqProjExpr` signatures, and sort/term typing in `E`.
- Step 13 (`AdmitStep13ReservedBuiltins`): unconditional enforcement of the single-source
  23-name `reservedBuiltinManifest` across all declaration kinds.

The staged axiom worlds `E_F`, `E_Ftemp`, and `E_C` express agreement with the source-level
proposing analysis (matching stock Lean and `leap-kernel`). Kernel soundness of the installed
block (`InductiveBlockWF`) is certified independently by `checkDecl_sound` on `kI`.

`RawSound.lean` embeds every clause into `RawDeclCertified` and proves each from the
corresponding executable check in `stepRawDecl`.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Lean (Name)
open Fast (FLevel)

/-! ### Step 1: Names, safety, reservation, and `_nested` invariant (`lab/ideas/kernel-soundness/inductive-admission.md` §1) -/

/-- No `_nested`-rooted name is present anywhere in `table` (`lab/ideas/kernel-soundness/inductive-admission.md` §1). -/
def TableNoNested (table : Std.HashMap Name KBinding) : Prop :=
  ∀ nm b, table.get? nm = some b → hasRootName "_nested" nm = false

/-- Step 1 specification for non-inductive declarations (`.axiom`, `.def`, `.theorem`,
`.opaque`, `.quot`): safety, duplicate-free universe binders, freshness in `table` (including
refusal of `.reserved` omitted recursor names), reserved quotient-name protection, non-`_nested`
declaration name, and `TableNoNested table` (so no submitted term can resolve a `_nested` name). -/
def AdmitStep1Decl (table : Std.HashMap Name KBinding) : Export.Decl → Prop
  | .«axiom» c isUnsafe =>
    TableNoNested table ∧
    isUnsafe = false ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«def» c _ safety _ =>
    TableNoNested table ∧
    safety = .safe ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«theorem» c _ =>
    TableNoNested table ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«opaque» c _ isUnsafe =>
    TableNoNested table ∧
    isUnsafe = false ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .quot c kind =>
    TableNoNested table ∧
    c.name = expectedQuotName kind ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«inductive» _ _ _ => False

/-- Step 1 specification for an inductive block (`lab/ideas/kernel-soundness/inductive-admission.md` §1):
- `TableNoNested table` and `TableNoNested table'`;
- nonempty block, uniformly safe across all families, constructors, and recursors;
- duplicate-free shared universe parameters across all families and constructors, and duplicate-free
  universe parameters on every recursor;
- all family, constructor, and generated recursor names (`T_s.rec`, `T_0.rec_1..N`, including
  omitted recursors) are pairwise distinct, fresh in predecessor `table`, and free of `_nested`
  and reserved quotient names;
- flat constructor records biject with ordered family constructor lists;
- supplied recursors form a duplicate-free subset of generated recursors closed under references
  in both the generated oriented rules (`kI.recDirectDeps`) and the submitted recursor signatures/RHSs;
- every omitted generated recursor name is permanently marked `.reserved` in `table'`. -/
def AdmitStep1Ind (table table' : Std.HashMap Name KBinding) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) (numNested : Nat) : Prop :=
  TableNoNested table ∧
  TableNoNested table' ∧
  ∃ first, types.head? = some first ∧
  let lps := first.levelParams
  let sortNames := types.map (·.name)
  let genRecs := genRecNames types numNested
  let allNames := allIndBlockNames types numNested
  let suppliedRecNames := recs.map (·.name)
  let omittedRecNames := genRecs.filter fun rn => !suppliedRecNames.contains rn
  (∀ ty ∈ types, ty.isUnsafe = false) ∧
  (∀ c ∈ ctors, c.isUnsafe = false) ∧
  (∀ r ∈ recs, r.isUnsafe = false) ∧
  lps.Nodup ∧
  (∀ ty ∈ types,
    ty.levelParams = lps ∧
    ty.numParams = first.numParams ∧
    ty.all = sortNames ∧
    ty.isRec = first.isRec ∧
    ty.isReflexive = first.isReflexive) ∧
  (∀ c ∈ ctors,
    c.levelParams = lps ∧
    c.numParams = first.numParams) ∧
  (∀ r ∈ recs, r.levelParams.Nodup) ∧
  allNames.Nodup ∧
  (∀ nm ∈ allNames,
    table.get? nm = none ∧
    hasRootName "_nested" nm = false ∧
    isReservedQuotName nm = false) ∧
  ctors.length = (types.flatMap (·.ctors)).length ∧
  (∀ ty ∈ types, ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
    ∃ ctor ∈ ctors, ctor.name = cn ∧ ctor.induct = ty.name ∧ ctor.cidx = cIdx) ∧
  suppliedRecNames.Nodup ∧
  (∀ r ∈ recs,
    r.name ∈ genRecs ∧
    mentionsAnyName omittedRecNames r.type = false ∧
    ∀ rule ∈ r.rules, mentionsAnyName omittedRecNames rule.rhs = false) ∧
  (∀ r ∈ recs, ∀ sNat, recTargetName first sortNames sNat = some r.name →
    ∀ dep ∈ kI.recDirectDeps sNat,
      ∃ depName, recTargetName first sortNames dep = some depName ∧ depName ∈ suppliedRecNames) ∧
  (∀ rn ∈ omittedRecNames, table'.get? rn = some .reserved)

/-! ### Step 2: Former telescope and shared parameters (`lab/ideas/kernel-soundness/inductive-admission.md` §2) -/

/-- Step 2 specification for an inductive block in predecessor `E₀` (`st`), pinned to the
installed `kI` components (`kI.nlevels`, `kI.params`, `kI.level`, `kI.indices`):
- first former's `np` shared parameter binders are literal syntactic `Π`s whose written domains
  contain no occurrence of active block families (`hasOcc sortNames = false`, independent of the
  translator), translate in `E₀`, and after stripping verified canonical annotation gadgets
  (`KGadgets.detect st.table st.kE`) equal `kI.params` and form a well-formed telescope in `E₀`;
- every submitted former type `ty.type` at sort `s` translates in `E₀` and is well-formed and
  type-equal in `E₀` to `Π kI.params, Π kI.indices[s], Sort kI.level` with `kI.indices[s].size = ty.numIndices`;
- every original constructor starts with `np` literal syntactic `Π`s whose written parameter
  domains contain no occurrence of active block families (`hasOcc sortNames = false`), resolve in
  predecessor `E₀` (never `F`), and form a parameter telescope type-equal to `kI.params` in `E₀`. -/
def AdmitStep2Formers {ζ₀ : Sigs} (st : RawState) (E₀ : Env ζ₀) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  let sortNames := types.map (·.name)
  let kg := KGadgets.detect st.table st.kE
  kI.nlevels = ℓ ∧
  ∃ (firstParamExprs : Array Export.Expr) (firstRest : Export.Expr)
    (pTele' : Expr ζ₀ ℓ 0) (uP : Level ℓ),
    takeForallsDirect? np first.type = some (firstParamExprs, firstRest) ∧
    (∀ dom ∈ firstParamExprs.toList, hasOcc sortNames dom = false) ∧
    translateParamsInE st lps (some kg) 0 firstParamExprs.toList = .ok kI.params.toList ∧
    KExpr.Denotes E₀ ℓ 0 (kPiTele kI.params (.sort .zero)) pTele' ∧
    E₀[.nil] ⊢ pTele' : .sort uP ∧
    (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      ∃ (kIdxs : Array KExpr) (kty : KExpr) (ty₀ exp₀ : Expr ζ₀ ℓ 0),
        kI.indices[s]? = some kIdxs ∧
        kIdxs.size = ty.numIndices ∧
        translateExportExpr st ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
        KExpr.Denotes E₀ ℓ 0 kty ty₀ ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele kI.params (kPiTele kIdxs (.sort kI.level))) exp₀ ∧
        E₀[.nil] ⊢ ty₀ ≡ exp₀ typ) ∧
    (∀ c ∈ ctors,
      ∃ (cParamExprs : Array Export.Expr) (cRest : Export.Expr)
        (cParams : Array KExpr) (cTele' pTeleC' : Expr ζ₀ ℓ 0),
        takeForallsDirect? np c.type = some (cParamExprs, cRest) ∧
        (∀ dom ∈ cParamExprs.toList, hasOcc sortNames dom = false) ∧
        translateParamsInE st lps none 0 cParamExprs.toList = .ok cParams.toList ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele cParams (.sort .zero)) cTele' ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele kI.params (.sort .zero)) pTeleC' ∧
        E₀[.nil] ⊢ cTele' ≡ pTeleC' typ)

/-! ### Step 3: Uniformity (`lab/ideas/kernel-soundness/inductive-admission.md` §3) -/

/-- Step 3 specification: every original constructor type as written (including parameter domains
and dead `let`s) satisfies the exact syntactic uniformity walk `checkUniform` (including
own-projection and `Nat`/`String` literal dependency exclusions). -/
def AdmitStep3Uniformity (types : List Export.InductiveType) (ctors : List Export.Constructor) :
    Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  ∀ c ∈ ctors, checkUniform sortNames first.levelParams first.numParams 0 c.type = true

/-! ### Step 4: Constructor telescope, result, and staged worlds `F` & `C` (`lab/ideas/kernel-soundness/inductive-admission.md` §4) -/

/-- Step 4 specification:
- every original constructor has declared `induct`/`cidx`/`numParams`, `np + c.numFields` literal
  outer `Π`s matching `kc.ordinary.size + kc.recursive.size`, and written codomain spine
  `owner.{ps} P indices` with `np + ty.numIndices` arguments, literal shared parameter variables
  `P[0..np-1]`, and target indices syntactically free of all primary families;
- **Family-only axiom world `F` (`E_F`):** `stFPrimary` from `buildFTempEnv` extends `E₀` by ONLY
  the `m` primary formers as opaque axioms, yielding a well-formed denoting environment `E_F` in
  which every original constructor `c.type` translates and inhabits a sort (`E_F[.nil] ⊢ ctyF : .sort uF`);
- **Constructor-only axiom world `C` (`E_C`):** `stC` from `pushAllCtorsInC` extends `E_F` by ONLY
  the primary constructors as opaque axioms (zero new recursors, ι, K, projections, structure-η/
  unit-η, or literal privileges), and every supplied recursor `r.type` translates in `stC` and is
  type-equal in `E_C` to `buildExpectedRecTyInC` pinned to the installed `st'.table` / `st'.ctorOrders`. -/
def AdmitStep4CtorShape (st st' : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
    ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
      ∃ ctor ∈ ctors,
        ctor.name = cn ∧
        ctor.induct = ty.name ∧
        ctor.cidx = cIdx ∧
        ctor.numParams = np ∧
        (∃ kc, kI.ctors[s]?.bind (·[cIdx]?) = some kc ∧
          ctor.numFields = kc.ordinary.size + kc.recursive.size) ∧
        ∃ (cParamExprs : Array Export.Expr) (ctorRest : Export.Expr),
          takeForallsDirect? np ctor.type = some (cParamExprs, ctorRest) ∧
          let (cFields, ctorCod) := peelForallsDirect ctorRest
          let (codHd, codArgs) := spineOfExport ctorCod
          cFields.size = ctor.numFields ∧
          codHd = .const ty.name (lps.map Export.Level.param) ∧
          codArgs.length = np + ty.numIndices ∧
          (∀ p < np, codArgs[p]? = some (.bvar (np + cFields.size - 1 - p))) ∧
          (∀ t ∈ codArgs.drop np, hasOcc sortNames t = false)) ∧
  (∃ (disc : DiscoveryResult) (stFPrimary stFtemp : RawState) (auxKSpecs : Array AuxKSpec)
    (ζF : Sigs) (E_F : Env ζF),
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    EnvWF E_F ∧ KEnv.Denotes stFPrimary.kE E_F ∧ st.ka.Valid E_F ∧
    stFPrimary.kE.size = st.kE.size + types.length ∧
    (∀ s (ty : Export.InductiveType), types[s]? = some ty →
      stFPrimary.table.get? ty.name = some (.const (st.kE.size + s) ℓ)) ∧
    (∀ c ∈ ctors,
      ∃ (kctyF : KExpr) (ctyF : Expr ζF ℓ 0) (uF : Level ℓ),
        translateExportExpr stFPrimary c.levelParams List.nil false none 0 c.type = .ok kctyF ∧
        KExpr.Denotes E_F ℓ 0 kctyF ctyF ∧
        E_F[.nil] ⊢ ctyF : .sort uF) ∧
    (∃ (kEC : KEnv) (tabC : Std.HashMap Name KBinding) (ctorFlatPos : Std.HashMap (Nat × Nat) Nat)
      (ζC : Sigs) (E_C : Env ζC),
      let stC : RawState := { stFPrimary with kE := kEC, table := tabC }
      pushAllCtorsInC stFPrimary ctors ℓ 0 types stFPrimary.kE stFPrimary.table ∅ =
        .ok (kEC, tabC, ctorFlatPos) ∧
      EnvWF E_C ∧ KEnv.Denotes stC.kE E_C ∧ st.ka.Valid E_C ∧
      (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
        ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
          ∃ cPos, ctorFlatPos.get? (s, cIdx) = some cPos ∧
            stC.table.get? cn = some (.const cPos ℓ)) ∧
      (∀ r ∈ recs,
        let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
        let (fl, fls) : FLevel × Array FLevel :=
          if kI.largeElim then
            (.param 0, Array.ofFn fun i : Fin kI.nlevels => FLevel.param (i.val + 1))
          else
            (.zero, FLevel.params kI.nlevels)
        ∃ (sNat : Sum Nat Nat) (metaOrders : Array (Array (Array Nat)))
          (krtyC expRecTyC : KExpr) (rtyC expC : Expr ζC expectedNl 0),
          st'.table.get? r.name = some (.recr st.kE.size sNat metaOrders) ∧
          (∀ s < types.length, st'.ctorOrders.get? (st.kE.size, s) = metaOrders[s]?) ∧
          translateExportExpr stC r.levelParams List.nil false none 0 r.type = .ok krtyC ∧
          buildExpectedRecTyInC st'.kE st.ctorOrders st.kE.size types.length ctorFlatPos kI
            expectedNl sNat fls fl metaOrders = .ok expRecTyC ∧
          KExpr.Denotes E_C expectedNl 0 krtyC rtyC ∧
          KExpr.Denotes E_C expectedNl 0 expRecTyC expC ∧
          E_C[.nil] ⊢ rtyC ≡ expC typ)))

/-! ### Step 5: Positivity & field exchange in `F_temp` (`lab/ideas/kernel-soundness/inductive-admission.md` §5) -/

/-- Pure source-level Step 5 positivity trace (`lab/ideas/kernel-soundness/inductive-admission.md` §5):
records every `exposeHead` (β/ζ/δ) contraction, every `clean(dom)` check on exposed `Π` domains
BEFORE annotation stripping, and every `clean(i_j)` check on exposed active-head indices as they
stand, with no evaluation/readback anywhere on the classification path. -/
inductive Step5ClassifyTrace (defBodies : Std.HashMap Name (List Name × Export.Expr))
    (table : Std.HashMap Name KBinding) (kg : KGadgets)
    (lps sortNames : List Name) (nparams leanPos : Nat)
    (primNindices auxNindices : Array Nat) (earlierRec : List Nat) :
    Array Export.Expr → Export.Expr → SourceFieldClass → Prop where
  /-- Rule 1: clean residual `e` → ordinary with domain `Π Δ, e`. -/
  | clean {Δ : Array Export.Expr} {e : Export.Expr} :
      hasOccActive sortNames e = false →
      independentRec leanPos earlierRec Δ.size e = true →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos primNindices auxNindices earlierRec
        Δ e (.ordinary (Δ.foldr .forallE e))
  /-- Rule 2: unclean `e` contracts via source `exposeHead` (β, ζ, or δ) to `e'`. -/
  | expose {Δ : Array Export.Expr} {e e' : Export.Expr} {res : SourceFieldClass} :
      (hasOccActive sortNames e = true ∨ independentRec leanPos earlierRec Δ.size e = false) →
      exposeHead defBodies lps e = some e' →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos primNindices auxNindices earlierRec
        Δ e' res →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos primNindices auxNindices earlierRec
        Δ e res
  /-- Rule 3: unclean `e = Π x : dom, body` with `exposeHead = none` and `clean(dom)` BEFORE
  annotation stripping; push `unannotated(dom)` to `Δ` and continue on `body`. -/
  | pi {Δ : Array Export.Expr} {dom body : Export.Expr} {res : SourceFieldClass} :
      (hasOccActive sortNames (.forallE dom body) = true ∨
        independentRec leanPos earlierRec Δ.size (.forallE dom body) = false) →
      exposeHead defBodies lps (.forallE dom body) = none →
      hasOccActive sortNames dom = false →
      independentRec leanPos earlierRec Δ.size dom = true →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos primNindices auxNindices earlierRec
        (Δ.push (unannotatedExport { RawState.initial 0 with table } kg dom)) body res →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos primNindices auxNindices earlierRec
        Δ (.forallE dom body) res
  /-- Rule 4: unclean saturated active head `H.{ps} P_0..P_{np-1} i_1..i_r` with `exposeHead = none`,
  positional block levels, literal shared locals in order, and `clean(i_j)` on each index as it stands. -/
  | recHead {Δ : Array Export.Expr} {e : Export.Expr} {hd : Export.Expr} {args : List Export.Expr}
      {nm : Name} {target : Sum Nat Nat} {expectedNi : Nat} :
      (hasOccActive sortNames e = true ∨ independentRec leanPos earlierRec Δ.size e = false) →
      exposeHead defBodies lps e = none →
      spineOfExport e = (hd, args) →
      hd = .const nm (lps.map Export.Level.param) →
      (match target with
       | .inl rel => sortNames.idxOf? nm = some rel ∧ primNindices[rel]? = some expectedNi
       | .inr a => parseAuxPlaceholder? nm = some a ∧ auxNindices[a]? = some expectedNi) →
      args.length = nparams + expectedNi →
      paramArgsMatch nparams (leanPos + Δ.size) args = true →
      (∀ ix ∈ args.drop nparams,
        hasOccActive sortNames ix = false ∧ independentRec leanPos earlierRec Δ.size ix = true) →
      Step5ClassifyTrace defBodies table kg lps sortNames nparams leanPos primNindices auxNindices earlierRec
        Δ e (.recursive Δ target (args.drop nparams).toArray)

/-- Per-field classification witness in the family-only axiom world `E_Ftemp` (`§5`):
- `.ordinaryFast`: syntactically active-free and independent of earlier recursive fields before head exposure;
- `.ordinaryWhnf kClean`: witnessed by a source `Step5ClassifyTrace` (β/ζ/δ only, no readback) to an
  ordinary presentation `eClean`, whose translation `kClean` is active-free, rec-independent, and
  certified type-equal to the written field domain in `E_Ftemp[Γ]`;
- `.recursive xs target qIdxs`: witnessed by a source `Step5ClassifyTrace` (β/ζ/δ only, no readback)
  to `Π xsExp, target.{ps} P idxsExp`, whose translations `(xs, qIdxs)` are active-free, rec-independent,
  and certified type-equal to the written field domain in `E_Ftemp[Γ]`. -/
def FieldClassifiedInFTemp {ζFt : Sigs} (stFtemp : RawState) (E_Ftemp : Env ζFt)
    (lps sortNames : List Name) (p0 numPrim nparams leanPos : Nat)
    (primNindices auxNindices : Array Nat) (earlierRec : List Nat)
    (Γ : Ctx ζFt lps.length 0 (nparams + leanPos))
    (fExprRepl : Export.Expr) : FieldClass → Prop
  | .ordinaryFast =>
    hasOccActive sortNames fExprRepl = false ∧
    independentRec leanPos earlierRec 0 fExprRepl = true
  | .ordinaryWhnf kClean =>
    (∃ (kg : KGadgets) (eClean : Export.Expr),
      Step5ClassifyTrace stFtemp.defBodies stFtemp.table kg lps sortNames nparams leanPos
        primNindices auxNindices earlierRec #[] fExprRepl (.ordinary eClean) ∧
      translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) eClean = .ok kClean) ∧
    kExprHasActiveFrom p0 kClean = false ∧
    kExprIndepOfRec leanPos earlierRec 0 kClean = true ∧
    ∃ (kFieldFtemp : KExpr) (orig' clean' : Expr ζFt lps.length (nparams + leanPos)),
      translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) fExprRepl = .ok kFieldFtemp ∧
      KExpr.Denotes E_Ftemp lps.length (nparams + leanPos) kFieldFtemp orig' ∧
      KExpr.Denotes E_Ftemp lps.length (nparams + leanPos) kClean clean' ∧
      E_Ftemp[Γ] ⊢ orig' ≡ clean' typ
  | .recursive xs target qIdxs =>
    (∃ (kg : KGadgets) (xsExp idxsExp : Array Export.Expr),
      Step5ClassifyTrace stFtemp.defBodies stFtemp.table kg lps sortNames nparams leanPos
        primNindices auxNindices earlierRec #[] fExprRepl (.recursive xsExp target idxsExp) ∧
      translateRecTeleInFTemp stFtemp lps (nparams + leanPos) 0 xsExp.toList #[] = .ok xs ∧
      translateRecIdxsInFTemp stFtemp lps (nparams + leanPos + xsExp.size) idxsExp.toList #[] = .ok qIdxs) ∧
    (∀ j (hj : j < xs.size),
      kExprHasActiveFrom p0 xs[j] = false ∧
      kExprIndepOfRec leanPos earlierRec j xs[j] = true) ∧
    (∀ ix ∈ qIdxs.toList,
      kExprHasActiveFrom p0 ix = false ∧
      kExprIndepOfRec leanPos earlierRec xs.size ix = true) ∧
    ∃ (targetPos expectedNi : Nat),
      (match target with
       | .inl rel => rel < numPrim ∧ targetPos = p0 + rel ∧ primNindices[rel]? = some expectedNi
       | .inr a => targetPos = p0 + numPrim + a ∧ auxNindices[a]? = some expectedNi) ∧
      qIdxs.size = expectedNi ∧
      let depth := nparams + leanPos + xs.size
      let pVars : Array KExpr := Array.ofFn fun i : Fin nparams => .bvar (depth - 1 - i.val)
      let kRec := kPiTele xs (kApps (.const targetPos (FLevel.params lps.length)) (pVars ++ qIdxs))
      ∃ (kFieldFtemp : KExpr) (orig' rec' : Expr ζFt lps.length (nparams + leanPos)),
        translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) fExprRepl = .ok kFieldFtemp ∧
        KExpr.Denotes E_Ftemp lps.length (nparams + leanPos) kFieldFtemp orig' ∧
        KExpr.Denotes E_Ftemp lps.length (nparams + leanPos) kRec rec' ∧
        E_Ftemp[Γ] ⊢ orig' ≡ rec' typ

/-- Per-field primary constructor classification linking every written field pair
`(fExprOrig, fExprRepl)` to its `FieldClassifiedInFTemp` witness, its ordinary/recursive slot
in the installed `kI.ctors[s][c]`, and the installed permutation `ordLeanPos ++ recLeanPos`. -/
def PrimCtorFieldsClassified {ζFt : Sigs} (st stFtemp : RawState) (E_Ftemp : Env ζFt)
    (lps sortNames : List Name) (p0 numPrim nparams : Nat)
    (primNindices auxNindices : Array Nat) :
    (leanPos : Nat) → Ctx ζFt lps.length 0 (nparams + leanPos) →
    List Nat → Array Nat → Array KField →
    Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr) →
    List (Export.Expr × Export.Expr) →
    Array Nat → Array KField →
    Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr) → List Nat → Prop
  | _, _, earlierRec, ordLeanPos, ordFields, rawRecs, List.nil,
      outOrdPos, outOrdFields, outRawRecs, outEarlierRec =>
    ordLeanPos = outOrdPos ∧ ordFields = outOrdFields ∧
    rawRecs = outRawRecs ∧ earlierRec = outEarlierRec
  | leanPos, Γ, earlierRec, ordLeanPos, ordFields, rawRecs, (fExprOrig, fExprRepl) :: rest,
      outOrdPos, outOrdFields, outRawRecs, outEarlierRec =>
    ∃ (fClass : FieldClass) (kFieldFtemp : KExpr) (fieldTy' : Expr ζFt lps.length (nparams + leanPos)),
      translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) fExprRepl = .ok kFieldFtemp ∧
      KExpr.Denotes E_Ftemp lps.length (nparams + leanPos) kFieldFtemp fieldTy' ∧
      FieldClassifiedInFTemp stFtemp E_Ftemp lps sortNames p0 numPrim nparams leanPos
        primNindices auxNindices earlierRec Γ fExprRepl fClass ∧
      match fClass with
      | .ordinaryFast =>
        ∃ kOrdTy u,
          translateExportExpr st lps List.nil true
            (some (mkOrdPosBVarMap ordLeanPos nparams leanPos ordFields.size)) 0 fExprOrig = .ok kOrdTy ∧
          PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams
            primNindices auxNindices (leanPos + 1) (Γ.snoc fieldTy') earlierRec
            (ordLeanPos.push leanPos) (ordFields.push { type := kOrdTy, level := u }) rawRecs rest
            outOrdPos outOrdFields outRawRecs outEarlierRec
      | .ordinaryWhnf kClean =>
        ∃ kOrdRaw kOrdTy u,
          kExprRemapBVars (mkOrdPosBVarMap ordLeanPos nparams leanPos ordFields.size) 0 kClean = some kOrdRaw ∧
          saturateAllInds st.kE p0 nparams primNindices kOrdRaw = .ok kOrdTy ∧
          PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams
            primNindices auxNindices (leanPos + 1) (Γ.snoc fieldTy') earlierRec
            (ordLeanPos.push leanPos) (ordFields.push { type := kOrdTy, level := u }) rawRecs rest
            outOrdPos outOrdFields outRawRecs outEarlierRec
      | .recursive xs target qIdxs =>
        PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams
          primNindices auxNindices (leanPos + 1) (Γ.snoc fieldTy') (leanPos :: earlierRec)
          ordLeanPos ordFields (rawRecs.push (leanPos, xs, target, qIdxs)) rest
          outOrdPos outOrdFields outRawRecs outEarlierRec

/-- Per-field copied auxiliary constructor classification linking every written field domain
`fExprRepl` to its `FieldClassifiedInFTemp` witness and to the installed `KAuxCtor` recursive-IH
arrays (`ihFieldPos`, `ihTele`, `ihTarget`, `ihIndices`). -/
def AuxCtorFieldsClassified {ζFt : Sigs} (st stFtemp : RawState) (E_Ftemp : Env ζFt)
    (lps sortNames : List Name) (p0 numPrim nparams nTot : Nat)
    (primNindices auxNindices toMetaA : Array Nat) :
    (o : Nat) → Ctx ζFt lps.length 0 (nparams + o) →
    List Nat → Array Nat → Array (Array KExpr) → Array (Sum Nat Nat) → Array (Array KExpr) →
    List Export.Expr →
    Array Nat → Array (Array KExpr) → Array (Sum Nat Nat) → Array (Array KExpr) → List Nat → Prop
  | _, _, earlierRec, ihFieldPos, ihTele, ihTarget, ihIndices, List.nil,
      outPos, outTele, outTarget, outIndices, outEarlierRec =>
    ihFieldPos = outPos ∧ ihTele = outTele ∧ ihTarget = outTarget ∧
    ihIndices = outIndices ∧ earlierRec = outEarlierRec
  | o, Γ, earlierRec, ihFieldPos, ihTele, ihTarget, ihIndices, fExprRepl :: rest,
      outPos, outTele, outTarget, outIndices, outEarlierRec =>
    ∃ (fClass : FieldClass) (kFieldFtemp : KExpr) (fieldTy' : Expr ζFt lps.length (nparams + o)),
      translateExportExpr stFtemp lps List.nil false none (nparams + o) fExprRepl = .ok kFieldFtemp ∧
      KExpr.Denotes E_Ftemp lps.length (nparams + o) kFieldFtemp fieldTy' ∧
      FieldClassifiedInFTemp stFtemp E_Ftemp lps sortNames p0 numPrim nparams o
        primNindices auxNindices earlierRec Γ fExprRepl fClass ∧
      match fClass with
      | .ordinaryFast | .ordinaryWhnf _ =>
        AuxCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams nTot
          primNindices auxNindices toMetaA (o + 1) (Γ.snoc fieldTy') earlierRec
          ihFieldPos ihTele ihTarget ihIndices rest
          outPos outTele outTarget outIndices outEarlierRec
      | .recursive xs target qIdxs =>
        ∃ m xsMapped idxsMapped,
          toMetaA[o]? = some m ∧
          remapSaturateTele st.kE p0 nparams primNindices (mkAuxFieldBVarMap toMetaA nparams o nTot)
            0 xs.toList #[] = .ok xsMapped ∧
          remapSaturateAt st.kE p0 nparams primNindices (mkAuxFieldBVarMap toMetaA nparams o nTot)
            xs.size qIdxs.toList #[] = .ok idxsMapped ∧
          AuxCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 numPrim nparams nTot
            primNindices auxNindices toMetaA (o + 1) (Γ.snoc fieldTy') (o :: earlierRec)
            (ihFieldPos.push m) (ihTele.push xsMapped) (ihTarget.push target) (ihIndices.push idxsMapped) rest
            outPos outTele outTarget outIndices outEarlierRec

/-- Step 5 specification:
- There exists a well-formed family-only axiom extension `E_Ftemp` (`stFtemp`) from `buildFTempEnv`
  adding the `m` primary formers and `N = kI.auxSorts.size` specialized auxiliary formers as opaque
  axioms extending `E₀`, with well-formed parameter context `ΔP` denoting `kI.params`;
- For every primary sort `s` and constructor `c`, every written field is classified by
  `PrimCtorFieldsClassified` in `E_Ftemp`, ordinary/recursive fields land at their exact positions
  in the installed `kI.ctors[s][c]` and `st'.ctorOrders[(p0, s)][c]`, and every primary target index
  is active-free, independent of earlier recursive fields, and translates to `kc.targetIndices`;
- For every copied auxiliary view `a < kI.auxSorts.size`, `kI.auxSorts[a]` matches `disc.auxQueue[a]`
  and `auxKSpecs[a]` on `containerPos`, `sort`, `nindices`, `levels`, and `params`, every written
  field of every copied constructor `cA` is classified by `AuxCtorFieldsClassified` in `E_Ftemp` into
  the installed `kaux.ctors[cA]`, and every copied target index is active-free and independent of
  earlier recursive fields. -/
def AdmitStep5Positivity (st st' : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  let p0 := st.kE.size
  ∃ (disc : DiscoveryResult) (stFPrimary stFtemp : RawState) (auxKSpecs : Array AuxKSpec)
    (ζFt : Sigs) (E_Ftemp : Env ζFt) (ΔP : Ctx ζFt ℓ 0 np),
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    EnvWF E_Ftemp ∧ KEnv.Denotes stFtemp.kE E_Ftemp ∧ st.ka.Valid E_Ftemp ∧
    stFtemp.kE.size = p0 + types.length + disc.auxQueue.size ∧
    disc.auxQueue.size = kI.auxSorts.size ∧
    auxKSpecs.size = kI.auxSorts.size ∧
    KTele.Denotes E_Ftemp ℓ 0 np kI.params ΔP ∧
    E_Ftemp[ΔP] ⊢ ok ∧
    let primNindices := kI.indices.map Array.size
    let auxNindices := auxKSpecs.map (·.nindices)
    (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      ∀ (c : Nat) (cn : Name), ty.ctors[c]? = some cn →
        ∃ (ctor : Export.Constructor) (kc : KCtor) (restRepl ctorRestOrig : Export.Expr)
          (ordLeanPos : Array Nat) (rawRecs : Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr))
          (earlierRec : List Nat),
          ctor ∈ ctors ∧ ctor.name = cn ∧
          kI.ctors[s]?.bind (·[c]?) = some kc ∧
          disc.primReplaced[s]?.bind (·[c]?) = some restRepl ∧
          (takeForallsDirect? np ctor.type).map Prod.snd = some ctorRestOrig ∧
          let (fieldExprsOrig, _) := peelForallsDirect ctorRestOrig
          let (fieldExprsRepl, ctorCodRepl) := peelForallsDirect restRepl
          fieldExprsOrig.size = ctor.numFields ∧
          fieldExprsRepl.size = ctor.numFields ∧
          PrimCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 types.length np
            primNindices auxNindices 0 ΔP List.nil #[] #[] #[]
            (fieldExprsOrig.toList.zip fieldExprsRepl.toList)
            ordLeanPos kc.ordinary rawRecs earlierRec ∧
          thinPrimRecFields st.kE p0 np kc.ordinary.size primNindices ordLeanPos rawRecs.toList #[] =
            .ok kc.recursive ∧
          (st'.ctorOrders.get? (p0, s)).bind (·[c]?) = some (ordLeanPos ++ rawRecs.map (·.1)) ∧
          let (codHd, codArgs) := spineOfExport ctorCodRepl
          codHd = .const ty.name (lps.map Export.Level.param) ∧
          codArgs.length = np + ty.numIndices ∧
          paramArgsMatch np fieldExprsRepl.size codArgs = true ∧
          (∀ ix ∈ codArgs.drop np,
            hasOccActive sortNames ix = false ∧
            independentRec fieldExprsRepl.size earlierRec 0 ix = true) ∧
          translateResIdxs st lps (mkOrdPosBVarMap ordLeanPos np fieldExprsRepl.size kc.ordinary.size)
            (codArgs.drop np) #[] = .ok kc.targetIndices) ∧
    (∀ (a : Nat) (ha : a < kI.auxSorts.size),
      let kaux := kI.auxSorts[a]
      ∃ (key : RawAuxKey) (spec : AuxKSpec) (kIa : KInductive) (ctorsA : Array KCtor)
        (sOrdersA : Array (Array Nat)) (aRepl : Array Export.Expr),
        disc.auxQueue[a]? = some key ∧
        auxKSpecs[a]? = some spec ∧
        kaux.containerPos = spec.containerPos ∧
        kaux.sort = spec.sort ∧
        kaux.nindices = spec.nindices ∧
        kaux.levels = spec.levels ∧
        kaux.params = spec.paramsForKI ∧
        spec.containerPos = key.containerPos ∧
        spec.sort = key.sort ∧
        st.kE[spec.containerPos]? = some (.inductive kIa) ∧
        kIa.ctors[spec.sort]? = some ctorsA ∧
        st.ctorOrders.get? (spec.containerPos, spec.sort) = some sOrdersA ∧
        disc.auxReplaced[a]? = some aRepl ∧
        aRepl.size = ctorsA.size ∧
        kaux.ctors.size = ctorsA.size ∧
        ∀ (cA : Nat) (kcA : KCtor), ctorsA[cA]? = some kcA →
          ∃ (kac : KAuxCtor) (moA toMetaA toLeanA : Array Nat) (bodyRepl auxCod : Export.Expr)
            (auxFieldExprs : Array Export.Expr) (earlierRec : List Nat),
            let nTot := kcA.ordinary.size + kcA.recursive.size
            kaux.ctors[cA]? = some kac ∧
            sOrdersA[cA]? = some moA ∧
            orderMapsArr? moA nTot = some (toMetaA, toLeanA) ∧
            aRepl[cA]? = some bodyRepl ∧
            takeForallsDirect? nTot bodyRepl = some (auxFieldExprs, auxCod) ∧
            kac.ctorNfields = kcA.ordinary.size ∧
            kac.ctorNrecFields = kcA.recursive.size ∧
            AuxCtorFieldsClassified st stFtemp E_Ftemp lps sortNames p0 types.length np nTot
              primNindices auxNindices toMetaA 0 ΔP List.nil #[] #[] #[] #[] auxFieldExprs.toList
              kac.ihFieldPos kac.ihTele kac.ihTarget kac.ihIndices earlierRec ∧
            let (codHd, codArgs) := spineOfExport auxCod
            codHd = .const (auxPlaceholderName a) (lps.map Export.Level.param) ∧
            codArgs.length = np + kaux.nindices ∧
            paramArgsMatch np nTot codArgs = true ∧
            ∀ ix ∈ codArgs.drop np,
              hasOccActive sortNames ix = false ∧
              independentRec nTot earlierRec 0 ix = true)

/-! ### Step 6: Nested-occurrence discovery & specialization (`lab/ideas/kernel-soundness/inductive-admission.md` §6) -/

/-- Recursive semantic witness for §6 typing of dropped container arguments `d_j` against the
earlier container's instantiated parameter telescope `A_j{auxLs}[d_{<j}]` in `E_F[ΔP]`. -/
def DroppedArgsTypedInF {ζF : Sigs} (E_F : Env ζF) {ℓ np ℓC : Nat}
    (ΔP : Ctx ζF ℓ 0 np) (auxLs : Fin ℓC → Level ℓ) :
    ∀ {k : Nat}, (Fin k → Expr ζF ℓ np) → List (KExpr × KExpr) → Prop
  | _, _, List.nil => True
  | k, σ, (kExpParamTy, kArg) :: rest =>
    ∃ (expParamTy' : Expr ζF ℓC k) (arg' : Expr ζF ℓ np),
      KExpr.Denotes E_F ℓC k kExpParamTy expParamTy' ∧
      KExpr.Denotes E_F ℓ np kArg arg' ∧
      E_F[ΔP] ⊢ arg' : (expParamTy'{auxLs}).subst σ ∧
      DroppedArgsTypedInF E_F ΔP auxLs (Fin.snoc σ arg') rest

/-- Step 6 specification on the submitted block and retained public `st.indSources`:
- FIFO syntactic source discovery terminates within `maxNestedViews` (`256`) with `N = kI.auxSorts.size`
  ordered auxiliary views;
- Every auxiliary view `key = (cPos, cSort, ls, ds)` references an earlier admitted inductive
  `src` in `st.indSources` with matching level and parameter arities, where EVERY copied sibling
  `J ∈ src.all` has a literal `src.numParams` parameter prefix on `src.formerTypes[s']` and
  satisfies structural owner-prefix `nameHasPrefix J cn = true` on every installed public constructor;
- In the family-only axiom world `E_F` (`stFPrimary`) under parameter context `ΔP`, every dropped
  container parameter `d_j ∈ ds` translates and denotes a well-typed inhabitant of the container's
  `j`-th instantiated parameter type (`DroppedArgsTypedInF`, including phantom arguments);
- Every installed auxiliary view `kI.auxSorts[a]` matches `disc.auxQueue[a]` and `auxKSpecs[a]` on
  `containerPos`, `sort`, `levels`, `params`, and `nindices`. -/
def AdmitStep6NestedDiscovery (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  ∃ (disc : DiscoveryResult) (stFPrimary stFtemp : RawState) (auxKSpecs : Array AuxKSpec)
    (ζF : Sigs) (E_F : Env ζF) (ΔP : Ctx ζF ℓ 0 np),
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    disc.auxQueue.size = kI.auxSorts.size ∧
    disc.auxQueue.size ≤ maxNestedViews ∧
    disc.auxQueue.toList.Nodup ∧
    (∀ key ∈ disc.auxQueue.toList,
      ∃ src, st.indSources.get? key.containerPos = some src ∧
        key.sort < src.all.length ∧
        src.ctors.size = src.all.length ∧
        src.formerTypes.size = src.all.length ∧
        key.levels.length = src.levelParams.length ∧
        key.params.length = src.numParams ∧
        (∀ (s' : Nat) (fTy : Export.Expr), src.formerTypes[s']? = some fTy →
          (takeForallsDirect? src.numParams fTy).isSome = true) ∧
        (∀ (s' : Nat) (jName : Name) (sCtors : Array (Name × Export.Expr)),
          src.all[s']? = some jName → src.ctors[s']? = some sCtors →
          ∀ p ∈ sCtors.toList, nameHasPrefix jName p.1 = true)) ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    EnvWF E_F ∧ KEnv.Denotes stFPrimary.kE E_F ∧ st.ka.Valid E_F ∧
    KTele.Denotes E_F ℓ 0 np kI.params ΔP ∧
    E_F[ΔP] ⊢ ok ∧
    (∀ a (ha : a < disc.auxQueue.size),
      let key := disc.auxQueue[a]
      ∃ (kIa : KInductive) (spec : AuxKSpec) (kaux : KAuxSort)
        (rlsAux : Fin kIa.nlevels → RawLevel ℓ) (hlsSz : spec.levels.size = kIa.nlevels),
        st.kE[key.containerPos]? = some (.inductive kIa) ∧
        auxKSpecs[a]? = some spec ∧
        kI.auxSorts[a]? = some kaux ∧
        kaux.containerPos = key.containerPos ∧
        kaux.sort = key.sort ∧
        kaux.levels = spec.levels ∧
        kaux.params = spec.paramsForKI ∧
        kaux.nindices = spec.nindices ∧
        (∀ j : Fin kIa.nlevels, FLevel.Denotes (spec.levels[j.val]'(hlsSz.symm ▸ j.isLt)) (rlsAux j)) ∧
        spec.paramsInF.size = kIa.params.size ∧
        (∀ j (hj : j < key.params.length),
          ∃ kdF, spec.paramsInF[j]? = some kdF ∧
            translateExportExpr stFPrimary lps List.nil false none np (key.params[j]) = .ok kdF) ∧
        DroppedArgsTypedInF E_F ΔP (fun j => ⟦rlsAux j⟧) Fin.elim0
          (kIa.params.toList.zip spec.paramsInF.toList))

/-! ### Step 7: Auxiliary keys, contiguous siblings & conservative guards (`lab/ideas/kernel-soundness/inductive-admission.md` §7) -/

/-- Step 7 specification:
- Discovered auxiliary keys are pairwise distinct under exact structural `RawAuxKey` equality
  (never semantic level equivalence or defeq) and bounded by `maxNestedViews` (`256`);
- Allocated sibling groups `g ∈ disc.groups` form a full disjoint contiguous partition of `[0, N)`
  in `src.all` order with `g.size = g.members.length > 0` and matching `containerPos`, `levels`,
  and `params` on every member;
- Both conservative unsupported-fragment guards hold (no ordinary group satisfies `has_own_prefix`,
  and the directed dependency graph between distinct ordinary groups is acyclic). -/
def AdmitStep7KeysAndPresentation (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  ∃ disc : DiscoveryResult,
    runNestedDiscovery st first.levelParams sortNames first.numParams types ctors = .ok disc ∧
    disc.auxQueue.size = kI.auxSorts.size ∧
    disc.auxQueue.size ≤ maxNestedViews ∧
    disc.auxQueue.toList.Nodup ∧
    (∀ g ∈ disc.groups.toList,
      g.size > 0 ∧
      g.size = g.members.length ∧
      g.base + g.size ≤ disc.auxQueue.size ∧
      ∀ off < g.size,
        ∃ key, disc.auxQueue[g.base + off]? = some key ∧
          key.containerPos = g.containerPos ∧
          key.sort = off ∧
          key.levels = g.levels ∧
          key.params = g.params) ∧
    (∀ i < disc.auxQueue.size,
      ∃ g ∈ disc.groups.toList, g.base ≤ i ∧ i < g.base + g.size) ∧
    (∀ (i j : Nat) (gi gj : AuxGroup), i < j →
      disc.groups[i]? = some gi → disc.groups[j]? = some gj →
      gi.base + gi.size ≤ gj.base) ∧
    (∀ g ∈ disc.groups.toList, groupHasOwnPrefix g = false) ∧
    ordinaryGroupsAcyclic disc.groups disc.auxReplaced = true

/-! ### Step 8: Universes, stored bodies & elimination (`lab/ideas/kernel-soundness/inductive-admission.md` §8) -/

/-- Recursive semantic witness for §8.2 global field-sort disjunction (`L ≡ 0 ∨ b ≤ L`, NOT the
weaker pointwise `imax b L ≤ L`) on every field domain in a constructor telescope `fields`
evaluated in genuine family-only world `E_Ftemp`. -/
def FieldSortsBoundedInFTemp {ζFt : Sigs} (stFtemp : RawState) (E_Ftemp : Env ζFt)
    (lps : List Name) (rL : RawLevel lps.length) :
    ∀ {n : Nat}, Ctx ζFt lps.length 0 n → List Export.Expr → Prop
  | _, _, List.nil => True
  | n, Γ, fExpr :: rest =>
    ∃ (kField : KExpr) (A : Expr ζFt lps.length n) (u : Level lps.length),
      translateExportExpr stFtemp lps List.nil false none n fExpr = .ok kField ∧
      KExpr.Denotes E_Ftemp lps.length n kField A ∧
      E_Ftemp[Γ] ⊢ A : .sort u ∧
      ((⟦rL⟧ : Level lps.length) = Level.zero ∨ u ≤ ⟦rL⟧) ∧
      FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL (Γ.snoc A) rest

/-- Step 8 specification (`lab/ideas/kernel-soundness/inductive-admission.md` §8):
1. Common semantic result level `L = kI.level` (with `FLevel.Denotes kI.level rL`):
   - Primary formers already denote `Π P I_s, Sort kI.level` in `E₀` (`AdmitStep2Formers`);
   - Every auxiliary view `kaux ∈ kI.auxSorts` (including 0-constructor views) references an
     earlier inductive `kIa` with instantiated container sort `C.level{ls}` semantically equal to `L`
     (`(⟦rAux⟧ : Level ℓ) = ⟦rL⟧`).
2. Global field-sort disjunction (`L ≡ 0 ∨ b ≤ L`) in genuine family-only world `E_Ftemp`:
   for every primary constructor body in `disc.primReplaced` and every copied auxiliary constructor
   body in `disc.auxReplaced`, every field domain translates, inhabits `Sort u` in `E_Ftemp`, and
   satisfies `(⟦rL⟧ : Level ℓ) = .zero ∨ u ≤ ⟦rL⟧`.
3. Supplied-recursor agreement with `kI.largeElim` (`only_prop = !kI.largeElim`) and `kI.isK`:
   every supplied recursor agrees on `levelParams.length` and `k`. Note: this conjunct is relative
   to the positional `kI.largeElim`/`kI.isK` decision and is vacuous when `recs = []`; independent
   source-level correspondence on written fields remains open in `lab/ideas/kernel-soundness/inductive-admission.md`. -/
def AdmitStep8Universes (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  ∃ (rL : RawLevel ℓ) (disc : DiscoveryResult) (stFPrimary stFtemp : RawState)
    (auxKSpecs : Array AuxKSpec) (ζFt : Sigs) (E_Ftemp : Env ζFt),
    FLevel.Denotes kI.level rL ∧
    (∀ kaux ∈ kI.auxSorts.toList,
      ∃ (kIa : KInductive) (rAux : RawLevel ℓ),
        st.kE[kaux.containerPos]? = some (.inductive kIa) ∧
        FLevel.Denotes (kIa.level.inst kaux.levels) rAux ∧
        (⟦rAux⟧ : Level ℓ) = ⟦rL⟧) ∧
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    EnvWF E_Ftemp ∧ KEnv.Denotes stFtemp.kE E_Ftemp ∧ st.ka.Valid E_Ftemp ∧
    (∃ (ΔP : Ctx ζFt ℓ 0 kI.params.size),
      KTele.Denotes E_Ftemp ℓ 0 kI.params.size kI.params ΔP ∧
      E_Ftemp[ΔP] ⊢ ok ∧
      (∀ sBodies ∈ disc.primReplaced.toList, ∀ bodyRepl ∈ sBodies.toList,
        FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP
          (peelForallsDirect bodyRepl).1.toList) ∧
      (∀ aBodies ∈ disc.auxReplaced.toList, ∀ bodyRepl ∈ aBodies.toList,
        FieldSortsBoundedInFTemp stFtemp E_Ftemp lps rL ΔP
          (peelForallsDirect bodyRepl).1.toList)) ∧
    (∀ r ∈ recs,
      r.levelParams.length = (if kI.largeElim then ℓ + 1 else ℓ) ∧
      r.k = kI.isK)

/-! ### Step 9: Metadata and record identity (`lab/ideas/kernel-soundness/inductive-admission.md` §9) -/

/-- Step 9 specification (`lab/ideas/kernel-soundness/inductive-admission.md` §9):
- `isRec` and `isReflexive` equal `computeIndFlags` over all expanded primary and copied auxiliary
  constructors before positivity WHNF;
- Every primary family, constructor, and supplied recursor metadata field (counts, lists, `k`,
  `isUnsafe = false`, and per-rule `(ctor, nfields)` using container public constructor names on
  auxiliary recursors) equals its derived value. -/
def AdmitStep9Metadata (st st' : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  ∃ disc : DiscoveryResult,
    runNestedDiscovery st first.levelParams sortNames first.numParams types ctors = .ok disc ∧
    computeIndFlags sortNames disc.primReplaced disc.auxReplaced = (first.isRec, first.isReflexive) ∧
    kI.isRec = first.isRec ∧
    (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      ty.levelParams = first.levelParams ∧
      ty.all = sortNames ∧
      ty.numParams = kI.params.size ∧
      (kI.indices[s]?).map Array.size = some ty.numIndices ∧
      (kI.ctors[s]?).map Array.size = some ty.ctors.length ∧
      ty.numNested = kI.auxSorts.size ∧
      ty.isRec = first.isRec ∧
      ty.isReflexive = first.isReflexive ∧
      ty.isUnsafe = false) ∧
    (∀ c ∈ ctors,
      c.levelParams = first.levelParams ∧
      c.numParams = kI.params.size ∧
      c.isUnsafe = false) ∧
    (∀ r ∈ recs,
      r.all = sortNames ∧
      r.numParams = kI.params.size ∧
      r.numMotives = kI.motiveCount ∧
      r.numMinors = kI.minorCount ∧
      r.k = kI.isK ∧
      r.isUnsafe = false ∧
      ∃ sNat mo expectedNidx expectedCtors,
        st'.table.get? r.name = some (.recr st.kE.size sNat mo) ∧
        expectedRecSpec st' kI types sNat = .ok (expectedNidx, expectedCtors) ∧
        r.numIndices = expectedNidx ∧
        r.rules.length = expectedCtors.size ∧
        ∀ (i : Nat) (rule : Export.RecursorRule), r.rules[i]? = some rule →
          expectedCtors[i]? = some (rule.ctor, rule.nfields))

/-! ### Step 10: Canonical recursor generation, restoration, `C`/`R₀` typing & `eqProjExpr` (`lab/ideas/kernel-soundness/inductive-admission.md` §10) -/

/-- Step 10 specification (`lab/ideas/kernel-soundness/inductive-admission.md` §10):
- `generateBlockRecs` succeeds on the expanded block `(disc, auxKSpecs, kI, metaOrders)`, verifying
  capture-avoiding restoration of every primary constructor body against its original submission
  and producing `genPkg : GenRecPackage` free of `_nested` names;
- In the constructor-only axiom world `E_C` (`stC`), every generated recursor type `gr.type`
  translates and inhabits a sort (`E_C[.nil] ⊢ genTyC : .sort u`);
- In the recursor-only axiom world `E_R0` (`stR0`), extending `E_C` by ONLY the `m + N` generated
  recursors as opaque axioms (zero new ι/K/η/proj rules), every generated rule's symbolic redex
  and oriented RHS translate and typecheck with `E_R0[.nil] ⊢ rhsTy ≡ redexTy typ` (hence
  `E_R0[.nil] ⊢ rhs : redexTy` without reducing the redex by any new rule);
- Every supplied recursor `r ∈ recs` (at its installed `st'.table` target `sNat`) matches its
  generated `GenRecSpec` on `name`, `levelParams.length`, exact structural `eqProjExpr` of `r.type`,
  rule count, and per-rule `(ctor, nfields)` and exact structural `eqProjExpr` of `rule.rhs`
  (never conversion fallback). -/
def AdmitStep10RecursorGen (st st' : RawState) (kI : KInductive)
    (metaOrders : Array (Array (Array Nat)))
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  ∃ (disc : DiscoveryResult) (stFPrimary stFtemp : RawState) (auxKSpecs : Array AuxKSpec)
    (kEC : KEnv) (tabC : Std.HashMap Name KBinding) (ctorFlatPos : Std.HashMap (Nat × Nat) Nat)
    (genPkg : GenRecPackage) (stR0 : RawState)
    (ζC ζR0 : Sigs) (E_C : Env ζC) (E_R0 : Env ζR0),
    let stC : RawState := { stFPrimary with kE := kEC, table := tabC }
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    pushAllCtorsInC stFPrimary ctors ℓ 0 types stFPrimary.kE stFPrimary.table ∅ =
      .ok (kEC, tabC, ctorFlatPos) ∧
    generateBlockRecs st first kI metaOrders types ctors disc auxKSpecs = .ok genPkg ∧
    checkGenRecsInCR0 stC (if kI.largeElim then ℓ + 1 else ℓ) (types.length + disc.auxQueue.size) genPkg = .ok stR0 ∧
    EnvWF E_C ∧ KEnv.Denotes stC.kE E_C ∧ st.ka.Valid E_C ∧
    EnvWF E_R0 ∧ KEnv.Denotes stR0.kE E_R0 ∧ st.ka.Valid E_R0 ∧
    stR0.kE.size = stC.kE.size + genPkg.recs.size ∧
    genPkg.elimLvls.length = (if kI.largeElim then ℓ + 1 else ℓ) ∧
    genPkg.recs.size = types.length + disc.auxQueue.size ∧
    (∀ gr ∈ genPkg.recs.toList,
      exportMentionsRoot "_nested" gr.type = false ∧
      (∃ (kGenTy : KExpr) (genTyC : Expr ζC genPkg.elimLvls.length 0)
         (u : Level genPkg.elimLvls.length),
        translateExportExpr stC genPkg.elimLvls List.nil false none 0 gr.type = .ok kGenTy ∧
        KExpr.Denotes E_C genPkg.elimLvls.length 0 kGenTy genTyC ∧
        E_C[.nil] ⊢ genTyC : .sort u) ∧
      ∀ rule ∈ gr.rules.toList,
        exportMentionsRoot "_nested" rule.rhs = false ∧
        exportMentionsRoot "_nested" rule.symRedex = false ∧
        ∃ (kRedex kRhs : KExpr) (redex' rhs' redexTy' rhsTy' : Expr ζR0 genPkg.elimLvls.length 0),
          translateExportExpr stR0 genPkg.elimLvls List.nil false none 0 rule.symRedex = .ok kRedex ∧
          translateExportExpr stR0 genPkg.elimLvls List.nil false none 0 rule.rhs = .ok kRhs ∧
          KExpr.Denotes E_R0 genPkg.elimLvls.length 0 kRedex redex' ∧
          KExpr.Denotes E_R0 genPkg.elimLvls.length 0 kRhs rhs' ∧
          E_R0[.nil] ⊢ redex' : redexTy' ∧
          E_R0[.nil] ⊢ rhs' : rhsTy' ∧
          E_R0[.nil] ⊢ rhsTy' ≡ redexTy' typ) ∧
    (∀ r ∈ recs,
      ∃ (sNat : Sum Nat Nat) (mo : Array (Array (Array Nat))) (genRec : GenRecSpec),
        let j := match sNat with | .inl s => s | .inr a => types.length + a
        st'.table.get? r.name = some (.recr st.kE.size sNat mo) ∧
        genPkg.recs[j]? = some genRec ∧
        r.name = genRec.name ∧
        r.levelParams.length = genPkg.elimLvls.length ∧
        eqProjExpr r.levelParams genPkg.elimLvls r.type genRec.type = true ∧
        r.rules.length = genRec.rules.size ∧
        ∀ (i : Nat) (rule : Export.RecursorRule), r.rules[i]? = some rule →
          ∃ genRule, genRec.rules[i]? = some genRule ∧
            rule.ctor = genRule.ctor ∧
            rule.nfields = genRule.nfields ∧
            eqProjExpr r.levelParams genPkg.elimLvls rule.rhs genRule.rhs = true)

/-! ### Step 11: Level representation and semantic substitution soundness (`lab/ideas/kernel-soundness/inductive-admission.md` §11) -/

private theorem isNotZeroExportLevel_eval (ν : Name → Nat) :
    ∀ l : Export.Level, isNotZeroExportLevel l = true → 0 < evalExportLevel ν l
  | .zero, h => by simp [isNotZeroExportLevel] at h
  | .param _, h => by simp [isNotZeroExportLevel] at h
  | .succ l, _ => by simp [evalExportLevel]
  | .max a b, h => by
    simp only [isNotZeroExportLevel, Bool.or_eq_true] at h
    simp only [evalExportLevel]
    rcases h with ha | hb
    · exact Nat.lt_of_lt_of_le (isNotZeroExportLevel_eval ν a ha) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (isNotZeroExportLevel_eval ν b hb) (Nat.le_max_right _ _)
  | .imax _ b, h => by
    simp only [isNotZeroExportLevel] at h
    have hb := isNotZeroExportLevel_eval ν b h
    simp only [evalExportLevel]
    have hne : (evalExportLevel ν b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hb)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hb (Nat.le_max_right _ _)

private theorem stripSuccExport_eval (ν : Name → Nat) :
    ∀ l : Export.Level,
      evalExportLevel ν (stripSuccExport l).1 + (stripSuccExport l).2 = evalExportLevel ν l
  | .succ l => by
    have ih := stripSuccExport_eval ν l
    simp only [stripSuccExport, evalExportLevel] at ih ⊢
    omega
  | .zero | .param _ | .max _ _ | .imax _ _ => by simp [stripSuccExport]

private theorem mkMaxExport_eval (ν : Name → Nat) (a b : Export.Level) :
    evalExportLevel ν (mkMaxExport a b) = max (evalExportLevel ν a) (evalExportLevel ν b) := by
  have hTail :
      evalExportLevel ν
        (let (ba, oa) := stripSuccExport a
         let (bb, ob) := stripSuccExport b
         if ba == bb then if oa ≥ ob then a else b else .max a b) =
      max (evalExportLevel ν a) (evalExportLevel ν b) := by
    dsimp only
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      have ha := stripSuccExport_eval ν a
      have hb := stripSuccExport_eval ν b
      rw [h] at ha
      split <;> omega
    · rfl
  unfold mkMaxExport
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
  · split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [evalExportLevel]
    · split
      · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [evalExportLevel]
      · cases b with
        | max u v =>
          dsimp only
          split
          · rename_i h
            simp only [Bool.or_eq_true, beq_iff_eq] at h
            simp only [evalExportLevel]
            rcases h with rfl | rfl <;> omega
          · cases a with
            | max x y =>
              dsimp only
              split
              · rename_i h
                simp only [Bool.or_eq_true, beq_iff_eq] at h
                rcases h with rfl | rfl <;> (simp only [evalExportLevel]; omega)
              · exact hTail
            | _ => exact hTail
        | _ =>
          cases a with
          | max x y =>
            dsimp only
            split
            · rename_i h
              simp only [Bool.or_eq_true, beq_iff_eq] at h
              rcases h with rfl | rfl <;> (simp only [evalExportLevel]; omega)
            · exact hTail
          | _ => exact hTail

private theorem mkIMaxExport_eval (ν : Name → Nat) (a b : Export.Level) :
    evalExportLevel ν (mkIMaxExport a b) =
      if evalExportLevel ν b = 0 then 0 else max (evalExportLevel ν a) (evalExportLevel ν b) := by
  unfold mkIMaxExport
  split
  · rename_i h
    have hb := isNotZeroExportLevel_eval ν b h
    rw [mkMaxExport_eval]
    simp [Nat.ne_of_gt hb]
  · split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp [evalExportLevel]
    · split
      · rename_i h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl <;> (simp only [evalExportLevel]; split <;> omega)
      · split
        · rename_i h; simp only [beq_iff_eq] at h; subst h
          split <;> omega
        · simp [evalExportLevel]

/-- Step 11 semantic valuation soundness (`lab/ideas/kernel-soundness/inductive-admission.md` §11):
simultaneous level specialization `instExportLevel` (with positional unchanged-child preservation
and smart-constructor normalization on changed nodes) preserves `evalExportLevel` identically for
every valuation `ν : Name → Nat`. -/
theorem instExportLevel_eval (srcLps dstLps : List Name) (σ : Name → Export.Level)
    (ν : Name → Nat) :
    ∀ l : Export.Level,
      evalExportLevel ν (instExportLevel srcLps dstLps σ l) =
        evalExportLevel (fun p => evalExportLevel ν (σ p)) l
  | .zero => rfl
  | .param p => rfl
  | .succ a => by
    simp only [instExportLevel, evalExportLevel, instExportLevel_eval srcLps dstLps σ ν a]
  | .max a b => by
    simp only [instExportLevel]
    split
    · simp only [evalExportLevel,
        instExportLevel_eval srcLps dstLps σ ν a, instExportLevel_eval srcLps dstLps σ ν b]
    · rw [mkMaxExport_eval,
        instExportLevel_eval srcLps dstLps σ ν a, instExportLevel_eval srcLps dstLps σ ν b]
      rfl
  | .imax a b => by
    simp only [instExportLevel]
    split
    · simp only [evalExportLevel,
        instExportLevel_eval srcLps dstLps σ ν a, instExportLevel_eval srcLps dstLps σ ν b]
    · rw [mkIMaxExport_eval,
        instExportLevel_eval srcLps dstLps σ ν a, instExportLevel_eval srcLps dstLps σ ν b]
      simp [evalExportLevel]

/-! ### Step 12: The quotient package (`lab/ideas/kernel-soundness/inductive-admission.md` §12) -/

/-- Step 12 specification (`lab/ideas/kernel-soundness/inductive-admission.md` §12): sequential admission of
`Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind` with exact name, duplicate-free level parameters
of arities `(1, 1, 2, 1)`, canonical `eqProjExpr` signature, prerequisite chain
`Eq → Quot → Quot.mk → {Quot.lift, Quot.ind}`, and structural verification of the earlier `Eq`
and `Eq.refl` stored source signatures alongside positional `KEq.isEq`. -/
def AdmitStep12Quotient (st st' : RawState) (c : Export.ConstantDecl) (kind : Export.QuotKind) :
    Prop :=
  c.name = expectedQuotName kind ∧
  c.levelParams.Nodup ∧
  c.levelParams.length = (match kind with | .lift => 2 | _ => 1) ∧
  st.table.get? c.name = none ∧
  (∃ expTy, expectedQuotType kind c.levelParams = .ok expTy ∧
    eqProjExpr c.levelParams c.levelParams c.type expTy = true) ∧
  match kind with
  | .type =>
    ∃ (eqPos : Nat) (kIEq : KInductive) (eqSrc : StoredIndSource)
      (eqTy reflTy : Export.Expr) (mkEqTy mkReflTy : List Name → Export.Expr),
      st.table.get? `Eq = some (.ind eqPos 0) ∧
      st.kE[eqPos]? = some (.inductive kIEq) ∧
      KEq.isEq kIEq = true ∧
      st.indSources.get? eqPos = some eqSrc ∧
      eqSrc.all = (`Eq :: List.nil) ∧
      eqSrc.levelParams.length = 1 ∧
      eqSrc.numParams = 2 ∧
      eqSrc.numNested = 0 ∧
      kIEq.indices.size = 1 ∧
      kIEq.indices[0]?.map Array.size = some 1 ∧
      eqSrc.formerTypes[0]? = some eqTy ∧
      eqSrc.ctors[0]?.bind (·[0]?) = some (`Eq.refl, reflTy) ∧
      eqSrc.ctors[0]?.map Array.size = some 1 ∧
      reservedBuiltinManifest.lookup `Eq = some (.ind 1 2 1 (`Eq.refl :: List.nil) mkEqTy) ∧
      reservedBuiltinManifest.lookup `Eq.refl = some (.ctor `Eq 1 2 0 mkReflTy) ∧
      eqProjExpr eqSrc.levelParams eqSrc.levelParams eqTy (mkEqTy eqSrc.levelParams) = true ∧
      eqProjExpr eqSrc.levelParams eqSrc.levelParams reflTy (mkReflTy eqSrc.levelParams) = true ∧
      st'.kE = st.kE.push (.quot eqPos) ∧
      st'.table = st.table.insert c.name (.quot st.kE.size .type)
  | .ctor =>
    ∃ qpos,
      st.table.get? `Quot = some (.quot qpos .type) ∧
      st'.kE = st.kE ∧
      st'.table = st.table.insert c.name (.quot qpos .mk)
  | .lift =>
    ∃ qpos,
      st.table.get? `Quot = some (.quot qpos .type) ∧
      st.table.get? `Quot.mk = some (.quot qpos .mk) ∧
      st'.kE = st.kE ∧
      st'.table = st.table.insert c.name (.quot qpos .lift)
  | .ind =>
    ∃ qpos,
      st.table.get? `Quot = some (.quot qpos .type) ∧
      st.table.get? `Quot.mk = some (.quot qpos .mk) ∧
      st'.kE = st.kE ∧
      st'.table = st.table.insert c.name (.quot qpos .ind)

/-! ### Step 13: Reserved builtin packages (`lab/ideas/kernel-soundness/inductive-admission.md` §13) -/

/-- Step 13 specification (`lab/ideas/kernel-soundness/inductive-admission.md` §13): unconditional enforcement of the
single-source 23-name `reservedBuiltinManifest` across every candidate declaration kind, including
all generated (supplied and omitted) inductive recursor names. -/
def AdmitStep13ReservedBuiltins (numNested : Nat) : Export.Decl → Prop
  | .«axiom» c isUnsafe =>
    match reservedBuiltinManifest.lookup c.name with
    | none => True
    | some (.ax nl mkTy) =>
      isUnsafe = false ∧
      c.levelParams.length = nl ∧
      eqProjExpr c.levelParams c.levelParams c.type (mkTy c.levelParams) = true
    | some _ => False
  | .«def» c _ _ _ | .«theorem» c _ | .«opaque» c _ _ =>
    reservedBuiltinManifest.lookup c.name = none
  | .quot c kind =>
    ∃ nl, reservedBuiltinManifest.lookup c.name = some (.quot kind nl) ∧
      c.levelParams.length = nl
  | .«inductive» types ctors recs =>
    (∀ r ∈ recs, reservedBuiltinManifest.lookup r.name = none) ∧
    (∀ rn ∈ genRecNames types numNested, reservedBuiltinManifest.lookup rn = none) ∧
    (∀ ty ∈ types,
      match reservedBuiltinManifest.lookup ty.name with
      | none => True
      | some (.ind nl np ni expCtors mkTy) =>
        ty.isUnsafe = false ∧
        types.length = 1 ∧
        ty.numNested = 0 ∧
        ty.levelParams.length = nl ∧
        ty.numParams = np ∧
        ty.numIndices = ni ∧
        ty.all = (ty.name :: List.nil) ∧
        ty.ctors = expCtors ∧
        eqProjExpr ty.levelParams ty.levelParams ty.type (mkTy ty.levelParams) = true
      | some _ => False) ∧
    (∀ ctor ∈ ctors,
      match reservedBuiltinManifest.lookup ctor.name with
      | none => True
      | some (.ctor expInd nl np nf mkTy) =>
        ctor.isUnsafe = false ∧
        types.length = 1 ∧
        types.head?.map (·.name) = some expInd ∧
        ctor.induct = expInd ∧
        ctor.levelParams.length = nl ∧
        ctor.numParams = np ∧
        ctor.numFields = nf ∧
        eqProjExpr ctor.levelParams ctor.levelParams ctor.type (mkTy ctor.levelParams) = true
      | some _ => False)

end Metalean.Checker.Value
