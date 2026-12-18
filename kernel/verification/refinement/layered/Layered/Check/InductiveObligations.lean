import Layered.Check.AddTyped
import Layered.Check.CtorRecFields
import Layered.Check.CtorWorld
import Layered.Check.InductiveBridge
import Layered.Check.ParseSoundness
import Layered.Check.ValidateAllDeps
import Layered.Check.RecursorRowBind
import Layered.Check.ShapeRead
import Layered.Check.GenerateInnerOk
import Layered.Check.MetaStore
import Layered.Check.DeclareFrames
import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonDeps
import Layered.Check.InstallFrame
import Layered.Check.DropRecs

/-!
# Inductive Admission Obligations

The recursor certificates a block's recursor rows are read from (`RecDeclCerts`) and the omitted generated recursors
of a block with supplied recursors (`omittedNames`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

/-- Single-rule primary ι-reduction obligation (without `B.RecAllowed`, which
`recAllowed_of_generate_phase3` discharges separately) for `publicRule_iota_sound_primary`. -/
def PrimaryRuleIotaOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁)
    (nodes₁ : Nat → Option expr_ast.Node) (srcLevels₁ : Nat → Option level_ast.Univ)
    (ps : List U32) (hnd : ps.Nodup) (s : Fin ι.nsorts)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (hpsLen : ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (r : env.Rule) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  let ls : Fin ι.nlevels → Level ps.length := fun j =>
    if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
    else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
  let l : Level ps.length :=
    if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
  ∃ (c : Fin (ι.nctors s)) (occC : Occurrence)
    (rhs₀ : Expr (ζ₀.snoc (.inductive ι)) ps.length 0),
    let Γ := Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec (.inl s) c
    let arity := ι.allCtorArity (.inl s) c
    let p := dec.ctorPerm (.inl s) c
    let ps' : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := fun rf =>
      .var ⟨ι.casesEnd + (p.toLean ⟨(ι.ctors s c).nfields + rf.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val,
        by have := (p.toLean ⟨(ι.ctors s c).nfields + rf.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).isLt; omega⟩
    let is := fun i => E₁.allTargetIndex .here ls ps' (.inl s) c fds i
    let ctorApp : Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) := .ctor .here s c ls ps' fds recFds
    let prefixVars : Fin ι.casesEnd → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      fun v => .var ⟨v.val, by omega⟩
    let args : Fin (ι.recrEnd (.inl s)) → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      Fin.snoc (Fin.append prefixVars is) ctorApp
    let adaptMins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ps.length (ι.casesEnd + arity) :=
      fun t c₁ =>
        let nIhs := ι.allCtorNIhs t c₁
        let caseTele := E₁.allCaseTele .here ls
          (fun q => .var (IndSig.RecrBinder.param (s := .inl s) q).resolve)
          (fun t' => .var (IndSig.RecrBinder.motive (s := .inl s) t').resolve) t c₁
        let minorVar : Expr (ζ₀.snoc (.inductive ι)) ps.length
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) :=
          .var ⟨(IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.val,
            by have h := (IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.isLt; omega⟩
        let pubFieldArgs : Fin (ι.allCtorArity t c₁) → Expr (ζ₀.snoc (.inductive ι)) ps.length
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun j =>
          let pos := (dec.ctorPerm t c₁).toMeta j
          .var ⟨ι.recrEnd (.inl s) + pos.val, by have := pos.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
        let pubIhArgs : Fin nIhs → Expr (ζ₀.snoc (.inductive ι)) ps.length
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun k =>
          let coreIdx := Leap.EndStatement.publicIhCoreIdx dec t c₁ k
          .var ⟨ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + coreIdx.val,
            by have := coreIdx.isLt; omega⟩
        (caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)).subst args
    r.nfields.val = ι.allCtorArity (.inl s) c ∧
    B₁.resolve r.ctor = some occC ∧
    B₁.coord occC = some (.ctor .here s c) ∧
    ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ ps hnd .nil (fun _ => none) r.rhs rhs₀ ∧
    ExprProjTeleOK E₁ B₁ nodes₁ r.rhs rhs₀ ∧
    (E₁[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E₁ .here ls l dec (.inl s) c) ∧
    (E₁[Γ] ⊢ ok) ∧
    (E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c) ∧
    (∀ q, E₁[Γ] ⊢ ps' q : B.paramType ls ps' q) ∧
    (∀ t, E₁[Γ] ⊢ ms' t : E₁.allMotiveType .here ls ps' l t) ∧
    (∀ t c₁, E₁[Γ] ⊢ adaptMins t c₁ : E₁.allCaseFnType .here ls ps' ms' t c₁) ∧
    (∀ f, E₁[Γ] ⊢ fds f :
      ((B.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps' fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) ∧
    (∀ f, E₁[Γ] ⊢ recFds f :
      ((B.ctors s c).recursive f).instantiatedType B .here ls ps' (Fin.append ps' fds)) ∧
    (E₁[Γ] ⊢ Fin.append ps' fds ⊣ (B.params ++ (B.ctors s c).ordinaryTele){ls}) ∧
    (E₁[Γ] ⊢ B.iotaType .here ls ps' ms' s c fds recFds : .sort l) ∧
    (E₁[Γ] ⊢ rhs₀.wkClosed.apps (fun v => .var v) ≡
      B.iotaRhs .here ls l ps' ms' adaptMins s c fds recFds :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c)


/-- Single-sort inductive row binding obligation (for `rowReadsAsC_new_inductive`). -/
def IndRowBind {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (recursive : Bool) (s : Fin ι.nsorts) (ind : inductive.Ind) (occ : Occurrence) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  B₁.resolve ind.d.name = some occ →
  B₁.coord occ = some (.ind .here s) ∧
  (∀ c : Fin (ι.nctors s),
    (dec.ctorPerm (.inl s) c).TeleMatch
      (((B.ctors s c).fieldTele B .here Level.param .var).castEnd (Nat.add_assoc ..))
      (dec.srcFields (.inl s) c) ∧
    Leap.EndStatement.TypedFieldExchange E₀ I dec (.inl s) c) ∧
  (∃ hct : ind.ctors.val.length = ι.nctors s,
    ∀ (j : Nat) (hj : j < ind.ctors.val.length),
      ∃ occC, B₁.resolve (ind.ctors.val[j]'hj) = some occC ∧
        B₁.coord occC = some (.ctor .here s ⟨j, hct ▸ hj⟩)) ∧
  (recursive = false → ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
  (B.level ≠ .zero →
    (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
      ((B.ctors s' c).ordinary f).level ≤ B.level) ∧
    (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
      ∃ u_r : Level ι.nlevels,
        (E₁[B.params ++ (B.ctors s' c).ordinaryTele] ⊢
          Metalean.Checker.Value.recFieldBaseType E₁ .here s' c r : .sort u_r) ∧
        u_r ≤ B.level))

/-- The literal-former coverage restriction of the recursor rows: every family former's type, read in the arena
`N`, is a literal Π chain over the `np` parameters and the family's indices. -/
def FormersLiteral (N : scope_backend.Storage) (inds : List inductive.Ind) (np : Nat) : Prop :=
  ∀ i ∈ inds, ∃ R, RawTermDenotes (termCell N) i.d.ty R ∧
    ∀ j < np + i.indices.val, ∃ a b, rawPiPeel R j = some (.pi a b)

/-- The constructor-dependent obligations of a block's recursor rows, over the recursor's universe parameters `ps`:
the minor premise group reads as the public cases, and each recursor rule satisfies the primary ι-rule obligation. -/
def RecrCtorOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (nodesOut : scope_backend.Storage) (levelsOut : verified_arena.Arena level_ast.Univ)
    (ps : List U32) (Pv Mv Miv : List (U32 × RawTerm)) (np nm nmin : Usize) (kLike : Bool)
    (inds : List inductive.Ind) (hnsorts : ι.nsorts = inds.length) (decls : List env.Decl) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  ∀ (hnd : ps.Nodup) (hpsLen : ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
    (∀ hE₁ : EnvWF E₁,
      MinorsOblig (recWorld hE₁ B₁ (termCell nodesOut) (arenaCell levelsOut) ps hnd) .here dec hpsLen Pv Mv Miv) ∧
    ∀ (s : Fin ι.nsorts) (hsD : s.val < decls.length) (rules : alloc.vec.Vec env.Rule),
      (decls[s.val]'hsD).kind = .Recursor np (inds[s.val]'(hnsorts ▸ s.isLt)).indices nm nmin rules kLike
        (inds[s.val]'(hnsorts ▸ s.isLt)).d.name →
      ∀ r ∈ rules.val, PrimaryRuleIotaOblig B₁ (termCell nodesOut) (arenaCell levelsOut) ps hnd s dec hpsLen r

/-- The typing of a block's constructors that `ordinary_block_admit_and_setSupported` consumes: its ordinary
fields and their levels, its recursive fields' telescopes and indices, and its target indices. -/
def BlockDirectWF {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0) : Prop :=
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
    FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega)) ((I.ctors s c).ordinary f)) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
    I.LevelOK ((I.ctors s c).ordinary f).level) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
    ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
        Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
      (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
        ((I.ctors s c).recursive f).indices i =
          (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
      I.IdxWF E₀ ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
        (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
        (fun p => .var ⟨p.val, by omega⟩) idx₀) ∧
  (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
      (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices)

/-- The correspondence binding a logical constructor `(s, c)`'s ordinary fields to the physical constructor
`ct` with field shapes `sh`, read in the logical world `(E₀, B₀)` at the phase-2 arenas `nodes`/`levels`:
`sh` has one ordinary entry per logical ordinary field, and at the binder `p` holding the `k`-th ordinary
field, the logical field's type denotes the binder's domain instantiated at the locals `qs` the walk opened
before it (a prefix of `qsAll`), in any frame equivalent to the logical constructor context so far, under any
free map sending the parameter and ordinary-field locals to their frame variables, and its level is the sort
that the field's certificate infers. -/
def CtorOrdMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ) (ps : List U32)
    (hnd : ps.Nodup) (W : World) (T : LocalTable) (Δ : Ctx) {ι : IndSig} (I : Inductive ζ₀ ι)
    (hnl : ι.nlevels = ps.length) (np : Nat) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ct : inductive.Ctor)
    (sh : List (Option (U32 × Usize))) (qsAll : List (U32 × RawTerm)) : Prop :=
  sh.countP (·.isNone) = (ι.ctors s c).nfields ∧
  ∀ (rc : RawTerm), RawTermDenotes nodes ct.d.ty rc →
  ∀ (p : Nat) (ra rb : RawTerm) (k : Fin (ι.ctors s c).nfields),
    rawPiPeel rc p = some (.pi ra rb) → np ≤ p → sh[p - np]? = some none →
    (sh.take (p - np)).countP (·.isNone) = k.val →
    ∀ (qs t : List (U32 × RawTerm)), qsAll = qs ++ t → qs.length = p → (qs.map (·.1)).Nodup →
    ∀ (f : Nat) (hkf : ι.nparams + k.val = f) (Γ : Metalean.Ctx ζ₀ ps.length 0 f) (φ : U32 → Option (Var f)),
      CtxEquiv E₀ Γ (ctxRecast hnl hkf (I.params ++ (I.ctors s c).ordinaryTeleAux k.val k.isLt.le)) →
      CtorFreeSpec np sh qs φ →
    ∀ d, RawTermDenotes nodes d (ra.substBlock (qs.map fun q => RawTerm.free q.1) 0) →
      ExprDenotes E₀ .all B₀ nodes levels ps hnd (varTele Γ) φ d
        (exprRecast hnl hkf ((I.ctors s c).ordinary k).type) ∧
      ∀ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) → Replays W T Δ (.whnf τ (.sort u)) →
        LvlDenotes ps u (levelRecast hnl ((I.ctors s c).ordinary k).level)

/-- The rows a block with generated recursors writes over `rows`: its types, constructors, recursors and
metadata rows. -/
def blockRows (rows : U32 → Option env.Decl) (ds : List env.Decl) (np : Usize) (ctors : List inductive.Ctor)
    (decls dsMeta : List env.Decl) : U32 → Option env.Decl :=
  dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
    (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
          Function.update r c.d.name (some (ctorRow np c)))
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))

/-- Prop-projection motive obligation for the newly admitted inductive block `.here` under each of its decorations
in `B₁` (for `worldAgrees_extend_step_lifted`'s `hPropSplit`). -/
def NewIndPropProjOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as} (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁) : Prop :=
  ∀ dec : IndBlockDecor (E₀.snoc (.inductive I)) .here, B₁.indDecor .here = some dec →
    Leap.SessionTheory.PropProjMotiveOKForDecor (E₀.snoc (.inductive I)) pre₁ .here dec

/-- The recursor declarations' certificates a block's recursor rows are read from: the parameter walk of the first
former, each family's motive certificate and its `InfoIn` locals, the order of all the opened locals, the minor premise
locals among them, the number of minor premises, the gadgets' invariant over the block's rows, the output arenas
`NOut`/`LOut` the checkers' arenas embed into, and the cells of the levels and of `Zero` there. -/
def RecDeclCerts (rows : U32 → Option env.Decl) (ds : List env.Decl) (ck5 ck7 ck8 : check.Checker)
    (selfRec : inductive.Recursors)
    (NOut : scope_backend.Storage) (LOut : verified_arena.Arena level_ast.Univ) (Δ : Ctx)
    (inds : List inductive.Ind) (ctors : List inductive.Ctor) (i0 : inductive.Ind) (levels : Slice U32) (elim : U32)
    (Pv Mv Miv : List (U32 × RawTerm)) (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) : Prop :=
  ∃ (T : LocalTable) (infos : List inductive.Info) (e0 : U32) (params : List U32)
    (opens : List (List (U32 × RawTerm))),
    PiPeel (engineWorld ck8.en) T Δ (termCell ck8.en.t.scope) ck8.gadgets i0.d.ty Pv e0 ∧
    Pv.length = i0.params.val ∧
    List.Forall₂ (VarOK ck8.en.t.scope ck8.en.locals) params Pv ∧
    List.Forall₂ (fun i info => ∃ n, MotiveCert (engineWorld ck8.en) T Δ ck8.en ck8.gadgets n Pv levels elim i info)
      inds infos ∧
    List.Forall₂ (InfoIn ck8.en.t.scope ck8.en.locals) infos Is ∧
    Mv = Is.map (·.2.2) ∧
    (Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten).Pairwise
      (fun a b => a.1.val < b.1.val) ∧
    Miv.Sublist opens.flatten ∧ List.Forall₂ (VarOK ck8.en.t.scope ck8.en.locals) selfRec.minors.val Miv ∧
    Miv.length = ctors.length ∧ Rs.length = ctors.length ∧ selfRec.minors.val.length = ctors.length ∧
    GadgetsInv ck8.en.t (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
        Function.update r c.d.name (some (ctorRow i0.params c)))
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))
      ck8.gadgets ∧
    TermArenasExtend ck5.en.t.scope NOut ∧ ArenaExtends ck5.en.t.u.levels LOut ∧
    TermArenasExtend ck8.en.t.scope NOut ∧ ArenaExtends ck8.en.t.u.levels LOut ∧
    ArenaExtends ck7.en.t.u.levels LOut ∧ arenaCell LOut 0 = some .Zero ∧
    List.Forall₂ (fun l p => arenaCell LOut l.val = some (.Param p)) levels.val i0.d.params.val


/-- The generated recursors no supplied recursor names (`inductive.rs:1881-1885`). -/
def omittedNames (generated : List env.Decl) (recs : List inductive.Rec) : List U32 :=
  (generated.map (·.name)).filter (fun n => recs.all (·.d.name != n))

/-- Single-constructor row binding obligation (genuinely consumes the constructor telescope,
`CtorStep` chain, and `PosWalk` decomposition derived by `ctorCert_to_ctorTele_and_pos`
from Phase 2's `CtorCert`, mirroring `hFormerMatch`, before supplying `rowReadsAsC_new_constructor`). -/
def CtorRowBind {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (rowsC : U32 → Option env.Decl) (ck3 : check.Checker) (G3 : Ghost) (Δ3 : Ctx)
    (inds : Slice inductive.Ind) (params levels : Slice U32) (ul : Lvl)
    (nodesOut : Nat → Option expr_ast.Node)
    (ps : List U32) (hnd0 : ps.Nodup) (hnlevels : ι.nlevels = ps.length)
    (ct : inductive.Ctor) (occ : Occurrence) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let B := (E₁.get .here).block
  let nodesCk3 := termCell ck3.en.t.scope
  let levelsCk3 := arenaCell ck3.en.t.u.levels
  B₁.resolve ct.d.name = some occ →
  ∃ (ty₀ : Expr (ζ₀.snoc (.inductive ι)) ps.length 0)
    (u : Level ps.length),
    ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 .nil (fun _ => none) ct.d.ty ty₀ ∧
    ExprProjTeleOK E₁ B₁ nodesCk3 ct.d.ty ty₀ ∧
    (E₁[.nil] ⊢ ty₀ : .sort u) ∧
    ∀ (i0 : inductive.Ind) (xs : List U32) (bodyF : U32)
      (doms : List U32) (_ : doms.length = xs.length)
      (states : List (List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))))
      (_ : states.length = xs.length + 1)
      (Δ_ctor : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 xs.length)
      (ef' : Expr (ζ₀.snoc (.inductive ι)) ps.length xs.length) (uf : Level ps.length),
      inds.val[0]? = some i0 →
      i0.params.val ≤ xs.length →
      xs.length - i0.params.val = ct.fields.val →
      TeleWF E₁ (fun _ => True) .nil Δ_ctor →
      (∀ (k : Nat) (hk : k < xs.length),
        let Δ_pre : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ps.length 0 k :=
          (splitTele0 (p := k) (q := xs.length - k) (Δ_ctor.castEnd (by omega))).1
        CtorStep rowsC (engineWorld ck3.en) G3.locals Δ3 ck3 i0.params params ul .Positive inds levels
          (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'hk) (states[k + 1]'(by omega)) ∧
        ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 (varTele Δ_pre)
          (fun _ => none) (doms[k]'(by omega))
          (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) ∧
        ExprProjTeleOK E₁ B₁ nodesCk3 (doms[k]'(by omega))
          (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) ∧
        (i0.params.val ≤ k →
          ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
            (Δ_rec : Metalean.Ctx (ζ₀.snoc (.inductive ι)) ps.length k (k + qsP.length))
            (φF : U32 → Option (Var (k + qsP.length)))
            (efR' : Expr (ζ₀.snoc (.inductive ι)) ps.length (k + qsP.length)) (ufR : Level ps.length),
            TeleWF E₁ (fun _ => True) Δ_pre Δ_rec ∧
            RawTermDenotes nodesCk3 efP raw' ∧
            ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 (varTele (Δ_pre ++ Δ_rec)) φF efP efR' ∧
            ExprProjTeleOK E₁ B₁ nodesCk3 efP efR' ∧
            (E₁[Δ_pre ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
            (E₁[Δ_pre] ⊢ Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ))) →
      ExprDenotes E₁ .all B₁ nodesCk3 levelsCk3 ps hnd0 (varTele Δ_ctor)
        (fun _ => none) bodyF ef' →
      ExprProjTeleOK E₁ B₁ nodesCk3 bodyF ef' →
      (E₁[Δ_ctor] ⊢ ef' : .sort uf) →
      (E₁[.nil] ⊢ ty₀ ≡ Δ_ctor.pi ef' typ) →
      ∃ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (occInd : Occurrence),
        B₁.coord occ = some (.ctor .here sSort c) ∧
        B₁.resolve ct.induct = some occInd ∧
        B₁.coord occInd = some (.ind .here sSort) ∧
        ct.fields.val = ι.allCtorArity (.inl sSort) c ∧
        (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = ps.length),
          let lsFun : Param ps.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          (E₁[B.params{lsI} ++ (dec.srcFields (.inl sSort) c){lsI}] ⊢ ok) ∧
          (dec.ctorPerm (.inl sSort) c).TeleMatch
            (((B.ctors sSort c).fieldTele B .here lsI .var).castEnd (Nat.add_assoc ..))
            ((dec.srcFields (.inl sSort) c){lsI}) ∧
          (E₁[.nil] ⊢
            (ctorHeadSpec E₁ .here sSort c lsI
              (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})).type ≡
            ty₀{lsFun} typ)) ∧
        (B.level = .zero →
          (∀ c' : Fin (ι.nctors sSort), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices sSort))) →
          ∀ dec', B₁.indDecor .here = some dec' →
            Leap.SessionTheory.WrittenCtorTele Layered.Session.index E₁ .here (Layered.Session.tableT B₁)
              (Layered.Session.nodesV nodesOut) ct.d.ty sSort c hi dec' (hnlevels ▸ ty₀))

/-- The family rows' binding obligations: each family name resolves to its family's coordinate, and a block with
constructors satisfies `IndRowBind`. -/
def IndRowsOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁) (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (recursive : Bool) (inds : List inductive.Ind) (hnsorts : ι.nsorts = inds.length) (ctors : List inductive.Ctor) :
    Prop :=
  (∀ (s : Fin ι.nsorts) (occ : Occurrence),
    B₁.resolve (inds[s.val]'(hnsorts ▸ s.isLt)).d.name = some occ → B₁.coord occ = some (.ind .here s)) ∧
  (ctors ≠ [] → ∀ (s : Fin ι.nsorts) (occ : Occurrence),
    IndRowBind B₁ dec recursive s (inds[s.val]'(hnsorts ▸ s.isLt)) occ)

/-- The recursor rows' binding obligations: each recursor name resolves to its recursor's coordinate, each family name
resolves, the family formers are literal (`FormersLiteral` over the arena `N1`), and a block with constructors
satisfies `RecrCtorOblig`. -/
def RecrRowsOblig {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (N1 nodesOut : scope_backend.Storage) (levelsOut : verified_arena.Arena level_ast.Univ)
    (ps : List U32) (Pv Mv Miv : List (U32 × RawTerm)) (np nm nmin : Usize) (kLike : Bool)
    (inds : List inductive.Ind) (hnsorts : ι.nsorts = inds.length) (ctors : List inductive.Ctor)
    (decls : List env.Decl) : Prop :=
  (∀ (s : Fin ι.nsorts) (hsD : s.val < decls.length) (occ : Occurrence),
    B₁.resolve (decls[s.val]'hsD).name = some occ → B₁.coord occ = some (.recr .here (.inl s))) ∧
  (∀ s : Fin ι.nsorts, ∃ occ, B₁.resolve (inds[s.val]'(hnsorts ▸ s.isLt)).d.name = some occ) ∧
  FormersLiteral N1 inds np.val ∧
  (ctors ≠ [] → RecrCtorOblig B₁ dec nodesOut levelsOut ps Pv Mv Miv np nm nmin kLike inds hnsorts decls)

/-- Every logical constructor `(s, c)` corresponds to some physical constructor of phase 2 and its field
shapes: its ordinary fields (`CtorOrdMatch`), its parameter binders, ordinary-field binders and target under
the rigid reading of its type (`CtorRigidMatch`), and its family, the `s`-th of the block's `names`. The
physical constructor's later binders and target do not mention its recursive fields (`CtorRecUnused`), and its
recursive fields correspond to the logical ones (`CtorRecMatch`). -/
def CtorsOrdMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (ck3 : check.Checker) (T : LocalTable) (Δ : Ctx) (ps : List U32) (hnd : ps.Nodup) {ι : IndSig}
    (I : Inductive ζ₀ ι) (hnl : ι.nlevels = ps.length) (np : Nat) (ctors : List inductive.Ctor)
    (shapes : List (alloc.vec.Vec (Option (U32 × Usize)))) (names : List U32) (h0 : ι.nnested = 0)
    (lvls : List U32) (rowsF : U32 → Option env.Decl) (npU : Usize) (paramsS lvlsS : Slice U32) (ul : Lvl)
    (indsS : Slice inductive.Ind) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    ∃ (j : Nat) (hj : j < ctors.length) (hjs : j < shapes.length),
      (∀ (xs : List U32) (sF : CtorWalkState) (ef : U32),
        CtorTele (termCell ck3.en.t.scope)
          (CtorStep rowsF (engineWorld ck3.en) T Δ ck3 npU paramsS ul .Positive indsS lvlsS)
          ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) (ctors[j]'hj).d.ty xs sF ef →
        OpenedRun ck3.en.t.scope ck3.en.locals xs sF.1 →
        CtorOrdMatch B₀ (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnd (engineWorld ck3.en)
          T Δ I hnl np s c (ctors[j]'hj) (shapes[j]'hjs).val sF.1) ∧
      (∀ hnp : ι.nparams = np, CtorRigidMatch B₀ (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnd
        I hnl np hnp s c (ctors[j]'hj) (shapes[j]'hjs).val) ∧
      names[s.val]? = some (ctors[j]'hj).induct ∧
      CtorRecUnused (termCell ck3.en.t.scope) np (ctors[j]'hj) (shapes[j]'hjs).val ∧
      CtorRecMatch B₀ (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnd I h0 hnl np s c
        (ctors[j]'hj) (shapes[j]'hjs).val names lvls

/-- `c` fills one of the `Known` slots whose names the strengthening keeps in every masked world
(`KnownClean`, `StringKnownClean`). -/
def KnownSlot (W : World) (c : U32) : Prop :=
  W.known.nat = some c ∨ W.known.nat_zero = some c ∨ W.known.nat_succ = some c ∨
    W.known.bool_true = some c ∨ W.known.bool_false = some c ∨ W.known.string = some c ∨
    W.known.string_of_list = some c ∨ W.known.char_ = some c ∨ W.known.char_of_nat = some c ∨
    W.known.list = some c ∨ W.known.list_nil = some c ∨ W.known.list_cons = some c

/-- A name no known constant slot holds fills no `Known` slot. -/
theorem not_knownSlot {W : World} {m : U32} (h : ∀ i : Nat, (knownOptions W.known)[i]? ≠ some (some m)) :
    ¬ KnownSlot W m := by
  intro hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact h 0 (by simp [knownOptions, hk])
  · exact h 1 (by simp [knownOptions, hk])
  · exact h 2 (by simp [knownOptions, hk])
  · exact h 10 (by simp [knownOptions, hk])
  · exact h 11 (by simp [knownOptions, hk])
  · exact h 3 (by simp [knownOptions, hk])
  · exact h 4 (by simp [knownOptions, hk])
  · exact h 5 (by simp [knownOptions, hk])
  · exact h 6 (by simp [knownOptions, hk])
  · exact h 7 (by simp [knownOptions, hk])
  · exact h 8 (by simp [knownOptions, hk])
  · exact h 9 (by simp [knownOptions, hk])

/-- The block's family names are new in the world `W` of its phase-1 check: none is settled (`resolved`), no
declared row mentions one, and no family's type mentions one. -/
def BlockNamesFresh (W : World) (resolved : U32 → Prop) (inds : List inductive.Ind) : Prop :=
  ∀ m ∈ inds.map (·.d.name), ¬ resolved m ∧ (∀ n d, W.decl n = some d → ¬ CRowEdge W n m) ∧
    ∀ ind ∈ inds, ¬ CTermNames W.node ind.d.ty m

/-- The world `W` with the declaration rows `R`. -/
noncomputable def withRows (W : Layered.Nbe.World) (R : U32 → Option env.Decl) : Layered.Nbe.World :=
  { W with decl := fun n => (R n).map declInfo }

end Layered.Check
