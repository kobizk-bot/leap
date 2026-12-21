module

public meta import Lean
public import LeapRefinement.Host.PagesRelCoarse
public import LeapRefinement.Host.Twin.Bodies
public import LeapRefinement.Host.Twin.Bodies.Sites
public import LeapRefinement.Host.Twin.Reads

/-!
# Automated unary parametricity prover (`DerivePagesRel`)

Derives kernel-checked `Body.RelOK (A_coarse P) (R_coarse P) (RetOK P)` theorems for `Twin.Body.*`
cores and `ResultOK (RetOK P)` theorems for pure `Kernel.*` helpers returning any `Pages`-containing
type, without tactic search or hardcoded monomorphization hashes.
-/

public meta section

namespace Leap.Host.DerivePagesRel

open Lean Elab Command Meta
open Leap.Host Leap.Host.Occurrence Leap.Host.PagesRel Leap.Statement

/-! ### 1. Mapping Lean types to `PagesPred` predicates (`predFor`) -/

def namedPreds : Std.HashMap Name (Name × Nat) :=
  Std.HashMap.ofList [
    (`Kernel.storage.Flat, (``FlatOK, 1)),
    (`Kernel.storage.Base, (``BaseOK, 1)),
    (`Kernel.storage.FlatMap, (``FlatMapOK, 2)),
    (`Kernel.storage.Map, (``MapOK, 2)),
    (`Kernel.storage.VacantEntry, (``VacantEntryOK, 2)),
    (`Kernel.storage.Entry, (``EntryOK, 2)),
    (`Kernel.verified_arena.Arena, (``ArenaOK, 1)),
    (`Kernel.verified_interner.Interner, (``InternerOK, 2)),
    (`Kernel.term.Universes, (``UniversesOK, 0)),
    (`Kernel.scope_backend.TermHints, (``TermHintsOK, 0)),
    (`Kernel.scope_backend.Storage, (``StorageOK, 0)),
    (`Kernel.scope_backend.StorageView, (``StorageViewOK, 0)),
    (`Kernel.scope_backend.FrozenStorage, (``FrozenStorageOK, 0)),
    (`Kernel.term.Terms, (``TermsOK, 0)),
    (`Kernel.term.Frozen, (``TermFrozenOK, 0)),
    (`Kernel.env.Environment, (``EnvironmentOK, 0)),
    (`Kernel.env.SavedDecls, (``SavedDeclsOK, 0)),
    (`Kernel.snapshot.thaw.Frozen, (``FrozenOK, 0)),
    (`Kernel.parse.views.ModuleViews, (``ModuleViewsOK, 0)),
    (`Kernel.nbe.Store, (``StoreOK, 0)),
    (`Kernel.nbe.View, (``ViewOK, 0)),
    (`Kernel.nbe.Engine, (``EngineOK, 0)),
    (`Kernel.native.Verifier, (``VerifierOK, 0)),
    (`Kernel.check.Checker, (``CheckerOK, 0)),
    (`Kernel.inductive.dependencies.DependencyWalk, (``DependencyWalkOK, 0)),
    (`Kernel.error.Storage, (``ErrorStorageOK, 0)),
    (`Kernel.error.Details, (``ErrorDetailsOK, 0)),
    (`Kernel.error.Importer, (``ErrorImporterOK, 0)),
    (`Kernel.nbe.diagnostic.DiagnosticKind, (``DiagnosticKindOK, 0)),
    (`Kernel.nbe.diagnostic.PendingDiagnostic, (``PendingDiagnosticOK, 0)),
    (`Kernel.nbe.Failure, (``NbeFailureOK, 0)),
    (`Kernel.parse.Batch, (``BatchOK, 0)),
    (`Kernel.parse.Input, (``InputOK, 0)),
    (`Kernel.parse.RecheckState, (``RecheckStateOK, 0)),
    (`Kernel.parse.Work, (``WorkOK, 0)),
    (`Kernel.parse.WorkerState, (``WorkerStateOK, 1)),
    (`Kernel.parse.artifact.arena.Encoder, (``EncoderOK, 0)),
    (`Kernel.parse.checkers.Task, (``TaskOK, 0))
  ]

def mkTrivialPred (ty : Expr) : Expr :=
  Expr.lam `_ ty (.const ``True []) .default

def isTrivialPred (q : Expr) : Bool :=
  match q.consumeMData with
  | .lam _ _ (.const ``True _) _ => true
  | _ => false

partial def peelAbbrev (ty : Expr) : MetaM Expr := do
  let ty := ty.consumeMData.headBeta
  if ty.isApp && ty.getAppFn.isLambda then
    return ← peelAbbrev ty.headBeta
  if ty.isAppOfArity `Aeneas.Std.alloc.sync.Arc 1 then
    peelAbbrev ty.appArg!
  else if ty.isAppOfArity `Aeneas.Std.alloc.boxed.Box 1 then
    peelAbbrev ty.appArg!
  else if ty.getAppFn.isProj ||
          ty.isAppOf `Leap.Host.Generated.PageRecordKind.Elem ||
          ty.isAppOf `Leap.Statement.PureArcKind.Val ||
          ty.isAppOf `Leap.Statement.PureFlatMapKind.Val ||
          ty.isAppOf `Leap.Statement.PureVecKind.Elem ||
          ty.isAppOf `Leap.Statement.PureMapKind.Key ||
          ty.isAppOf `Leap.Statement.PureMapKind.Val ||
          ty.isAppOf `Leap.Statement.CatchKind.Arg ||
          ty.isAppOf `Leap.Statement.CatchKind.OkVal ||
          ty.isAppOf `Leap.Statement.PureSite.Arg ||
          ty.isAppOf `Leap.Statement.PureSite.Reply ||
          ty.isAppOf `Leap.Host.Signature.Arg ||
          ty.isAppOf `Leap.Host.Signature.Reply ||
          ty.isAppOf `Leap.Statement.WorkOutcome ||
          ty.isAppOf `Leap.Host.WorkerValue ||
          ty.isAppOf `Leap.Host.Twin.Arg ||
          ty.isAppOf `Leap.Host.Twin.Reply then
    let ty' ← whnf ty
    if ty' != ty then peelAbbrev ty' else return ty
  else
    if let .const c _ := ty.getAppFn then
      if (`Leap.Host.Twin.Body).isPrefixOf c &&
         (c.toString.endsWith ".In" || c.toString.endsWith ".Out") then
        let ty' ← whnf ty
        if ty' != ty then return ← peelAbbrev ty'
      if (`Kernel).isPrefixOf c && !namedPreds.contains c then
        if let some (.defnInfo _) := (← getEnv).find? c then
          let ty' ← whnf ty
          if ty' != ty then return ← peelAbbrev ty'
    return ty

def levelOfType (ty : Expr) : MetaM Level := do
  match ← whnf (← inferType ty) with
  | .sort (.succ u) => return u
  | _ => return Level.zero

partial def predFor (P : Expr) (ty : Expr) : MetaM (Expr × Bool) := do
  let ty ← peelAbbrev ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if fn.isConstOf `Kernel.storage.page_cache.Pages && args.size == 1 then
    return (mkApp P args[0]!, true)
  if let .const c _ := fn then
    if let some (predNm, numParams) := namedPreds[c]? then
      if args.size == numParams then
        let mut res := mkApp (.const predNm []) P
        for a in args do
          res := mkApp res a
        return (res, true)
  if fn.isConstOf ``Option && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``OptionOK [← levelOfType args[0]!]) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Kernel.error_ast.Error && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``ErrorAstOK [← levelOfType args[0]!]) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf ``List && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``ListOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``VecOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.Slice && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``SliceOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.slice.iter.Iter && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``SliceIterOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.iter.adapters.map.Map && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then return (mkApp4 (.const ``IterMapOK []) args[0]! args[1]! q1 q2, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `core.iter.adapters.filter.Filter && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then return (mkApp4 (.const ``IterFilterOK []) args[0]! args[1]! q1 q2, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `core.iter.adapters.take_while.TakeWhile && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then return (mkApp4 (.const ``IterTakeWhileOK []) args[0]! args[1]! q1 q2, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `core.iter.adapters.chain.Chain && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then return (mkApp4 (.const ``IterChainOK []) args[0]! args[1]! q1 q2, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.iter.adapters.zip.Zip && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then return (mkApp4 (.const ``IterZipOK []) args[0]! args[1]! q1 q2, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.iter.adapters.enumerate.Enumerate && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``IterEnumerateOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.iter.adapters.take.Take && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``IterTakeOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.iter.adapters.rev.Rev && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then return (mkApp2 (.const ``IterRevOK []) args[0]! q, true)
    else return (mkTrivialPred ty, false)
  if fn.isConstOf ``Prod && args.size == 2 then
    let a ← peelAbbrev args[0]!
    let b ← peelAbbrev args[1]!
    if a.isAppOfArity ``Option 1 then
      let elem ← peelAbbrev a.appArg!
      if let .forallE _ dom cod _ := b then
        if !cod.hasLooseBVars then
          let dom' ← peelAbbrev dom
          let cod' ← peelAbbrev cod
          if dom'.isAppOfArity ``Option 1 then
            let domElem ← peelAbbrev dom'.appArg!
            if (← isDefEq domElem elem) && (← isDefEq cod' elem) then
              let (qElem, nt) ← predFor P elem
              if nt then
                return (mkApp2 (.const ``ArcGetMutRetOK []) elem qElem, true)
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 && nt2 then
      let u ← levelOfType args[0]!
      let v ← levelOfType args[1]!
      return (mkApp4 (.const ``ProdOK [u, v]) args[0]! args[1]! q1 q2, true)
    else if nt1 then
      let u ← levelOfType args[0]!
      let v ← levelOfType args[1]!
      return (mkApp3 (.const ``ProdFstOK [u, v]) args[0]! args[1]! q1, true)
    else if nt2 then
      let u ← levelOfType args[0]!
      let v ← levelOfType args[1]!
      return (mkApp3 (.const ``ProdSndOK [u, v]) args[0]! args[1]! q2, true)
    else
      return (mkTrivialPred ty, false)
  if fn.isConstOf ``Sum && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then
      let u ← levelOfType args[0]!
      let v ← levelOfType args[1]!
      return (mkApp4 (.const ``SumOK [u, v]) args[0]! args[1]! q1 q2, true)
    else
      return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.core.result.Result && args.size == 2 then
    let (q1, nt1) ← predFor P args[0]!
    let (q2, nt2) ← predFor P args[1]!
    if nt1 || nt2 then
      let u ← levelOfType args[0]!
      let v ← levelOfType args[1]!
      return (mkApp4 (.const ``CoreResultOK [u, v]) args[0]! args[1]! q1 q2, true)
    else
      return (mkTrivialPred ty, false)
  if fn.isConstOf `Aeneas.Std.Result && args.size == 1 then
    let (q, nt) ← predFor P args[0]!
    if nt then
      return (mkApp2 (.const ``ResultOK [← levelOfType args[0]!]) args[0]! q, true)
    else
      return (mkTrivialPred ty, false)
  if fn.isConstOf `Leap.Host.Occurrence.Body && args.size == 2 then
    let (q, _) ← predFor P args[1]!
    let aC := mkApp (.const ``A_coarse []) P
    let rC := mkApp (.const ``R_coarse []) P
    return (mkApp5 (.const ``Body.RelOK []) args[0]! args[1]! aC rC q, true)
  if let .forallE _ dom cod _ := ty then
    if !cod.hasLooseBVars then
      let domSort ← whnf (← inferType dom)
      let codSort ← whnf (← inferType cod)
      if let .sort (.succ u) := domSort then
        if let .sort (.succ v) := codSort then
          let (qCod, ntCod) ← predFor P cod
          if ntCod then
            let (qDom, _) ← predFor P dom
            return (mkApp4 (.const ``FunOK [u, v]) dom cod qDom qCod, true)
          else
            return (mkTrivialPred ty, false)
    return (mkTrivialPred ty, false)
  return (mkTrivialPred ty, false)

/-! ### 2. Context and derived-theorem registry -/

structure MutCtx where
  idxTy : Expr
  inFam : Expr
  outFam : Expr
  inOK : Expr
  outOK : Expr

structure RelCtx where
  predP : Expr
  aCoarse : Expr
  rCoarse : Expr
  hyps : FVarIdMap Expr := {}
  arcScrut : FVarIdMap (Expr × Expr) := {}
  extra : Array (Expr × Expr) := #[]
  alts : FVarIdMap (Expr × Array Bool) := {}
  mutCtx : Option MutCtx := none

def RelCtx.mkInit (P : Expr) : RelCtx :=
  { predP := P
    aCoarse := mkApp (.const ``A_coarse []) P
    rCoarse := mkApp (.const ``R_coarse []) P }

def RelCtx.withHyp (ctx : RelCtx) (x hx : Expr) : RelCtx :=
  match x with
  | .fvar id => { ctx with hyps := ctx.hyps.insert id hx }
  | _ => ctx

def RelCtx.withExtra (ctx : RelCtx) (e pf : Expr) : RelCtx :=
  { ctx with extra := ctx.extra.push (e, pf) }

def bodyRelName (fn : Name) : Name :=
  `Leap.Host.PagesRel.Body ++ fn.replacePrefix `Leap.Host.Twin.Body .anonymous

def pureRelName (fn : Name) : Name :=
  `Leap.Host.PagesRel.Pure ++ fn

def membersRelName (fn : Name) : Name :=
  `Leap.Host.PagesRel.Members ++ fn.replacePrefix `Leap.Host.Twin.Body .anonymous

def memberArmRelName (fn : Name) (idx : Nat) : Name :=
  (membersRelName fn) ++ Name.mkSimple s!"arm_{idx}"

def memberInOKName (fn : Name) : Name :=
  (membersRelName fn) ++ `InOK

def memberOutOKName (fn : Name) : Name :=
  (membersRelName fn) ++ `OutOK

/-! ### 3. O(1) `ReadsWithin` check, conjunction helpers, and balanced families -/

def isRelevantPureSite (c : Name) : Bool :=
  c == `Leap.Statement.PureSite.checkersRun ||
  c == `Leap.Statement.PureSite.catchWorker ||
  c == `Leap.Statement.PureSite.arcGetMut ||
  c == `Leap.Statement.PureSite.pagesGet ||
  c == `Leap.Statement.PureSite.pagesTrim ||
  c == `Leap.Statement.PureSite.pagesShare ||
  c == `Leap.Statement.PureSite.pagesRenewed ||
  c == `Leap.Statement.PureSite.pagesBytes ||
  c == `Leap.Statement.PureSite.pagesIsShared

def twinReadsName (core : Name) : Name :=
  `Leap.Host.Twin.Reads ++ core.replacePrefix `Leap.Host.Twin.Body .anonymous

def hasTrivialReadsThm (env : Environment) (fn : Name) : Option (Name × Expr) := do
  let rnm := twinReadsName fn
  let snm := rnm ++ `sites
  guard (env.contains rnm)
  let some (.defnInfo sd) := env.find? snm | none
  guard (!sd.value.getUsedConstants.any isRelevantPureSite)
  return (rnm, sd.value)

partial def buildAllPTrivial (sitesExpr : Expr) : MetaM Expr := do
  let e := sitesExpr.consumeMData
  let p := Expr.lam `s (.const `Leap.Statement.PureSite [])
    (← mkEq (mkApp (.const ``trivialArgSite []) (.bvar 0)) (.const ``true [])) .default
  if e.isAppOfArity ``List.nil 1 then
    return mkApp2 (.const ``AllP.nil []) (.const `Leap.Statement.PureSite []) p
  if e.isAppOfArity ``List.cons 3 then
    let head := e.appFn!.appArg!
    let tail := e.appArg!
    let pfHead ← mkEqRefl (.const ``true [])
    let pfTail ← buildAllPTrivial tail
    return mkAppN (.const ``AllP.cons []) #[.const `Leap.Statement.PureSite [], p, head, tail, pfHead, pfTail]
  throwError "buildAllPTrivial: unexpected site list {e}"

def isOpaqueRelPred (c : Name) : Bool :=
  c == ``OptionOK || c == ``ErrorAstOK || c == ``ListOK || c == ``VecOK || c == ``SliceOK ||
  c == ``ResultOK || c == ``FunOK || c == ``ArcGetMutRetOK

def isDefEqFast (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if ← withTransparency .reducible (isDefEq a b) then return true
  if a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppArgs.size == b.getAppArgs.size then
    if ← withTransparency .reducible (isDefEq a.appFn! b.appFn!) then
      return ← isDefEq a.appArg! b.appArg!
    if a.appArg! == b.appArg! then
      if let .const c _ := a.getAppFn then
        if (`Leap.Host.PagesRel).isPrefixOf c then
          return ← isDefEq a b
  return false

partial def findInAndOpen (pf ty goalTy : Expr) : MetaM (Option Expr) := do
  if ← isDefEqFast ty goalTy then
    return some pf
  let tyW ← whnfR ty
  if tyW.isAppOfArity ``And 2 then
    let lhs := tyW.appFn!.appArg!
    let rhs := tyW.appArg!
    if let some p ← findInAndOpen (mkApp3 (.const ``And.left []) lhs rhs pf) lhs goalTy then
      return some p
    if let some p ← findInAndOpen (mkApp3 (.const ``And.right []) lhs rhs pf) rhs goalTy then
      return some p
  let fn := tyW.getAppFn
  if let .const c _ := fn then
    if (`Leap.Host.PagesRel).isPrefixOf c && !isOpaqueRelPred c then
      if let some tyU ← unfoldDefinition? tyW then
        let tyU := tyU.headBeta
        if tyU != tyW then
          return ← findInAndOpen pf tyU goalTy
  return none

partial def findInAndClosed (pf ty goalTy goalW : Expr) : MetaM (Option Expr) := do
  let tyW ← whnfR ty
  let isAnd := tyW.isAppOfArity ``And 2
  let sameAppShape := ty.isApp && goalTy.isApp && ty.getAppFn == goalTy.getAppFn &&
    ty.getAppArgs.size == goalTy.getAppArgs.size
  let mismatch := !sameAppShape &&
    ((isAnd && !goalW.isAppOfArity ``And 2) ||
      (match tyW.getAppFn, goalW.getAppFn with
       | .const c1 _, .const c2 _ => c1 != c2
       | _, _ => false))
  if !mismatch then
    if ← isDefEqFast ty goalTy then
      return some pf
  if isAnd then
    let lhs := tyW.appFn!.appArg!
    let rhs := tyW.appArg!
    if let some p ← findInAndClosed (mkApp3 (.const ``And.left []) lhs rhs pf) lhs goalTy goalW then
      return some p
    if let some p ← findInAndClosed (mkApp3 (.const ``And.right []) lhs rhs pf) rhs goalTy goalW then
      return some p
  else
    let fn := tyW.getAppFn
    if let .const c _ := fn then
      if (`Leap.Host.PagesRel).isPrefixOf c && !isOpaqueRelPred c then
        if let some tyU ← unfoldDefinition? tyW then
          let tyU := tyU.headBeta
          if tyU != tyW then
            return ← findInAndClosed pf tyU goalTy goalW
  return none

partial def findInAnd (pf ty goalTy : Expr) : MetaM (Option Expr) := do
  let goalClosed := !goalTy.hasExprMVar && !goalTy.hasLevelMVar
  let tyClosed := !ty.hasExprMVar && !ty.hasLevelMVar
  if goalClosed && tyClosed then
    findInAndClosed pf ty goalTy (← whnfR goalTy)
  else
    findInAndOpen pf ty goalTy

def unfoldPredOnCtor1 (goal : Expr) : MetaM Expr := do
  let g := goal.consumeMData.headBeta
  if g.isAppOfArity ``And 2 then return g
  let fn := g.getAppFn
  if let .const c _ := fn then
    if (`Leap.Host.PagesRel).isPrefixOf c &&
       c != ``ListOK && c != ``VecOK && c != ``SliceOK && c != ``ResultOK && c != ``FunOK && c != ``ArcGetMutRetOK then
      if let some g' ← unfoldDefinition? g then
        let mut cur := g'.headBeta
        for _ in [:4] do
          if let some r ← reduceRecMatcher? cur then
            cur := r.headBeta
          else if let .const mc mus := cur.getAppFn then
            let env ← getEnv
            if isMatcherCore env mc then
              if let some (.defnInfo d) := env.find? mc then
                cur := ((d.value.instantiateLevelParams d.levelParams mus).beta cur.getAppArgs).headBeta
              else break
            else break
          else break
        return cur
  return g

partial def unfoldPredApp (goal : Expr) : MetaM Expr := do
  let g := goal.consumeMData.headBeta
  if g.isAppOfArity ``And 2 then return g
  let fn := g.getAppFn
  if let .const c _ := fn then
    if (`Leap.Host.PagesRel).isPrefixOf c && !isOpaqueRelPred c then
      if let some g' ← unfoldDefinition? g then
        let g' := g'.headBeta
        let g' := (← reduceRecMatcher? g').getD g'
        let g' := g'.headBeta
        let fn' := g'.getAppFn
        if fn'.isConst && (isMatcherCore (← getEnv) fn'.constName! || fn'.constName!.toString.endsWith ".casesOn") then
          return g
        if g' != g then return ← unfoldPredApp g'
  return g

partial def reduceCtorProj (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isApp && e.getAppFn.isProj then
    let fn' ← reduceCtorProj e.getAppFn
    if fn' != e.getAppFn then
      return ← reduceCtorProj (mkAppN fn' e.getAppArgs).headBeta
  if let .proj s idx inner := e then
    let inner' ← reduceCtorProj inner
    let e' := Expr.proj s idx inner'
    if let some r ← reduceProj? e' then
      return ← reduceCtorProj r
    if inner'.getAppFn.isConst then
      if let some innerU ← unfoldDefinition? inner' then
        if let some r ← reduceProj? (Expr.proj s idx innerU.headBeta) then
          return ← reduceCtorProj r
    return e'
  if e.isAppOfArity ``Prod.fst 3 then
    let inner' ← reduceCtorProj e.appArg!
    if inner'.isAppOfArity ``Prod.mk 4 then
      return ← reduceCtorProj inner'.appFn!.appArg!
    return mkApp e.appFn! inner'
  if e.isAppOfArity ``Prod.snd 3 then
    let inner' ← reduceCtorProj e.appArg!
    if inner'.isAppOfArity ``Prod.mk 4 then
      return ← reduceCtorProj inner'.appArg!
    return mkApp e.appFn! inner'
  if let .const c _ := e.getAppFn then
    if let some info := (← getEnv).getProjectionFnInfo? c then
      if e.getAppArgs.size == info.numParams + 1 then
        let inner' ← reduceCtorProj e.appArg!
        if inner'.isAppOf info.ctorName then
          let iargs := inner'.getAppArgs
          if info.numParams + info.i < iargs.size then
            return ← reduceCtorProj iargs[info.numParams + info.i]!
        return mkApp e.appFn! inner'
  return e

partial def buildBalancedPredFamily (P : Expr) (iVar : Expr) (tyTree : Expr) : MetaM Expr := do
  let e := tyTree.consumeMData
  if e.isAppOfArity ``Bool.casesOn 4 then
    let args := e.getAppArgs
    let cond := args[1]!
    let falseBr := args[2]!
    let trueBr := args[3]!
    let pFalse ← buildBalancedPredFamily P iVar falseBr
    let pTrue ← buildBalancedPredFamily P iVar trueBr
    let motive := Expr.lam `b (.const ``Bool [])
      (Expr.forallE `x (mkAppN (.const ``Bool.casesOn [2]) #[args[0]!, .bvar 0, falseBr, trueBr]) (.sort .zero) .default)
      .default
    return mkAppN (.const ``Bool.casesOn [1]) #[motive, cond, pFalse, pTrue]
  else
    let (q, _) ← predFor P e
    return q

/-! ### 4. Modular proof-term helpers (outside `mutual` for fast compilation) -/

/-- Callback bundle passed to modular helpers so each helper compiles independently under 20k. -/
structure Provers where
  proveVal : RelCtx → Expr → Expr → MetaM Expr
  proveBody : RelCtx → Expr → Expr → MetaM Expr
  proveMBody : RelCtx → Expr → Expr → MetaM Expr
  ensureBody : Name → MetaM Name
  ensurePure : Name → MetaM Name
  ensureMembers : Name → MetaM (Name × Name × Name)
deriving Inhabited

partial def reducePredProjs (g : Expr) : MetaM Expr := do
  let g := g.consumeMData
  if g.isAppOfArity ``And 2 then
    return mkApp2 (.const ``And []) (← reducePredProjs g.appFn!.appArg!) (← reducePredProjs g.appArg!)
  if g.isApp then
    return mkApp g.appFn! (← reduceCtorProj g.appArg!)
  return g

partial def proveGoalByAnd (pr : Provers) (ctx : RelCtx) (goal : Expr) : MetaM Expr := do
  let g := goal.consumeMData
  if g.isConstOf ``True then
    return .const ``True.intro []
  if g.isAppOfArity ``And 2 then
    let lhs := g.appFn!.appArg!
    let rhs := g.appArg!
    let pfL ← proveGoalByAnd pr ctx lhs
    let pfR ← proveGoalByAnd pr ctx rhs
    return mkApp4 (.const ``And.intro []) lhs rhs pfL pfR
  if g.isApp then
    return ← pr.proveVal ctx g.appArg! g.appFn!
  throwError "DerivePagesRel.proveGoalByAnd: unexpected goal {← ppExpr g}"

def tryStdlibVal (pr : Provers) (ctx : RelCtx) (e : Expr) (expectedQ : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if (fn.isConstOf `Aeneas.Std.alloc.sync.Arc.new ||
      fn.isConstOf `Aeneas.Std.alloc.sync.Arc.clone ||
      fn.isConstOf `Aeneas.Std.alloc.sync.Arc.deref ||
      fn.isConstOf `Aeneas.Std.alloc.sync.Arc.as_ref) && args.size >= 1 then
    return some (← pr.proveVal ctx args.back! expectedQ)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.new && args.size == 1 then
    let qElem := (← whnfR expectedQ).getAppArgs.back!
    return some (mkApp2 (.const ``VecOK.new_ok []) args[0]! qElem)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.with_capacity && args.size == 2 then
    let qElem := (← whnfR expectedQ).getAppArgs.back!
    return some (mkApp3 (.const ``VecOK.with_capacity_ok []) args[0]! qElem args[1]!)
  if (fn.isConstOf `alloc.vec.Vec.clear || fn.isConstOf `Aeneas.Std.alloc.vec.Vec.clear) && args.size == 3 then
    let aTy := args[0]!; let aAlloc := args[1]!; let v := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    return some (mkApp4 (.const ``VecOK.clear_ok []) aTy qElem aAlloc v)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.val && args.size == 2 then
    let aTy := args[0]!; let v := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkApp4 (.const ``VecOK.val_ok []) aTy qElem v pfV)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.slice && args.size == 2 then
    let aTy := args[0]!; let v := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkApp4 (.const ``VecOK.slice_ok []) aTy qElem v pfV)
  if fn.isConstOf `Aeneas.Std.Slice.val && args.size == 2 then
    let aTy := args[0]!; let s := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfS ← pr.proveVal ctx s (mkApp2 (.const ``SliceOK []) aTy qElem)
    return some (mkApp4 (.const ``SliceOK.val_ok []) aTy qElem s pfS)
  if (fn.isConstOf `core.slice.Slice.last || fn.isConstOf `Kernel.core.slice.Slice.last) && args.size == 2 then
    let aTy := args[0]!; let s := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfS ← pr.proveVal ctx s (mkApp2 (.const ``SliceOK []) aTy qElem)
    return some (mkApp4 (.const ``SliceOK.last_ok []) aTy qElem s pfS)
  if (fn.isConstOf `alloc.vec.Vec.append || fn.isConstOf `Kernel.alloc.vec.Vec.append) && args.size == 4 then
    let aTy := args[0]!; let aAlloc := args[1]!; let v1 := args[2]!; let v2 := args[3]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pf1 ← pr.proveVal ctx v1 (mkApp2 (.const ``VecOK []) aTy qElem)
    let pf2 ← pr.proveVal ctx v2 (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkAppN (.const ``VecOK.append_ok []) #[aTy, qElem, aAlloc, v1, v2, pf1, pf2])
  if fn.isConstOf ``List.getLast? && args.size == 2 then
    let aTy := args[0]!; let xs := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfXs ← pr.proveVal ctx xs (mkApp2 (.const ``ListOK []) aTy qElem)
    return some (mkApp4 (.const ``ListOK.getLast?_ok []) aTy qElem xs pfXs)
  match e with
  | .proj _ 0 inner =>
    if inner.getAppFn.isConstOf `Aeneas.Data.ListN.ListN.brecOn.go && inner.getAppArgs.size >= 4 then
      let listArg := inner.getAppArgs[3]!.consumeMData
      let slice? :=
        if listArg.isAppOfArity `Aeneas.Std.Slice.list 2 then some listArg.appArg!
        else match listArg with | .proj `Aeneas.Std.Slice 0 s => some s | _ => none
      if let some s := slice? then
        let aTy := inner.getAppArgs[0]!
        let (qElem, _) ← predFor ctx.predP aTy
        return some (← pr.proveVal ctx s (mkApp2 (.const ``SliceOK []) aTy qElem))
  | _ => pure ()
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.push && args.size == 3 then
    let aTy := args[0]!; let v := args[1]!; let x := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    let pfX ← pr.proveVal ctx x qElem
    return some (mkAppN (.const ``VecOK.push_ok []) #[aTy, qElem, v, x, pfV, pfX])
  if (fn.isConstOf `alloc.vec.Vec.pop || fn.isConstOf `Aeneas.Std.alloc.vec.Vec.pop) && args.size == 3 then
    let aTy := args[0]!; let v := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkApp4 (.const ``VecOK.pop_ok []) aTy qElem v pfV)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.index_usize && args.size == 3 then
    let aTy := args[0]!; let v := args[1]!; let i := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkAppN (.const ``VecOK.index_usize_ok []) #[aTy, qElem, v, i, pfV])
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.index_mut_usize && args.size == 3 then
    let aTy := args[0]!; let v := args[1]!; let i := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkAppN (.const ``VecOK.index_mut_usize_ok []) #[aTy, qElem, v, i, pfV])
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.deref && args.size == 2 then
    let aTy := args[0]!; let v := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkApp4 (.const ``VecOK.deref_ok []) aTy qElem v pfV)
  if fn.isConstOf `Aeneas.Std.alloc.vec.Vec.deref_mut && args.size == 2 then
    let aTy := args[0]!; let v := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfV ← pr.proveVal ctx v (mkApp2 (.const ``VecOK []) aTy qElem)
    return some (mkApp4 (.const ``VecOK.deref_mut_ok []) aTy qElem v pfV)
  if fn.isConstOf `Aeneas.Std.Slice.index_usize && args.size == 3 then
    let aTy := args[0]!; let s := args[1]!; let i := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfS ← pr.proveVal ctx s (mkApp2 (.const ``SliceOK []) aTy qElem)
    return some (mkAppN (.const ``SliceOK.index_usize_ok []) #[aTy, qElem, s, i, pfS])
  if fn.isConstOf `Aeneas.Std.Slice.index_mut_usize && args.size == 3 then
    let aTy := args[0]!; let s := args[1]!; let i := args[2]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfS ← pr.proveVal ctx s (mkApp2 (.const ``SliceOK []) aTy qElem)
    return some (mkAppN (.const ``SliceOK.index_mut_usize_ok []) #[aTy, qElem, s, i, pfS])
  if fn.isConstOf `core.option.Option.as_ref && args.size == 2 then
    let aTy := args[0]!; let o := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfO ← pr.proveVal ctx o (mkApp2 (.const ``OptionOK [0]) aTy qElem)
    return some (mkApp4 (.const ``OptionOK.as_ref_ok []) aTy qElem o pfO)
  if fn.isConstOf `core.option.Option.as_mut && args.size == 2 then
    let aTy := args[0]!; let o := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfO ← pr.proveVal ctx o (mkApp2 (.const ``OptionOK [0]) aTy qElem)
    return some (mkApp4 (.const ``OptionOK.as_mut_ok []) aTy qElem o pfO)
  if fn.isConstOf `core.option.Option.unwrap && args.size == 2 then
    let aTy := args[0]!; let o := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfO ← pr.proveVal ctx o (mkApp2 (.const ``OptionOK [0]) aTy qElem)
    return some (mkApp4 (.const ``OptionOK.unwrap_ok []) aTy qElem o pfO)
  if fn.isConstOf `core.option.Option.take && args.size == 2 then
    let aTy := args[0]!; let o := args[1]!
    let (qElem, _) ← predFor ctx.predP aTy
    let pfO ← pr.proveVal ctx o (mkApp2 (.const ``OptionOK [0]) aTy qElem)
    return some (mkApp4 (.const ``OptionOK.take_ok []) aTy qElem o pfO)
  return none

def motiveResultType (motive : Expr) : Option Expr :=
  match motive.consumeMData with
  | .lam _ _ body _ => if !body.hasLooseBVars then some body else none
  | _ => none

partial def buildCasesCombiner (env : Environment) (fn : Expr) (c : Name) (us : List Level)
    (indInfo : InductiveVal) (isCases : Bool) (baseParams : Array Expr) (motiveArg : Expr)
    (major majorTy : Expr) (origAlts : Array Expr) (qMajor pfMajor : Expr)
    (ntMajor hasArc : Bool) (propOfExpr : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let numCtors := indInfo.ctors.length
  let some resTy := motiveResultType motiveArg | return none
  let mut altInfo : Array (Expr × Nat × Name × List Level) := #[]
  for idx in [:numCtors] do
    let ctorNm := indInfo.ctors[idx]!
    let some (.ctorInfo ctorInfo) := env.find? ctorNm | throwError "missing ctor {ctorNm}"
    let ctorUs := if us.length == indInfo.levelParams.length + 1 then us.tail! else us
    let (altTy, ok) ← lambdaBoundedTelescope origAlts[idx]! ctorInfo.numFields fun fieldVars _ => do
      if fieldVars.size == ctorInfo.numFields then
        return (← mkForallFVars fieldVars resTy, true)
      else
        return (resTy, false)
    if !ok then return none
    altInfo := altInfo.push (altTy, ctorInfo.numFields, ctorNm, ctorUs)
  let casesUs := match us with
    | _ :: rest => Level.zero :: rest
    | [] => [Level.zero]
  let rec withAlts (i : Nat) (aVars : Array Expr) : MetaM Expr := do
    if i < numCtors then
      let (altTy, _, _, _) := altInfo[i]!
      withLocalDeclD (Name.mkSimple s!"a{i}") altTy fun aVar =>
        withAlts (i + 1) (aVars.push aVar)
    else
      let mkRebuiltA (s : Expr) : Expr :=
        let r := mkApp (mkAppN fn baseParams) motiveArg
        if isCases then mkAppN (mkApp r s) aVars
        else mkApp (mkAppN r aVars) s
      let motiveA ← withLocalDeclD `s majorTy fun s => do
        let mut prop ← propOfExpr (mkRebuiltA s)
        if hasArc then prop ← mkArrow (← mkEq major s) prop
        if ntMajor then prop ← mkArrow (qMajor.beta #[s]) prop
        mkLambdaFVars #[s] prop
      let rec withHs (j : Nat) (hVars : Array Expr) : MetaM Expr := do
        if j < numCtors then
          let (_, nFields, ctorNm, ctorUs) := altInfo[j]!
          let hTy ← lambdaBoundedTelescope origAlts[j]! nFields fun fieldVars _ => do
            let ctorApp := mkAppN (mkAppN (.const ctorNm ctorUs) baseParams) fieldVars
            let mut prop ← propOfExpr (mkAppN aVars[j]! fieldVars)
            if hasArc then prop ← mkArrow (← mkEq major ctorApp) prop
            if ntMajor then prop ← mkArrow (← unfoldPredOnCtor1 (qMajor.beta #[ctorApp])) prop
            mkForallFVars fieldVars prop
          withLocalDeclD (Name.mkSimple s!"h{j}") hTy fun hVar =>
            withHs (j + 1) (hVars.push hVar)
        else
          let mut core := mkApp (mkAppN (.const c casesUs) baseParams) motiveA
          if isCases then core := mkAppN (mkApp core major) hVars
          else core := mkApp (mkAppN core hVars) major
          if ntMajor then core := mkApp core pfMajor
          if hasArc then core := mkApp core (← mkEqRefl major)
          mkLambdaFVars (aVars ++ hVars) core
      withHs 0 #[]
  some <$> withAlts 0 #[]

def tryCasesOnGeneric (pr : Provers) (ctx : RelCtx) (e : Expr)
    (goalBuilder : RelCtx → Expr → MetaM Expr)
    (propOfExpr : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let .const c us := fn | return none
  let env ← getEnv
  let isCases := isCasesOnRecursor env c
  let isNonRecRec := !isCases && match env.find? c with | some (.recInfo _) => true | _ => false
  if !isCases && !isNonRecRec then return none
  let indName := c.getPrefix
  let some (.inductInfo indInfo) := env.find? indName | return none
  if isNonRecRec && indInfo.isRec then return none
  let args := e.getAppArgs
  let numParams := indInfo.numParams
  let numIndices := indInfo.numIndices
  let numCtors := indInfo.ctors.length
  let baseParams := args[:numParams].toArray
  let (indices, major, origAlts, extraArgs) ←
    if isCases then
      let majorIdx := numParams + 1 + numIndices
      if args.size < majorIdx + 1 + numCtors then return none
      pure (args[numParams + 1 : majorIdx].toArray,
            args[majorIdx]!,
            args[majorIdx + 1 : majorIdx + 1 + numCtors].toArray,
            args[majorIdx + 1 + numCtors:].toArray)
    else
      let altsStart := numParams + 1
      let idxStart := altsStart + numCtors
      let majorIdx := idxStart + numIndices
      if args.size <= majorIdx then return none
      pure (args[idxStart : majorIdx].toArray,
            args[majorIdx]!,
            args[altsStart : idxStart].toArray,
            args[majorIdx + 1:].toArray)
  let majorTy ← inferType major
  if indName == ``Eq && numParams == 2 && numIndices == 1 && numCtors == 1 then
    let α := baseParams[0]!; let a := baseParams[1]!
    let b := indices[0]!
    let origAlt := origAlts[0]!
    let substEq (b' h' : Expr) (es : Array Expr) : Array Expr :=
      es.map fun arg => arg.replace fun sub =>
        if sub == major then some h' else if sub == b then some b' else none
    let motive ← withLocalDeclD `b' α fun b' => do
      withLocalDeclD `h' (← mkEq a b') fun h' => do
        let r := mkApp (mkAppN fn baseParams) args[numParams]!
        let r := if isCases then mkApp3 r b' h' origAlt else mkApp3 r origAlt b' h'
        let rebuilt := mkAppN r (substEq b' h' extraArgs)
        mkLambdaFVars #[b', h'] (← propOfExpr rebuilt)
    let pfAlt ← goalBuilder ctx (mkAppN origAlt (substEq a (← mkEqRefl a) extraArgs))
    let casesUs := match us with | _ :: rest => Level.zero :: rest | [] => [Level.zero]
    let res := mkApp (mkAppN (.const c casesUs) baseParams) motive
    let res := if isCases then mkApp3 res b major pfAlt else mkApp3 res pfAlt b major
    return some res
  if indName == ``Prod && numCtors == 1 then
    if let .fvar bid := major.consumeMData then
      if let some hbase := ctx.hyps.get? bid then
        if (← inferType hbase).isAppOf `Leap.Host.PagesRel.ArcGetMutRetOK then
          let p1 := Expr.proj ``Prod 0 major
          let p2 := Expr.proj ``Prod 1 major
          let body := (origAlts[0]!.beta #[p1, p2]).headBeta
          return some (← goalBuilder ctx (mkAppN body extraArgs))
  let mut arcInfo : Option (Expr × Expr) := none
  if indName == ``Option then
    let m0 := major.consumeMData
    let base? :=
      if m0.isAppOfArity ``Prod.fst 3 then some m0.appArg!.consumeMData
      else match m0 with
        | .proj ``Prod 0 s => some s.consumeMData
        | _ => none
    if let some (.fvar bid) := base? then
      if let some hbase := ctx.hyps.get? bid then
        if (← inferType hbase).isAppOf `Leap.Host.PagesRel.ArcGetMutRetOK then
          arcInfo := some (.fvar bid, hbase)
    else if let .fvar id := m0 then
      arcInfo := ctx.arcScrut.get? id
  let (qMajor, ntMajorRaw) ← predFor ctx.predP majorTy
  let ntMajor := ntMajorRaw && arcInfo.isNone
  let pfMajor ← if ntMajor then pr.proveVal ctx major qMajor else pure (.const ``True.intro [])
  let substMajor (s : Expr) (es : Array Expr) : Array Expr :=
    es.map fun arg => arg.replace fun sub => if sub == major then some s else none
  let mut newAlts : Array Expr := #[]
  for idx in [:numCtors] do
    let ctorNm := indInfo.ctors[idx]!
    let origAlt := origAlts[idx]!
    let some (.ctorInfo ctorInfo) := env.find? ctorNm | throwError "missing ctor {ctorNm}"
    let ctorUs := if us.length == indInfo.levelParams.length + 1 then us.tail! else us
    let altPf ← lambdaBoundedTelescope origAlt ctorInfo.numFields fun fieldVars altBody => do
      let ctorApp := mkAppN (mkAppN (.const ctorNm ctorUs) baseParams) fieldVars
      let bodyWithExtra := mkAppN altBody (substMajor ctorApp extraArgs)
      let buildWithArc (ctxB : RelCtx) : MetaM Expr := do
        if let some (rExpr, hrPf) := arcInfo then
          let eqTy ← mkEq major ctorApp
          withLocalDeclD `heq eqTy fun heq => do
            let mut ctxA := ctxB
            if ctorNm == ``Option.none then
              let pfBackNone := mkApp (Expr.proj ``And 0 hrPf) heq
              let sndProj := Expr.proj ``Prod 1 rExpr
              let backNoneExpr := mkApp sndProj (mkApp (.const ``Option.none [0]) (majorTy.appArg!))
              ctxA := ctxA.withExtra backNoneExpr pfBackNone
            else if ctorNm == ``Option.some && fieldVars.size == 1 then
              let xVar := fieldVars[0]!
              let hSome := mkApp2 (Expr.proj ``And 1 hrPf) xVar heq
              let pfX := Expr.proj ``And 0 hSome
              let pfBack := Expr.proj ``And 1 hSome
              let sndProj := Expr.proj ``Prod 1 rExpr
              ctxA := (ctxA.withHyp xVar pfX).withExtra sndProj pfBack
            mkLambdaFVars #[heq] (← goalBuilder ctxA bodyWithExtra)
        else
          goalBuilder ctxB bodyWithExtra
      let res ← if ntMajor then
        let hCtorTy := qMajor.beta #[ctorApp]
        let hmUnf ← unfoldPredOnCtor1 hCtorTy
        withLocalDeclD `hm hmUnf fun hm => do
          let mut ctxB := ctx
          if ctorNm == ``List.cons && fieldVars.size == 2 && hmUnf.isAppOfArity ``ListOK 3 then
            let aTy := hmUnf.getAppArgs[0]!; let qElem := hmUnf.getAppArgs[1]!
            let hd := fieldVars[0]!; let tl := fieldVars[1]!
            let pfHd := mkAppN (.const ``ListOK.head_of_cons []) #[aTy, qElem, hd, tl, hm]
            let pfTl := mkAppN (.const ``ListOK.tail_of_cons []) #[aTy, qElem, hd, tl, hm]
            ctxB := (ctxB.withHyp hd pfHd).withHyp tl pfTl
          else
            for fv in fieldVars do
              let fvTy ← inferType fv
              let (qFv, ntFv) ← predFor ctx.predP fvTy
              if ntFv then
                if let some pfFv ← findInAnd hm hmUnf (qFv.beta #[fv]) then
                  ctxB := ctxB.withHyp fv pfFv
          mkLambdaFVars #[hm] (← buildWithArc ctxB)
      else
        buildWithArc ctx
      mkLambdaFVars fieldVars res
    newAlts := newAlts.push altPf
  let casesUs := match us with
    | _ :: rest => Level.zero :: rest
    | [] => [Level.zero]
  if indices.isEmpty && extraArgs.isEmpty && numCtors >= 2 then
    if let some comb ← buildCasesCombiner env fn c us indInfo isCases baseParams args[numParams]!
        major majorTy origAlts qMajor pfMajor ntMajor arcInfo.isSome propOfExpr then
      return some (mkAppN (mkAppN comb origAlts) newAlts)
  let mkRebuilt (s : Expr) : Expr :=
    let r := mkApp (mkAppN fn baseParams) args[numParams]!
    let r := if isCases then
        mkAppN (mkApp (mkAppN r indices) s) origAlts
      else
        mkApp (mkAppN (mkAppN r origAlts) indices) s
    mkAppN r (substMajor s extraArgs)
  let motive ← withLocalDeclD `s majorTy fun s => do
    let mut prop ← propOfExpr (mkRebuilt s)
    if arcInfo.isSome then
      prop ← mkArrow (← mkEq major s) prop
    if ntMajor then
      prop ← mkArrow (qMajor.beta #[s]) prop
    mkLambdaFVars #[s] prop
  let mut res := mkApp (mkAppN (.const c casesUs) baseParams) motive
  if isCases then
    res := mkAppN (mkApp (mkAppN res indices) major) newAlts
  else
    res := mkApp (mkAppN (mkAppN res newAlts) indices) major
  if ntMajor then res := mkApp res pfMajor
  if arcInfo.isSome then res := mkApp res (← mkEqRefl major)
  return some res

partial def reduceBoolTree (e : Expr) : MetaM Expr := do
  let mut cur := e.consumeMData.headBeta
  for _ in [:20] do
    let curR ← whnfR cur
    if let .const c _ := curR.getAppFn then
      if (`Leap.Host.PagesRel.Members).isPrefixOf c then
        if let some u ← unfoldDefinition? curR then
          cur := u.headBeta
          continue
    if curR.isAppOfArity ``Bool.casesOn 4 then
      let args := curR.getAppArgs
      let cond ← whnf args[1]!
      if cond.isConstOf ``false then cur := args[2]!
      else if cond.isConstOf ``true then cur := args[3]!
      else return curR
    else if curR.isAppOfArity ``Bool.rec 4 then
      let args := curR.getAppArgs
      let cond ← whnf args[3]!
      if cond.isConstOf ``false then cur := args[1]!
      else if cond.isConstOf ``true then cur := args[2]!
      else return curR
    else
      return curR
  return cur

def applyBodyThm (pr : Provers) (ctx : RelCtx) (thmNm : Name) (args : Array Expr) (expectedQ : Expr) : MetaM Expr := do
  let mut res := mkApp (.const thmNm []) ctx.predP
  for a in args do
    res := mkApp res a
    let nextTy ← whnfR (← inferType res)
    if let .forallE _ dom body _ := nextTy then
      if !body.hasLooseBVars && (← isProp dom) then
        let domW ← reduceBoolTree dom
        if domW.isApp then
          res := mkApp res (← pr.proveVal ctx domW.appArg! domW.appFn!)
        else
          res := mkApp res (← proveGoalByAnd pr ctx domW)
  let resTy ← inferType res
  if isTrivialPred (← reduceBoolTree expectedQ) then
    let qActual := resTy.getAppArgs[4]!
    if !isTrivialPred (← reduceBoolTree qActual) then
      let sig := resTy.getAppArgs[0]!
      let aTy := resTy.getAppArgs[1]!
      let b := resTy.getAppArgs[5]!
      let hA := Expr.lam `k (.const `Leap.Statement.PureSite [])
        (Expr.lam `a (mkApp (.const `Leap.Statement.PureSite.Arg []) (.bvar 0))
          (Expr.lam `h (mkApp2 ctx.aCoarse (.bvar 1) (.bvar 0)) (.bvar 0) .default) .default) .default
      let hQ := Expr.lam `v aTy (Expr.lam `_ (qActual.beta #[.bvar 0]) (.const ``True.intro []) .default) .default
      return mkAppN (.const ``Body.RelOK.weaken []) #[sig, aTy, ctx.aCoarse, ctx.aCoarse, ctx.rCoarse, qActual, expectedQ, b, hA, hQ, res]
  return res

def applyPureThm (pr : Provers) (ctx : RelCtx) (thmNm : Name) (us : List Level) (args : Array Expr) (expectedQ : Expr) : MetaM Expr := do
  let mut res := mkApp (.const thmNm us) ctx.predP
  for a in args do
    let curTy ← whnfR (← inferType res)
    if curTy.isAppOfArity ``FunOK 5 then
      let qDom := curTy.getAppArgs[2]!
      res := mkApp2 res a (← pr.proveVal ctx a qDom)
    else
      res := mkApp res a
      let nextTy ← whnfR (← inferType res)
      if let .forallE _ dom body _ := nextTy then
        if !body.hasLooseBVars && (← isProp dom) then
          let domW ← reduceBoolTree dom
          if domW.isApp then
            res := mkApp res (← pr.proveVal ctx domW.appArg! domW.appFn!)
          else
            res := mkApp res (← proveGoalByAnd pr ctx domW)
  if isTrivialPred (← reduceBoolTree expectedQ) then
    return .const ``True.intro []
  return res

def isArcProj (ctx : RelCtx) (val : Expr) : MetaM Bool := do
  let v := val.consumeMData
  let base? :=
    if v.isAppOfArity ``Prod.fst 3 || v.isAppOfArity ``Prod.snd 3 then some v.appArg!.consumeMData
    else match v with
      | .proj ``Prod _ s => some s.consumeMData
      | _ => none
  if let some (.fvar bid) := base? then
    if let some hbase := ctx.hyps.get? bid then
      return (← inferType hbase).isAppOf `Leap.Host.PagesRel.ArcGetMutRetOK
  return false

def trackLetArc (ctx : RelCtx) (x val : Expr) : MetaM RelCtx := do
  if val.isAppOfArity ``Prod.fst 3 then
    let base := val.appArg!.consumeMData
    if let .fvar bid := base then
      if let some hbase := ctx.hyps.get? bid then
        if (← inferType hbase).isAppOf `Leap.Host.PagesRel.ArcGetMutRetOK then
          return { ctx with arcScrut := ctx.arcScrut.insert x.fvarId! (base, hbase) }
  return ctx

/-! ### 5. Individual prover functions (each small & fast under 20k) -/

partial def buildAdmissible (pred : Expr) (instCCPO : Expr) : MetaM Expr := do
  let p ← whnfR pred
  if p.isAppOfArity ``ResultOK 2 then
    let us := p.getAppFn.constLevels!
    let args := p.getAppArgs
    return mkApp2 (.const ``admissible_ResultOK us) args[0]! args[1]!
  if p.isAppOfArity ``FunOK 4 then
    let us := p.getAppFn.constLevels!
    let args := p.getAppArgs
    let aTy := args[0]!; let bTy := args[1]!; let q1 := args[2]!; let q2 := args[3]!
    let bLevel := match us with | [_, v] => Level.succ v | _ => Level.one
    let instW ← whnfR instCCPO
    let instB ←
      if instW.isAppOfArity ``Lean.Order.instCCPOPi 3 then
        match instW.appArg!.consumeMData with
        | .lam _ _ body _ =>
          if !body.hasLooseBVars then pure body
          else synthInstance (mkApp (.const ``Lean.Order.CCPO [bLevel]) bTy)
        | fn => pure (mkApp fn (.const ``Unit.unit []))
      else
        synthInstance (mkApp (.const ``Lean.Order.CCPO [bLevel]) bTy)
    let h2 ← buildAdmissible q2 instB
    return mkAppN (.const ``admissible_FunOK us) #[aTy, bTy, instB, q1, q2, h2]
  throwError "DerivePagesRel.buildAdmissible: unsupported predicate {← ppExpr p}"

def isMatcherOrSparse (env : Environment) (c : Name) : Bool :=
  isMatcherCore env c || c.getString!.startsWith "_sparseCasesOn"

partial def unwrapProdProjChain (e : Expr) : Expr × List Nat :=
  let rec go (cur : Expr) (acc : List Nat) : Expr × List Nat :=
    match cur.consumeMData with
    | .proj ``Prod idx s => go s (idx :: acc)
    | c =>
      if c.isAppOfArity ``Prod.fst 3 then go c.appArg! (0 :: acc)
      else if c.isAppOfArity ``Prod.snd 3 then go c.appArg! (1 :: acc)
      else (c, acc)
  go e []

def walkProdProjProof (pf pfTy : Expr) (path : List Nat) : MetaM (Option (Expr × Expr)) := do
  let mut curPf := pf
  let mut curTy := pfTy
  for idx in path do
    let tyW ← whnfR curTy
    if tyW.isAppOfArity ``ProdOK 5 then
      let args := tyW.getAppArgs
      let q1 := args[2]!; let q2 := args[3]!; let x := args[4]!
      let lhs := q1.beta #[Expr.proj ``Prod 0 x]
      let rhs := q2.beta #[Expr.proj ``Prod 1 x]
      if idx == 0 then
        curPf := mkApp3 (.const ``And.left []) lhs rhs curPf
        curTy := lhs
      else
        curPf := mkApp3 (.const ``And.right []) lhs rhs curPf
        curTy := rhs
    else if tyW.isAppOfArity ``ProdFstOK 4 && idx == 0 then
      let args := tyW.getAppArgs
      curTy := args[2]!.beta #[Expr.proj ``Prod 0 args[3]!]
    else if tyW.isAppOfArity ``ProdSndOK 4 && idx == 1 then
      let args := tyW.getAppArgs
      curTy := args[2]!.beta #[Expr.proj ``Prod 1 args[3]!]
    else
      return none
  return some (curPf, curTy)

def isArcOptionScrut (ctx : RelCtx) (m : Expr) : MetaM Bool := do
  let m0 := m.consumeMData
  let base? :=
    if m0.isAppOfArity ``Prod.fst 3 then some m0.appArg!.consumeMData
    else match m0 with
      | .proj ``Prod 0 s => some s.consumeMData
      | _ => none
  if let some (.fvar bid) := base? then
    if let some hbase := ctx.hyps.get? bid then
      return (← inferType hbase).isAppOf `Leap.Host.PagesRel.ArcGetMutRetOK
  if let .fvar id := m0 then
    return (ctx.arcScrut.get? id).isSome
  return false

def mkTrivialOptionOK (aTy x : Expr) (uA : Level) (q1 : Expr) : Expr :=
  mkAppN (.const ``Option.casesOn [Level.zero, uA])
    #[aTy, Expr.lam `s (mkApp (.const ``Option [uA]) aTy) (mkApp3 (.const ``OptionOK [uA]) aTy q1 (.bvar 0)) .default,
      x, .const ``True.intro [], Expr.lam `_ aTy (.const ``True.intro []) .default]

def mkTrivialCoreResultOK (aTy eTy x : Expr) (uA uE : Level) (q1 q2 : Expr) : Expr :=
  mkAppN (.const `Aeneas.Std.core.result.Result.casesOn [Level.zero, uA, uE])
    #[aTy, eTy, Expr.lam `s (mkApp2 (.const `Aeneas.Std.core.result.Result [uA, uE]) aTy eTy)
        (mkAppN (.const ``CoreResultOK [uA, uE]) #[aTy, eTy, q1, q2, .bvar 0]) .default,
      x, Expr.lam `_ aTy (.const ``True.intro []) .default, Expr.lam `_ eTy (.const ``True.intro []) .default]

def tryApplyCachedAlt (pr : Provers) (ctx : RelCtx) (e : Expr) : MetaM (Option Expr) := do
  if let .fvar fid := e.getAppFn then
    if let some (pfFvar, argHasPred) := ctx.alts.get? fid then
      let args := e.getAppArgs
      if args.size == argHasPred.size then
        let mut res := pfFvar
        for i in [:args.size] do
          res := mkApp res args[i]!
          if argHasPred[i]! then
            let dom := (← whnfR (← inferType res)).bindingDomain!
            let domW ← reduceBoolTree dom
            if domW.isApp then
              res := mkApp res (← pr.proveVal ctx domW.appArg! domW.appFn!)
            else
              res := mkApp res (← proveGoalByAnd pr ctx domW)
        return some res
  return none

partial def unfoldMatcherWithAlts (ctx : RelCtx) (c : Name) (us : List Level) (d : DefinitionVal)
    (args : Array Expr) (mkGoal : Expr → Expr)
    (proveBranch : RelCtx → Expr → MetaM Expr) : MetaM Expr := do
  let env ← getEnv
  if !isMatcherCore env c then
    return ← proveBranch ctx ((d.value.instantiateLevelParams d.levelParams us).beta args)
  let some minfo ← getMatcherInfo? c |
    return ← proveBranch ctx ((d.value.instantiateLevelParams d.levelParams us).beta args)
  let firstAlt := minfo.getFirstAltPos
  let numAlts := minfo.numAlts
  if numAlts <= 1 then
    return ← proveBranch ctx ((d.value.instantiateLevelParams d.levelParams us).beta args)
  let firstDiscr := minfo.getFirstDiscrPos
  for di in [:minfo.numDiscrs] do
    if firstDiscr + di < args.size then
      if ← isArcOptionScrut ctx args[firstDiscr + di]! then
        return ← proveBranch ctx ((d.value.instantiateLevelParams d.levelParams us).beta args)
  let rec bindAlts : Nat → RelCtx → Array Expr → MetaM Expr
    | 0, curCtx, curArgs =>
      proveBranch curCtx ((d.value.instantiateLevelParams d.levelParams us).beta curArgs)
    | rem + 1, curCtx, curArgs => do
      let idx := numAlts - (rem + 1)
      if firstAlt + idx >= curArgs.size then
        bindAlts rem curCtx curArgs
      else
        let alt := curArgs[firstAlt + idx]!
        if alt.sizeWithoutSharing < 300 || !alt.isLambda then
          bindAlts rem curCtx curArgs
        else
          let altTy ← inferType alt
          withLetDecl `malt altTy alt fun altFvar => do
            let (pfAltTy, pfAltVal, argHasPred) ← lambdaTelescope alt fun bvars altBody => do
              let rec goB : Nat → RelCtx → Array Expr → Array Bool → MetaM (Expr × Expr × Array Bool)
                | 0, bCtx, binders, flags => do
                  let pfB ← proveBranch bCtx altBody
                  let gTy := mkGoal (mkAppN altFvar bvars)
                  return (← mkForallFVars binders gTy, ← mkLambdaFVars binders pfB, flags)
                | brem + 1, bCtx, binders, flags => do
                  let bi := bvars.size - (brem + 1)
                  let bv := bvars[bi]!
                  let bvTy ← inferType bv
                  if ← isProp bvTy then
                    goB brem bCtx (binders.push bv) (flags.push false)
                  else
                    let (qBv, ntBv) ← predFor curCtx.predP bvTy
                    if ntBv then
                      withLocalDeclD `hbv (qBv.beta #[bv]) fun hbv =>
                        goB brem (bCtx.withHyp bv hbv) (binders.push bv |>.push hbv) (flags.push true)
                    else
                      goB brem bCtx (binders.push bv) (flags.push false)
              goB bvars.size curCtx #[] #[]
            withLetDecl `mpf pfAltTy pfAltVal fun pfFvar => do
              let nextCtx := { curCtx with alts := curCtx.alts.insert altFvar.fvarId! (pfFvar, argHasPred) }
              let nextArgs := curArgs.set! (firstAlt + idx) altFvar
              let bodyPf ← bindAlts rem nextCtx nextArgs
              mkLetFVars #[altFvar, pfFvar] bodyPf
  bindAlts numAlts ctx args

def shouldInlinePolyKernel (d : DefinitionVal) (nargs : Nat) : MetaM Bool := do
  if nargs < d.type.getNumHeadForalls || d.value.sizeWithoutSharing >= 1500 then return false
  if d.value.getUsedConstants.contains ``Lean.Order.fix then return false
  forallTelescope d.type fun xs _ => do
    for x in xs do
      let s ← whnf (← inferType x)
      if s.isSort && !s.sortLevel!.isZero then return true
    return false

def proveValCtor (pr : Provers) (ctx : RelCtx) (c : Name) (e qW goalTy : Expr) : MetaM (Option Expr) := do
  if c == ``Option.none && qW.isAppOfArity ``OptionOK 2 then
    return some (.const ``True.intro [])
  if c == ``Option.some && e.getAppArgs.size == 2 && qW.isAppOfArity ``OptionOK 2 then
    return some (← pr.proveVal ctx e.appArg! qW.getAppArgs[1]!)
  if c == ``List.nil && qW.isAppOfArity ``ListOK 2 then
    return some (mkApp2 (.const ``ListOK.nil_ok []) qW.getAppArgs[0]! qW.getAppArgs[1]!)
  if c == ``List.cons && e.getAppArgs.size == 3 && qW.isAppOfArity ``ListOK 2 then
    let aTy := qW.getAppArgs[0]!; let qElem := qW.getAppArgs[1]!
    let hd := e.getAppArgs[1]!; let tl := e.getAppArgs[2]!
    let pfHd ← pr.proveVal ctx hd qElem
    let pfTl ← pr.proveVal ctx tl (mkApp2 (.const ``ListOK []) aTy qElem)
    return some (mkAppN (.const ``ListOK.cons_ok []) #[aTy, qElem, hd, tl, pfHd, pfTl])
  if c == `Aeneas.Std.alloc.vec.Vec.mk && e.getAppArgs.size == 2 && qW.isAppOfArity ``VecOK 2 then
    return some (← pr.proveVal ctx e.appArg! (mkApp2 (.const ``SliceOK []) qW.getAppArgs[0]! qW.getAppArgs[1]!))
  if c == ``Sum.inl && e.getAppArgs.size == 3 && qW.isAppOfArity ``SumOK 4 then
    return some (← pr.proveVal ctx e.appArg! qW.getAppArgs[2]!)
  if c == ``Sum.inr && e.getAppArgs.size == 3 && qW.isAppOfArity ``SumOK 4 then
    return some (← pr.proveVal ctx e.appArg! qW.getAppArgs[3]!)
  if c == `Aeneas.Std.core.result.Result.Ok && e.getAppArgs.size == 3 && qW.isAppOfArity ``CoreResultOK 4 then
    return some (← pr.proveVal ctx e.appArg! qW.getAppArgs[2]!)
  if c == `Aeneas.Std.core.result.Result.Err && e.getAppArgs.size == 3 && qW.isAppOfArity ``CoreResultOK 4 then
    return some (← pr.proveVal ctx e.appArg! qW.getAppArgs[3]!)
  if (c == `Kernel.error_ast.Error.Invalid || c == `Kernel.error_ast.Error.Unsupported ||
        c == `Kernel.error_ast.Error.Internal) &&
      e.getAppArgs.size == 2 && qW.isAppOfArity ``ErrorAstOK 2 then
    return some (← pr.proveVal ctx e.appArg! qW.getAppArgs[1]!)
  if c == ``Prod.mk && e.getAppArgs.size == 4 && qW.isAppOfArity ``ProdOK 4 then
    let q1 := qW.getAppArgs[2]!; let q2 := qW.getAppArgs[3]!
    let e1 := e.getAppArgs[2]!; let e2 := e.getAppArgs[3]!
    let pf1 ← pr.proveVal ctx e1 q1
    let pf2 ← pr.proveVal ctx e2 q2
    return some (mkApp4 (.const ``And.intro []) (q1.beta #[e1]) (q2.beta #[e2]) pf1 pf2)
  if c == ``Prod.mk && e.getAppArgs.size == 4 && qW.isAppOfArity ``ProdFstOK 3 then
    return some (← pr.proveVal ctx e.getAppArgs[2]! qW.getAppArgs[2]!)
  if c == ``Prod.mk && e.getAppArgs.size == 4 && qW.isAppOfArity ``ProdSndOK 3 then
    return some (← pr.proveVal ctx e.getAppArgs[3]! qW.getAppArgs[2]!)
  let unf ← unfoldPredApp goalTy
  if unf != goalTy then
    return some (← proveGoalByAnd pr ctx (← reducePredProjs unf))
  return none

def proveValStep (pr : Provers) (ctx : RelCtx) (e : Expr) (expectedQ : Expr) : MetaM Expr := do
  let e ← reduceCtorProj e
  let qW ← reduceBoolTree expectedQ
  if isTrivialPred qW then
    return .const ``True.intro []
  let goalTy := (qW.beta #[e]).consumeMData
  if goalTy.isConstOf ``True then
    return .const ``True.intro []
  for (target, pf) in ctx.extra do
    if ← isDefEq target e then
      let pfTy ← inferType pf
      if ← isDefEq pfTy goalTy then return pf
      if let some found ← findInAnd pf pfTy goalTy then return found
  if let some pf ← tryApplyCachedAlt pr ctx e then return pf
  if let .fvar id := e then
    if let some hx := ctx.hyps.get? id then
      let hxTy ← inferType hx
      if ← isDefEqFast hxTy goalTy then return hx
      if goalTy.isAppOfArity ``FunOK 5 && hxTy.isForall then
        if ← isDefEq hxTy goalTy then return hx
      if (← id.getDecl).isLet then
        if ← isDefEq hxTy goalTy then return hx
      if let some found ← findInAnd hx hxTy goalTy then return found
  if e.isApp && e.getAppFn.isLambda then
    return ← pr.proveVal ctx e.headBeta expectedQ
  if let .letE n ty val body _ := e then
    if ← isArcProj ctx val then
      return ← pr.proveVal ctx (body.instantiate1 val) expectedQ
    let (qVal, ntVal) ← predFor ctx.predP ty
    let pfVal ← if ntVal then pr.proveVal ctx val qVal else pure (.const ``True.intro [])
    return ← withLetDecl n ty val fun x => do
      if ntVal then
        withLetDecl `hx (qVal.beta #[x]) pfVal fun hx => do
          let ctx' ← trackLetArc (ctx.withHyp x hx) x val
          mkLetFVars #[x, hx] (← pr.proveVal ctx' (body.instantiate1 x) expectedQ)
      else
        mkLetFVars #[x] (← pr.proveVal ctx (body.instantiate1 x) expectedQ)
  if let .lam n ty body bi := e then
    if qW.isAppOfArity ``FunOK 4 then
      let qDom := qW.getAppArgs[2]!
      let qCod := qW.getAppArgs[3]!
      return ← withLocalDecl n bi ty fun x =>
        withLocalDeclD `hx (qDom.beta #[x]) fun hx => do
          mkLambdaFVars #[x, hx] (← pr.proveVal (ctx.withHyp x hx) (body.instantiate1 x) qCod)
  if let .const c us := e.getAppFn then
    if isMatcherOrSparse (← getEnv) c then
      if let some (.defnInfo d) := (← getEnv).find? c then
        return ← unfoldMatcherWithAlts ctx c us d e.getAppArgs
          (fun app => expectedQ.beta #[app])
          (fun c' body => pr.proveVal c' body expectedQ)
  if let .proj sNm _ s := e then
    if sNm == ``Prod then
      let (base, path) := unwrapProdProjChain e
      if let .fvar bid := base then
        if let some hbase := ctx.hyps.get? bid then
          if let some (pfLeaf, tyLeaf) ← walkProdProjProof hbase (← inferType hbase) path then
            if ← isDefEqFast tyLeaf goalTy then return pfLeaf
            if let some found ← findInAnd pfLeaf tyLeaf goalTy then return found
    let (qS, ntS) ← predFor ctx.predP (← inferType s)
    if ntS then
      let pfS ← pr.proveVal ctx s qS
      if let some found ← findInAnd pfS (← inferType pfS) goalTy then return found
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let (base, path) := unwrapProdProjChain e
    if let .fvar bid := base then
      if let some hbase := ctx.hyps.get? bid then
        if let some (pfLeaf, tyLeaf) ← walkProdProjProof hbase (← inferType hbase) path then
          if ← isDefEqFast tyLeaf goalTy then return pfLeaf
          if let some found ← findInAnd pfLeaf tyLeaf goalTy then return found
    let s := e.appArg!
    let (qS, ntS) ← predFor ctx.predP (← inferType s)
    if ntS then
      let pfS ← pr.proveVal ctx s qS
      if let some found ← findInAnd pfS (← inferType pfS) goalTy then return found
  if let .const c _ := e.getAppFn then
    if (← getEnv).getProjectionFnInfo? c |>.isSome then
      if e.getAppArgs.size > 0 then
        let s := e.getAppArgs.back!
        let (qS, ntS) ← predFor ctx.predP (← inferType s)
        if ntS then
          let pfS ← pr.proveVal ctx s qS
          if let some found ← findInAnd pfS (← inferType pfS) goalTy then return found
  if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    let prop := args[1]!; let dec := args[2]!; let tBr := args[3]!; let eBr := args[4]!
    let eTyP ← peelAbbrev args[0]!
    let pfT ← withLocalDeclD `hc prop fun hc => do
      mkLambdaFVars #[hc] (← pr.proveVal ctx (tBr.beta #[hc]) expectedQ)
    let pfE ← withLocalDeclD `hc (mkNot prop) fun hc => do
      mkLambdaFVars #[hc] (← pr.proveVal ctx (eBr.beta #[hc]) expectedQ)
    if eTyP.isAppOfArity `Aeneas.Std.Result 1 then
      let aTy := eTyP.appArg!
      let u ← levelOfType aTy
      let qElem := (← whnfR expectedQ).getAppArgs.back!
      return mkAppN (.const ``ResultOK.dite_intro [u]) #[aTy, prop, dec, tBr, eBr, qElem, pfT, pfE]
    return mkAppN (.const ``Decidable.byCases [Level.zero]) #[prop, goalTy, dec, pfT, pfE]
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let prop := args[1]!; let dec := args[2]!; let tBr := args[3]!; let eBr := args[4]!
    let eTyP ← peelAbbrev args[0]!
    if eTyP.isAppOfArity `Aeneas.Std.Result 1 then
      let aTy := eTyP.appArg!
      let u ← levelOfType aTy
      let qElem := (← whnfR expectedQ).getAppArgs.back!
      let pfT ← withLocalDeclD `hc prop fun hc => do mkLambdaFVars #[hc] (← pr.proveVal ctx tBr expectedQ)
      let pfE ← withLocalDeclD `hc (mkNot prop) fun hc => do mkLambdaFVars #[hc] (← pr.proveVal ctx eBr expectedQ)
      return mkAppN (.const ``ResultOK.ite_intro [u]) #[aTy, prop, dec, tBr, eBr, qElem, pfT, pfE]
  if e.isAppOfArity `Aeneas.Std.Result.ok 2 then
    let aTy := e.appFn!.appArg!; let x := e.appArg!
    let u ← levelOfType aTy
    let qElem := (← whnfR expectedQ).getAppArgs.back!
    return mkApp4 (.const ``ResultOK.ok_intro [u]) aTy qElem x (← pr.proveVal ctx x qElem)
  if e.isAppOfArity `Aeneas.Std.Result.fail 2 then
    let aTy := e.appFn!.appArg!; let err := e.appArg!
    let u ← levelOfType aTy
    let qElem := (← whnfR expectedQ).getAppArgs.back!
    return mkApp3 (.const ``ResultOK.fail_intro [u]) aTy qElem err
  if e.isAppOfArity `Aeneas.Std.lift 2 then
    let aTy := e.appFn!.appArg!; let x := e.appArg!
    let u ← levelOfType aTy
    let qElem := (← whnfR expectedQ).getAppArgs.back!
    return mkApp4 (.const ``ResultOK.lift_intro [u]) aTy qElem x (← pr.proveVal ctx x qElem)
  if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity `Aeneas.Std.bind 4 then
    let args := e.getAppArgs
    let isAeneas := e.isAppOfArity `Aeneas.Std.bind 4
    let (aTy, bTy, mx, f) := if isAeneas then (args[0]!, args[1]!, args[2]!, args[3]!) else (args[2]!, args[3]!, args[4]!, args[5]!)
    let qB := (← reduceBoolTree expectedQ).getAppArgs.back!
    if mx.isAppOfArity ``core.option.Option.expect0Mut1T0 3 ||
       mx.isAppOfArity ``core.option.Option.unwrapMut0T0 2 then
      let isExp := mx.isAppOfArity ``core.option.Option.expect0Mut1T0 3
      let elemTy := mx.getAppArgs[0]!; let optE := mx.getAppArgs[1]!
      let mut arcBase? : Option (Expr × Expr) := none
      let m0 := optE.consumeMData
      let base? :=
        if m0.isAppOfArity ``Prod.fst 3 then some m0.appArg!.consumeMData
        else match m0 with
          | .proj ``Prod 0 s => some s.consumeMData
          | _ => none
      if let some (.fvar bid) := base? then
        if let some hbase := ctx.hyps.get? bid then
          if (← inferType hbase).isAppOf `Leap.Host.PagesRel.ArcGetMutRetOK then
            arcBase? := some (.fvar bid, hbase)
      let (qElem, ntElem) ← predFor ctx.predP elemTy
      let pfOpt? ← if arcBase?.isNone && ntElem then
          some <$> pr.proveVal ctx optE (mkApp2 (.const ``OptionOK [0]) elemTy qElem)
        else pure none
      let pfH ← withLocalDeclD `x elemTy fun x => do
        withLocalDeclD `heq (← mkEq optE (mkApp2 (.const ``Option.some [0]) elemTy x)) fun heq => do
          let mut ctx' := ctx
          if let some (rExpr, hrPf) := arcBase? then
            let hSome := mkApp2 (Expr.proj ``And 1 hrPf) x heq
            let pfX := Expr.proj ``And 0 hSome
            let pfBack := Expr.proj ``And 1 hSome
            let sndProj := Expr.proj ``Prod 1 rExpr
            ctx' := (ctx'.withHyp x pfX).withExtra sndProj pfBack
          else if let some pfOpt := pfOpt? then
            let pfX ← mkEqMP (← mkCongrArg (mkApp2 (.const ``OptionOK [0]) elemTy qElem) heq) pfOpt
            ctx' := ctx'.withHyp x pfX
          let pair := mkApp4 (.const ``Prod.mk [0, 0]) elemTy
            (← mkArrow elemTy (mkApp (.const ``Option [0]) elemTy)) x
            (mkApp (.const ``Option.some [0]) elemTy)
          mkLambdaFVars #[x, heq] (← pr.proveVal ctx' (f.beta #[pair]) expectedQ)
      if isExp then
        let msg := mx.getAppArgs[2]!
        let nm := if isAeneas then ``ResultOK.aeneas_bind_expect0Mut1T0 else ``ResultOK.bind_expect0Mut1T0
        return mkAppN (.const nm []) #[elemTy, bTy, qB, optE, msg, f, pfH]
      else
        let nm := if isAeneas then ``ResultOK.aeneas_bind_unwrapMut0T0 else ``ResultOK.bind_unwrapMut0T0
        return mkAppN (.const nm []) #[elemTy, bTy, qB, optE, f, pfH]
    let uA ← levelOfType aTy
    let uB ← levelOfType bTy
    let (qA, ntA) ← predFor ctx.predP aTy
    let pfMx ← if ntA then pr.proveVal ctx mx (mkApp2 (.const ``ResultOK [uA]) aTy qA)
      else pure (mkApp2 (.const ``ResultOK.trivial [uA]) aTy mx)
    let pfF ← withLocalDeclD `x aTy fun x =>
      withLocalDeclD `hx (qA.beta #[x]) fun hx => do
        mkLambdaFVars #[x, hx] (← pr.proveVal (if ntA then ctx.withHyp x hx else ctx) (f.beta #[x]) expectedQ)
    if isAeneas then
      return mkAppN (.const ``ResultOK.aeneas_bind_intro [uA, uB]) #[aTy, bTy, qA, qB, mx, f, pfMx, pfF]
    else
      return mkAppN (.const ``ResultOK.bind_intro [uA]) #[aTy, bTy, qA, qB, mx, f, pfMx, pfF]
  if e.isAppOfArity `Aeneas.Std.uncurry 5 then
    let args := e.getAppArgs
    let aTy := args[0]!; let bTy := args[1]!; let f := args[3]!; let p := args[4]!
    let uA ← levelOfType aTy
    let uB ← levelOfType bTy
    let p1 ← reduceCtorProj (mkApp3 (.const ``Prod.fst [uA, uB]) aTy bTy p)
    let p2 ← reduceCtorProj (mkApp3 (.const ``Prod.snd [uA, uB]) aTy bTy p)
    return ← pr.proveVal ctx (f.beta #[p1, p2]) expectedQ
  if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!; let bTy := args[1]!; let x := args[3]!; let f := args[4]!; let g := args[5]!
    let eTyRaw ← match motiveResultType args[2]! with | some t => pure t | none => inferType e
    let eTyP ← peelAbbrev eTyRaw
    if eTyP.isAppOfArity `Aeneas.Std.Result 1 then
      let gTy := eTyP.appArg!
      let uA ← levelOfType aTy; let uB ← levelOfType bTy; let uG ← levelOfType gTy
      let qElem := (← reduceBoolTree expectedQ).getAppArgs.back!
      let (q1, nt1) ← predFor ctx.predP aTy
      let (q2, nt2) ← predFor ctx.predP bTy
      let pfX ← if nt1 || nt2 then
          pr.proveVal ctx x (mkApp4 (.const ``SumOK [uA, uB]) aTy bTy q1 q2)
        else
          pure (mkAppN (.const ``Sum.casesOn [Level.zero, uA, uB])
            #[aTy, bTy, Expr.lam `s (mkApp2 (.const ``Sum [uA, uB]) aTy bTy) (mkAppN (.const ``SumOK [uA, uB]) #[aTy, bTy, q1, q2, .bvar 0]) .default,
              x, Expr.lam `_ aTy (.const ``True.intro []) .default, Expr.lam `_ bTy (.const ``True.intro []) .default])
      let pfF ← withLocalDeclD `a aTy fun a =>
        withLocalDeclD `ha (q1.beta #[a]) fun ha => do
          mkLambdaFVars #[a, ha] (← pr.proveVal (if nt1 then ctx.withHyp a ha else ctx) (f.beta #[a]) expectedQ)
      let pfG ← withLocalDeclD `b bTy fun b =>
        withLocalDeclD `hb (q2.beta #[b]) fun hb => do
          mkLambdaFVars #[b, hb] (← pr.proveVal (if nt2 then ctx.withHyp b hb else ctx) (g.beta #[b]) expectedQ)
      return mkAppN (.const ``ResultOK.sum_casesOn [uA, uB, uG]) #[aTy, bTy, gTy, q1, q2, qElem, x, f, g, pfX, pfF, pfG]
  if e.isAppOfArity ``Option.casesOn 5 then
    let args := e.getAppArgs
    let aTy := args[0]!; let x := args[2]!; let fnB := args[3]!; let fsB := args[4]!
    if !(← isArcOptionScrut ctx x) then
      let eTyRaw ← match motiveResultType args[1]! with | some t => pure t | none => inferType e
      let eTyP ← peelAbbrev eTyRaw
      if eTyP.isAppOfArity `Aeneas.Std.Result 1 then
        let gTy := eTyP.appArg!
        let uA ← levelOfType aTy; let uG ← levelOfType gTy
        let qElem := (← reduceBoolTree expectedQ).getAppArgs.back!
        let (q1, nt1) ← predFor ctx.predP aTy
        let pfX ← if nt1 then pr.proveVal ctx x (mkApp2 (.const ``OptionOK [uA]) aTy q1)
          else pure (mkTrivialOptionOK aTy x uA q1)
        let pfN ← pr.proveVal ctx fnB expectedQ
        let pfS ← withLocalDeclD `a aTy fun a =>
          withLocalDeclD `ha (q1.beta #[a]) fun ha => do
            mkLambdaFVars #[a, ha] (← pr.proveVal (if nt1 then ctx.withHyp a ha else ctx) (fsB.beta #[a]) expectedQ)
        return mkAppN (.const ``ResultOK.option_casesOn [uA, uG]) #[aTy, gTy, q1, qElem, x, fnB, fsB, pfX, pfN, pfS]
  if e.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := e.getAppArgs
    let aTy := args[0]!; let eTy := args[1]!; let x := args[3]!; let f := args[4]!; let g := args[5]!
    let eTyRaw ← match motiveResultType args[2]! with | some t => pure t | none => inferType e
    let eTyP ← peelAbbrev eTyRaw
    if eTyP.isAppOfArity `Aeneas.Std.Result 1 then
      let gTy := eTyP.appArg!
      let uA ← levelOfType aTy; let uE ← levelOfType eTy; let uG ← levelOfType gTy
      let qElem := (← reduceBoolTree expectedQ).getAppArgs.back!
      let (q1, nt1) ← predFor ctx.predP aTy
      let (q2, nt2) ← predFor ctx.predP eTy
      let pfX ← if nt1 || nt2 then pr.proveVal ctx x (mkApp4 (.const ``CoreResultOK [uA, uE]) aTy eTy q1 q2)
        else pure (mkTrivialCoreResultOK aTy eTy x uA uE q1 q2)
      let pfF ← withLocalDeclD `a aTy fun a =>
        withLocalDeclD `ha (q1.beta #[a]) fun ha => do
          mkLambdaFVars #[a, ha] (← pr.proveVal (if nt1 then ctx.withHyp a ha else ctx) (f.beta #[a]) expectedQ)
      let pfG ← withLocalDeclD `err eTy fun err =>
        withLocalDeclD `he (q2.beta #[err]) fun he => do
          mkLambdaFVars #[err, he] (← pr.proveVal (if nt2 then ctx.withHyp err he else ctx) (g.beta #[err]) expectedQ)
      return mkAppN (.const ``ResultOK.coreResult_casesOn [uA, uE, uG]) #[aTy, eTy, gTy, q1, q2, qElem, x, f, g, pfX, pfF, pfG]
  if let some pf ← tryStdlibVal pr ctx e expectedQ then return pf
  if let some pf ← tryCasesOnGeneric pr ctx e (fun ctxB body => pr.proveVal ctxB body expectedQ)
      (fun expr => pure (expectedQ.beta #[expr])) then return pf
  if let .const c _ := e.getAppFn then
    if (← getEnv).isConstructor c then
      if let some pf ← proveValCtor pr ctx c e qW goalTy then return pf
  if qW.isAppOfArity ``ProdOK 4 then
    let q1 ← whnfR qW.getAppArgs[2]!; let q2 ← whnfR qW.getAppArgs[3]!
    if isTrivialPred q1 && isTrivialPred q2 then
      return mkApp4 (.const ``And.intro []) (.const ``True []) (.const ``True []) (.const ``True.intro []) (.const ``True.intro [])
  if e.isAppOfArity ``Lean.Order.fix 4 then
    let fixUs := e.getAppFn.constLevels!
    let args := e.getAppArgs
    let aTy := args[0]!; let instCCPO := args[1]!; let fStep := args[2]!; let hmono := args[3]!
    let hadm ← buildAdmissible expectedQ instCCPO
    let hstep ← withLocalDeclD `f aTy fun f =>
      withLocalDeclD `hf (expectedQ.beta #[f]) fun hf => do
        mkLambdaFVars #[f, hf] (← pr.proveVal (ctx.withHyp f hf) (fStep.beta #[f]) expectedQ)
    return mkAppN (.const ``Lean.Order.fix_induct fixUs) #[aTy, instCCPO, fStep, hmono, expectedQ, hadm, hstep]
  let overApp? : Option (Expr × Array Expr) :=
    if e.isApp && !e.getAppFn.isConst then
      some (e.getAppFn, e.getAppArgs)
    else if (e.getAppFn.isConstOf ``Prod.fst || e.getAppFn.isConstOf ``Prod.snd) && e.getAppArgs.size > 3 then
      some (mkAppN e.getAppFn e.getAppArgs[:3], e.getAppArgs[3:].toArray)
    else
      none
  if let some (fn, args) := overApp? then
    if args.size == 1 then
      let argW ← reduceCtorProj (← whnfR args[0]!)
      for (target, pf) in ctx.extra do
        if ← isDefEq target fn then
          if argW.isAppOfArity ``Option.some 2 then
            let y := argW.appArg!
            let (qY, _) ← predFor ctx.predP (← inferType y)
            let appPf := mkApp2 pf y (← pr.proveVal ctx y qY)
            if ← isDefEq (← inferType appPf) goalTy then return appPf
    let fnTy ← inferType fn
    let (qFn, ntFn) ← predFor ctx.predP fnTy
    if ntFn && qFn.isAppOfArity ``FunOK 4 then
      let mut curPf ← pr.proveVal ctx fn qFn
      let mut curTy := qFn.beta #[fn]
      let mut curFn := fn
      let mut ok := true
      for arg in args do
        let curTyW ← reduceBoolTree curTy
        if curTyW.isAppOfArity ``FunOK 5 then
          let qDom := curTyW.getAppArgs[2]!
          let qCod := curTyW.getAppArgs[3]!
          let pfArg ← pr.proveVal ctx arg qDom
          curPf := mkApp2 curPf arg pfArg
          curFn := mkApp curFn arg
          curTy := qCod.beta #[curFn]
        else
          ok := false
          break
      if ok then
        if let some found ← findInAnd curPf curTy goalTy then return found
  if let .const c us := e.getAppFn then
    if let some (.defnInfo d) := (← getEnv).find? c then
      let args := e.getAppArgs
      if (`Kernel).isPrefixOf c then
        if !(← shouldInlinePolyKernel d args.size) then
          let thmNm ← pr.ensurePure c
          return ← applyPureThm pr ctx thmNm us args expectedQ
      if args.size >= d.type.getNumHeadForalls then
        let e' := (d.value.instantiateLevelParams d.levelParams us).beta args
        if e' != e then return ← pr.proveVal ctx e' expectedQ
  if qW.isAppOfArity ``FunOK 4 && (e.getAppFn.isConst || e.isLambda) then
    let dom := qW.getAppArgs[0]!; let qDom := qW.getAppArgs[2]!; let qCod := qW.getAppArgs[3]!
    return ← withLocalDeclD `x dom fun x =>
      withLocalDeclD `hx (qDom.beta #[x]) fun hx => do
        mkLambdaFVars #[x, hx] (← pr.proveVal (ctx.withHyp x hx) (mkApp e x).headBeta qCod)
  let hypInfo ← match e with
    | .fvar id =>
      match ctx.hyps.get? id with
      | some hx => pure m!"\n  hypTy: {← ppExpr (← inferType hx)}"
      | none => pure m!"\n  hypTy: <none>"
    | _ => pure m!""
  throwError "DerivePagesRel.proveVal: cannot prove\n  goal: {← ppExpr goalTy}\n  expr: {← ppExpr e}\n  exprTy: {← ppExpr (← inferType e)}{hypInfo}"

def proveReadArg (pr : Provers) (ctx : RelCtx) (k a : Expr) : MetaM Expr := do
  let k := k.consumeMData
  if k.isAppOfArity `Leap.Statement.PureSite.pagesGet 1 ||
     k.isAppOfArity `Leap.Statement.PureSite.pagesTrim 1 then
    let aTy ← peelAbbrev (← inferType a)
    let fstE ← reduceCtorProj (mkApp3 (.const ``Prod.fst [0, 0]) aTy.appFn!.appArg! aTy.appArg! a)
    let (q, _) ← predFor ctx.predP aTy.appFn!.appArg!
    return ← pr.proveVal ctx fstE q
  if k.isAppOfArity `Leap.Statement.PureSite.pagesShare 1 ||
     k.isAppOfArity `Leap.Statement.PureSite.pagesRenewed 1 ||
     k.isAppOfArity `Leap.Statement.PureSite.pagesBytes 1 ||
     k.isAppOfArity `Leap.Statement.PureSite.pagesIsShared 1 then
    let (q, _) ← predFor ctx.predP (← inferType a)
    return ← pr.proveVal ctx a q
  if k.isAppOfArity `Leap.Statement.PureSite.arcGetMut 1 then
    let elemTy := mkApp (.const `Leap.Statement.PureArcKind.Val []) k.appArg!
    let (q, nt) ← predFor ctx.predP elemTy
    if nt then return ← pr.proveVal ctx a q
    return .const ``True.intro []
  if k.isConstOf `Leap.Statement.PureSite.checkersRun then
    let aTy ← peelAbbrev (← inferType a)
    let sndE ← reduceCtorProj (mkApp3 (.const ``Prod.snd [0, 0]) aTy.appFn!.appArg! aTy.appArg! a)
    return ← pr.proveVal ctx sndE (mkApp (.const ``WorkOK []) ctx.predP)
  if k.isAppOfArity `Leap.Statement.PureSite.catchWorker 1 then
    let aTy ← peelAbbrev (← inferType a)
    let fstE ← reduceCtorProj (mkApp3 (.const ``Prod.fst [0, 0]) aTy.appFn!.appArg! aTy.appArg! a)
    let (q, _) ← predFor ctx.predP aTy.appFn!.appArg!
    return ← pr.proveVal ctx fstE q
  return .const ``True.intro []

def proveReadReply (pr : Provers) (ctx : RelCtx) (k a expectedQ pfA : Expr) : MetaM Expr := do
  let replyTy := mkApp (.const `Leap.Statement.PureSite.Reply []) k
  withLocalDeclD `v replyTy fun v =>
    withLocalDeclD `hv (mkApp3 ctx.rCoarse k a v) fun hv => do
      if isTrivialPred expectedQ then
        mkLambdaFVars #[v, hv] (.const ``True.intro [])
      else if k.isAppOfArity `Leap.Statement.PureSite.arcGetMut 1 then
        let elemTy := mkApp (.const `Leap.Statement.PureArcKind.Val []) k.appArg!
        let (qElem, _) ← predFor ctx.predP elemTy
        mkLambdaFVars #[v, hv] (mkAppN (.const ``ArcReplyOK.ret_ok []) #[elemTy, qElem, a, v, pfA, hv])
      else if k.isConstOf `Leap.Statement.PureSite.handleWait then
        mkLambdaFVars #[v, hv] (mkApp4 (.const ``R_coarse.handleWait_prodOK []) ctx.predP a v hv)
      else if k.isAppOfArity `Leap.Statement.PureSite.catchWorker 1 then
        let ck := k.appArg!.consumeMData
        let lemNm :=
          if ck.isConstOf `Leap.Statement.CatchKind.workerCursor then ``R_coarse.catchWorker_workerCursor_prodOK
          else if ck.isConstOf `Leap.Statement.CatchKind.workerShared then ``R_coarse.catchWorker_workerShared_prodOK
          else ``R_coarse.catchWorker_recheck_prodOK
        mkLambdaFVars #[v, hv] (mkApp4 (.const lemNm []) ctx.predP a v hv)
      else
        let goalV := expectedQ.beta #[v]
        if let some found ← findInAnd hv (← inferType hv) goalV then
          mkLambdaFVars #[v, hv] found
        else
          mkLambdaFVars #[v, hv] (← pr.proveVal (ctx.withHyp v hv) v expectedQ)

def proveBodyStep (pr : Provers) (ctx : RelCtx) (b : Expr) (expectedQ : Expr) : MetaM Expr := do
  let b := b.consumeMData
  if let some pf ← tryApplyCachedAlt pr ctx b then return pf
  if b.isApp && b.getAppFn.isLambda then
    return ← pr.proveBody ctx b.headBeta expectedQ
  if let .letE n ty val body _ := b then
    if ← isArcProj ctx val then
      return ← pr.proveBody ctx (body.instantiate1 val) expectedQ
    let (qVal, ntVal) ← predFor ctx.predP ty
    let pfVal ← if ntVal then pr.proveVal ctx val qVal else pure (.const ``True.intro [])
    return ← withLetDecl n ty val fun x => do
      if ntVal then
        withLetDecl `hx (qVal.beta #[x]) pfVal fun hx => do
          let ctx' ← trackLetArc (ctx.withHyp x hx) x val
          mkLetFVars #[x, hx] (← pr.proveBody ctx' (body.instantiate1 x) expectedQ)
      else
        mkLetFVars #[x] (← pr.proveBody ctx (body.instantiate1 x) expectedQ)
  if let .const c us := b.getAppFn then
    if isMatcherOrSparse (← getEnv) c then
      if let some (.defnInfo d) := (← getEnv).find? c then
        let qTy ← whnfR (← inferType expectedQ)
        let retTy := qTy.bindingDomain!
        return ← unfoldMatcherWithAlts ctx c us d b.getAppArgs
          (fun app => mkApp6 (.const ``Body.RelOK []) (.const `Leap.Host.Twin.signature []) retTy ctx.aCoarse ctx.rCoarse expectedQ app)
          (fun c' body => pr.proveBody c' body expectedQ)
  if b.isAppOfArity `Leap.Host.Occurrence.Body.lift 3 then
    let args := b.getAppArgs
    let sig := args[0]!; let aTy := args[1]!; let r := args[2]!
    let pfR ← if isTrivialPred expectedQ then pure (mkApp2 (.const ``ResultOK.trivial [0]) aTy r)
      else pr.proveVal ctx r (mkApp2 (.const ``ResultOK [0]) aTy expectedQ)
    return mkAppN (.const ``Body.RelOK.lift []) #[sig, aTy, ctx.aCoarse, ctx.rCoarse, expectedQ, r, pfR]
  if b.isAppOfArity `Leap.Host.Occurrence.Body.read 3 then
    let args := b.getAppArgs
    let sig := args[0]!; let k := args[1]!; let a := args[2]!
    let pfA ← proveReadArg pr ctx k a
    let pfR ← proveReadReply pr ctx k a expectedQ pfA
    return mkAppN (.const ``Body.RelOK.read []) #[sig, ctx.aCoarse, ctx.rCoarse, k, a, expectedQ, pfA, pfR]
  if b.isAppOfArity `Leap.Host.Occurrence.Body.bind 5 then
    let args := b.getAppArgs
    let sig := args[0]!; let aTy := args[1]!; let bTy := args[2]!; let b1 := args[3]!; let b2 := args[4]!
    let (q1, nt1) ← predFor ctx.predP aTy
    let pf1 ← pr.proveBody ctx b1 q1
    let pf2 ← withLocalDeclD `v aTy fun v =>
      withLocalDeclD `hv (q1.beta #[v]) fun hv => do
        mkLambdaFVars #[v, hv] (← pr.proveBody (if nt1 then ctx.withHyp v hv else ctx) (b2.beta #[v]) expectedQ)
    return mkAppN (.const ``Body.RelOK.bind []) #[sig, aTy, bTy, ctx.aCoarse, ctx.rCoarse, q1, expectedQ, b1, b2, pf1, pf2]
  if b.isAppOfArity ``dite 5 then
    let args := b.getAppArgs
    let bTy := args[0]!; let prop := args[1]!; let dec := args[2]!; let tBr := args[3]!; let eBr := args[4]!
    let sig := bTy.getAppArgs[0]!; let aTy := bTy.getAppArgs[1]!
    let pfT ← withLocalDeclD `hc prop fun hc => do mkLambdaFVars #[hc] (← pr.proveBody ctx (tBr.beta #[hc]) expectedQ)
    let pfE ← withLocalDeclD `hc (mkNot prop) fun hc => do mkLambdaFVars #[hc] (← pr.proveBody ctx (eBr.beta #[hc]) expectedQ)
    return mkAppN (.const ``Body.RelOK.dite []) #[sig, aTy, ctx.aCoarse, ctx.rCoarse, expectedQ, prop, dec, tBr, eBr, pfT, pfE]
  if b.isAppOfArity ``ite 5 then
    let args := b.getAppArgs
    let bTy := args[0]!; let prop := args[1]!; let dec := args[2]!; let tBr := args[3]!; let eBr := args[4]!
    let sig := bTy.getAppArgs[0]!; let aTy := bTy.getAppArgs[1]!
    let pfT ← withLocalDeclD `hc prop fun hc => do mkLambdaFVars #[hc] (← pr.proveBody ctx tBr expectedQ)
    let pfE ← withLocalDeclD `hc (mkNot prop) fun hc => do mkLambdaFVars #[hc] (← pr.proveBody ctx eBr expectedQ)
    return mkAppN (.const ``Body.RelOK.ite []) #[sig, aTy, ctx.aCoarse, ctx.rCoarse, expectedQ, prop, dec, tBr, eBr, pfT, pfE]
  if b.isAppOfArity `Leap.Host.Occurrence.Body.mutual 7 then
    let args := b.getAppArgs
    let sig := args[0]!; let idxTy := args[1]!; let inFam := args[2]!; let outFam := args[3]!
    let members := args[4]!; let i0 := args[5]!; let x0 := args[6]!
    if idxTy.isConstOf ``Unit then
      let inTy := inFam.beta #[.const ``Unit.unit []]
      let outTy := outFam.beta #[.const ``Unit.unit []]
      let (qIn, ntIn) ← predFor ctx.predP inTy
      let (qOut, _) ← predFor ctx.predP outTy
      let inOK := Expr.lam `_ idxTy qIn .default
      let outOK := Expr.lam `_ idxTy qOut .default
      let mctx : MutCtx := { idxTy, inFam, outFam, inOK, outOK }
      let pfMembers ← withLocalDeclD `i idxTy fun i =>
        withLocalDeclD `x (mkApp inFam i) fun x =>
          withLocalDeclD `hx (mkApp2 inOK i x) fun hx => do
            let ctxM := { ctx with mutCtx := some mctx }
            let ctxM := if ntIn then ctxM.withHyp x hx else ctxM
            mkLambdaFVars #[i, x, hx] (← pr.proveMBody ctxM (mkApp2 members i x) (mkApp outOK i))
      let pfX0 ← if ntIn then pr.proveVal ctx x0 (mkApp inOK i0) else pure (.const ``True.intro [])
      return mkAppN (.const ``Body.RelOK.block [])
        #[sig, idxTy, inFam, outFam, ctx.aCoarse, ctx.rCoarse, inOK, outOK, members, pfMembers, i0, x0, pfX0]
    else if let .const memNm _ := members.getAppFn then
      let (inOKNm, outOKNm, memThmNm) ← pr.ensureMembers memNm
      let inOK := mkApp (.const inOKNm []) ctx.predP
      let outOK := mkApp (.const outOKNm []) ctx.predP
      let pfMembers := mkApp (.const memThmNm []) ctx.predP
      let pfX0 ← pr.proveVal ctx x0 (mkApp inOK i0)
      return mkAppN (.const ``Body.RelOK.block [])
        #[sig, idxTy, inFam, outFam, ctx.aCoarse, ctx.rCoarse, inOK, outOK, members, pfMembers, i0, x0, pfX0]
  if b.isAppOfArity ``Sum.casesOn 6 then
    let args := b.getAppArgs
    let aTy := args[0]!; let bTy := args[1]!; let x := args[3]!; let f := args[4]!; let g := args[5]!
    let bTyP ← match motiveResultType args[2]! with | some t => pure t | none => inferType b
    let sig := bTyP.getAppArgs[0]!; let gTy := bTyP.getAppArgs[1]!
    let (q1, nt1) ← predFor ctx.predP aTy
    let (q2, nt2) ← predFor ctx.predP bTy
    let pfX ← if nt1 || nt2 then
        pr.proveVal ctx x (mkApp4 (.const ``SumOK [0, 0]) aTy bTy q1 q2)
      else
        pure (mkAppN (.const ``Sum.casesOn [0, 0, 0])
          #[aTy, bTy, Expr.lam `s (mkApp2 (.const ``Sum [0, 0]) aTy bTy) (mkAppN (.const ``SumOK [0, 0]) #[aTy, bTy, q1, q2, .bvar 0]) .default,
            x, Expr.lam `_ aTy (.const ``True.intro []) .default, Expr.lam `_ bTy (.const ``True.intro []) .default])
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (q1.beta #[a]) fun ha => do
        mkLambdaFVars #[a, ha] (← pr.proveBody (if nt1 then ctx.withHyp a ha else ctx) (f.beta #[a]) expectedQ)
    let pfG ← withLocalDeclD `b bTy fun b =>
      withLocalDeclD `hb (q2.beta #[b]) fun hb => do
        mkLambdaFVars #[b, hb] (← pr.proveBody (if nt2 then ctx.withHyp b hb else ctx) (g.beta #[b]) expectedQ)
    return mkAppN (.const ``Body.RelOK.sum_casesOn []) #[sig, aTy, bTy, gTy, ctx.aCoarse, ctx.rCoarse, q1, q2, expectedQ, x, f, g, pfX, pfF, pfG]
  if b.isAppOfArity ``Option.casesOn 5 then
    let args := b.getAppArgs
    let aTy := args[0]!; let x := args[2]!; let fnB := args[3]!; let fsB := args[4]!
    if !(← isArcOptionScrut ctx x) then
      let bTyP ← match motiveResultType args[1]! with | some t => pure t | none => inferType b
      let sig := bTyP.getAppArgs[0]!; let gTy := bTyP.getAppArgs[1]!
      let (q1, nt1) ← predFor ctx.predP aTy
      let pfX ← if nt1 then pr.proveVal ctx x (mkApp2 (.const ``OptionOK [0]) aTy q1)
        else pure (mkTrivialOptionOK aTy x 0 q1)
      let pfN ← pr.proveBody ctx fnB expectedQ
      let pfS ← withLocalDeclD `a aTy fun a =>
        withLocalDeclD `ha (q1.beta #[a]) fun ha => do
          mkLambdaFVars #[a, ha] (← pr.proveBody (if nt1 then ctx.withHyp a ha else ctx) (fsB.beta #[a]) expectedQ)
      return mkAppN (.const ``Body.RelOK.option_casesOn []) #[sig, aTy, gTy, ctx.aCoarse, ctx.rCoarse, q1, expectedQ, x, fnB, fsB, pfX, pfN, pfS]
  if b.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := b.getAppArgs
    let aTy := args[0]!; let eTy := args[1]!; let x := args[3]!; let f := args[4]!; let g := args[5]!
    let bTyP ← match motiveResultType args[2]! with | some t => pure t | none => inferType b
    let sig := bTyP.getAppArgs[0]!; let gTy := bTyP.getAppArgs[1]!
    let (q1, nt1) ← predFor ctx.predP aTy
    let (q2, nt2) ← predFor ctx.predP eTy
    let pfX ← if nt1 || nt2 then pr.proveVal ctx x (mkApp4 (.const ``CoreResultOK [0, 0]) aTy eTy q1 q2)
      else pure (mkTrivialCoreResultOK aTy eTy x 0 0 q1 q2)
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (q1.beta #[a]) fun ha => do
        mkLambdaFVars #[a, ha] (← pr.proveBody (if nt1 then ctx.withHyp a ha else ctx) (f.beta #[a]) expectedQ)
    let pfG ← withLocalDeclD `err eTy fun err =>
      withLocalDeclD `he (q2.beta #[err]) fun he => do
        mkLambdaFVars #[err, he] (← pr.proveBody (if nt2 then ctx.withHyp err he else ctx) (g.beta #[err]) expectedQ)
    return mkAppN (.const ``Body.RelOK.coreResult_casesOn []) #[sig, aTy, eTy, gTy, ctx.aCoarse, ctx.rCoarse, q1, q2, expectedQ, x, f, g, pfX, pfF, pfG]
  if let some pf ← tryCasesOnGeneric pr ctx b
      (fun ctxB body => pr.proveBody ctxB body expectedQ)
      (fun expr => do
        let qTy ← whnfR (← inferType expectedQ)
        let retTy := qTy.bindingDomain!
        return mkApp6 (.const ``Body.RelOK []) (.const `Leap.Host.Twin.signature []) retTy ctx.aCoarse ctx.rCoarse expectedQ expr) then
    return pf
  if let .const c _ := b.getAppFn then
    if (`Leap.Host.Twin.Body).isPrefixOf c then
      let thmNm ← pr.ensureBody c
      return ← applyBodyThm pr ctx thmNm b.getAppArgs expectedQ
  throwError "DerivePagesRel.proveBody: cannot prove body\n  {← ppExpr b}"

def proveMBodyStep (pr : Provers) (ctx : RelCtx) (m : Expr) (expectedQ : Expr) : MetaM Expr := do
  let some mctx := ctx.mutCtx | throwError "proveMBody outside mutual context"
  let m := m.consumeMData
  if let some pf ← tryApplyCachedAlt pr ctx m then return pf
  if m.isApp && m.getAppFn.isLambda then
    return ← pr.proveMBody ctx m.headBeta expectedQ
  if let .letE n ty val body _ := m then
    if ← isArcProj ctx val then
      return ← pr.proveMBody ctx (body.instantiate1 val) expectedQ
    let (qVal, ntVal) ← predFor ctx.predP ty
    let pfVal ← if ntVal then pr.proveVal ctx val qVal else pure (.const ``True.intro [])
    return ← withLetDecl n ty val fun x => do
      if ntVal then
        withLetDecl `hx (qVal.beta #[x]) pfVal fun hx => do
          let ctx' ← trackLetArc (ctx.withHyp x hx) x val
          mkLetFVars #[x, hx] (← pr.proveMBody ctx' (body.instantiate1 x) expectedQ)
      else
        mkLetFVars #[x] (← pr.proveMBody ctx (body.instantiate1 x) expectedQ)
  if let .const c us := m.getAppFn then
    if isMatcherOrSparse (← getEnv) c then
      if let some (.defnInfo d) := (← getEnv).find? c then
        let qTy ← whnfR (← inferType expectedQ)
        let retTy := qTy.bindingDomain!
        return ← unfoldMatcherWithAlts ctx c us d m.getAppArgs
          (fun app => mkAppN (.const ``MBody.RelOK [])
            #[.const `Leap.Host.Twin.signature [], mctx.idxTy, mctx.inFam, mctx.outFam, retTy,
              ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, expectedQ, app])
          (fun c' body => pr.proveMBody c' body expectedQ)
  if m.isAppOfArity `Leap.Host.Occurrence.MBody.ofBody 6 then
    let args := m.getAppArgs
    let sig := args[0]!; let aTy := args[4]!; let b := args[5]!
    let pfB ← pr.proveBody ctx b expectedQ
    return mkAppN (.const ``MBody.RelOK.ofBody [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, expectedQ, b, pfB]
  if m.isAppOfArity `Leap.Host.Occurrence.MBody.lift 6 then
    let args := m.getAppArgs
    let sig := args[0]!; let aTy := args[4]!; let r := args[5]!
    let pfR ← if isTrivialPred expectedQ then pure (mkApp2 (.const ``ResultOK.trivial [0]) aTy r)
      else pr.proveVal ctx r (mkApp2 (.const ``ResultOK [0]) aTy expectedQ)
    return mkAppN (.const ``MBody.RelOK.lift [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, expectedQ, r, pfR]
  if m.isAppOfArity `Leap.Host.Occurrence.MBody.read 6 then
    let args := m.getAppArgs
    let sig := args[0]!; let k := args[4]!; let a := args[5]!
    let pfA ← proveReadArg pr ctx k a
    let pfR ← proveReadReply pr ctx k a expectedQ pfA
    return mkAppN (.const ``MBody.RelOK.read [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, k, a, expectedQ, pfA, pfR]
  if m.isAppOfArity `Leap.Host.Occurrence.MBody.call 6 then
    let args := m.getAppArgs
    let sig := args[0]!; let j := args[4]!; let a := args[5]!
    let pfA ← pr.proveVal ctx a (mkApp mctx.inOK j)
    return mkAppN (.const ``MBody.RelOK.call [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, j, a, pfA]
  if m.isAppOfArity `Leap.Host.Occurrence.MBody.bind 8 then
    let args := m.getAppArgs
    let sig := args[0]!; let aTy := args[4]!; let bTy := args[5]!; let m1 := args[6]!; let m2 := args[7]!
    let (q1, nt1) ← predFor ctx.predP aTy
    let pf1 ← pr.proveMBody ctx m1 q1
    let pf2 ← withLocalDeclD `v aTy fun v =>
      withLocalDeclD `hv (q1.beta #[v]) fun hv => do
        mkLambdaFVars #[v, hv] (← pr.proveMBody (if nt1 then ctx.withHyp v hv else ctx) (m2.beta #[v]) expectedQ)
    return mkAppN (.const ``MBody.RelOK.bind [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, bTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, q1, expectedQ, m1, m2, pf1, pf2]
  if m.isAppOfArity ``dite 5 then
    let args := m.getAppArgs
    let mTy := args[0]!; let prop := args[1]!; let dec := args[2]!; let tBr := args[3]!; let eBr := args[4]!
    let sig := mTy.getAppArgs[0]!; let aTy := mTy.getAppArgs[4]!
    let pfT ← withLocalDeclD `hc prop fun hc => do mkLambdaFVars #[hc] (← pr.proveMBody ctx (tBr.beta #[hc]) expectedQ)
    let pfE ← withLocalDeclD `hc (mkNot prop) fun hc => do mkLambdaFVars #[hc] (← pr.proveMBody ctx (eBr.beta #[hc]) expectedQ)
    return mkAppN (.const ``MBody.RelOK.dite [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, expectedQ, prop, dec, tBr, eBr, pfT, pfE]
  if m.isAppOfArity ``ite 5 then
    let args := m.getAppArgs
    let mTy := args[0]!; let prop := args[1]!; let dec := args[2]!; let tBr := args[3]!; let eBr := args[4]!
    let sig := mTy.getAppArgs[0]!; let aTy := mTy.getAppArgs[4]!
    let pfT ← withLocalDeclD `hc prop fun hc => do mkLambdaFVars #[hc] (← pr.proveMBody ctx tBr expectedQ)
    let pfE ← withLocalDeclD `hc (mkNot prop) fun hc => do mkLambdaFVars #[hc] (← pr.proveMBody ctx eBr expectedQ)
    return mkAppN (.const ``MBody.RelOK.ite [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, expectedQ, prop, dec, tBr, eBr, pfT, pfE]
  if m.isAppOfArity ``Sum.casesOn 6 then
    let args := m.getAppArgs
    let aTy := args[0]!; let bTy := args[1]!; let x := args[3]!; let f := args[4]!; let g := args[5]!
    let mTyP ← match motiveResultType args[2]! with | some t => pure t | none => inferType m
    let sig := mTyP.getAppArgs[0]!; let gTy := mTyP.getAppArgs[4]!
    let (q1, nt1) ← predFor ctx.predP aTy
    let (q2, nt2) ← predFor ctx.predP bTy
    let pfX ← if nt1 || nt2 then
        pr.proveVal ctx x (mkApp4 (.const ``SumOK [0, 0]) aTy bTy q1 q2)
      else
        pure (mkAppN (.const ``Sum.casesOn [0, 0, 0])
          #[aTy, bTy, Expr.lam `s (mkApp2 (.const ``Sum [0, 0]) aTy bTy) (mkAppN (.const ``SumOK [0, 0]) #[aTy, bTy, q1, q2, .bvar 0]) .default,
            x, Expr.lam `_ aTy (.const ``True.intro []) .default, Expr.lam `_ bTy (.const ``True.intro []) .default])
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (q1.beta #[a]) fun ha => do
        mkLambdaFVars #[a, ha] (← pr.proveMBody (if nt1 then ctx.withHyp a ha else ctx) (f.beta #[a]) expectedQ)
    let pfG ← withLocalDeclD `b bTy fun b =>
      withLocalDeclD `hb (q2.beta #[b]) fun hb => do
        mkLambdaFVars #[b, hb] (← pr.proveMBody (if nt2 then ctx.withHyp b hb else ctx) (g.beta #[b]) expectedQ)
    return mkAppN (.const ``MBody.RelOK.sum_casesOn [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, bTy, gTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, q1, q2, expectedQ, x, f, g, pfX, pfF, pfG]
  if m.isAppOfArity ``Option.casesOn 5 then
    let args := m.getAppArgs
    let aTy := args[0]!; let x := args[2]!; let fnB := args[3]!; let fsB := args[4]!
    if !(← isArcOptionScrut ctx x) then
      let mTyP ← match motiveResultType args[1]! with | some t => pure t | none => inferType m
      let sig := mTyP.getAppArgs[0]!; let gTy := mTyP.getAppArgs[4]!
      let (q1, nt1) ← predFor ctx.predP aTy
      let pfX ← if nt1 then pr.proveVal ctx x (mkApp2 (.const ``OptionOK [0]) aTy q1)
        else pure (mkTrivialOptionOK aTy x 0 q1)
      let pfN ← pr.proveMBody ctx fnB expectedQ
      let pfS ← withLocalDeclD `a aTy fun a =>
        withLocalDeclD `ha (q1.beta #[a]) fun ha => do
          mkLambdaFVars #[a, ha] (← pr.proveMBody (if nt1 then ctx.withHyp a ha else ctx) (fsB.beta #[a]) expectedQ)
      return mkAppN (.const ``MBody.RelOK.option_casesOn [])
        #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, gTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, q1, expectedQ, x, fnB, fsB, pfX, pfN, pfS]
  if m.isAppOfArity `Aeneas.Std.core.result.Result.casesOn 6 then
    let args := m.getAppArgs
    let aTy := args[0]!; let eTy := args[1]!; let x := args[3]!; let f := args[4]!; let g := args[5]!
    let mTyP ← match motiveResultType args[2]! with | some t => pure t | none => inferType m
    let sig := mTyP.getAppArgs[0]!; let gTy := mTyP.getAppArgs[4]!
    let (q1, nt1) ← predFor ctx.predP aTy
    let (q2, nt2) ← predFor ctx.predP eTy
    let pfX ← if nt1 || nt2 then pr.proveVal ctx x (mkApp4 (.const ``CoreResultOK [0, 0]) aTy eTy q1 q2)
      else pure (mkTrivialCoreResultOK aTy eTy x 0 0 q1 q2)
    let pfF ← withLocalDeclD `a aTy fun a =>
      withLocalDeclD `ha (q1.beta #[a]) fun ha => do
        mkLambdaFVars #[a, ha] (← pr.proveMBody (if nt1 then ctx.withHyp a ha else ctx) (f.beta #[a]) expectedQ)
    let pfG ← withLocalDeclD `err eTy fun err =>
      withLocalDeclD `he (q2.beta #[err]) fun he => do
        mkLambdaFVars #[err, he] (← pr.proveMBody (if nt2 then ctx.withHyp err he else ctx) (g.beta #[err]) expectedQ)
    return mkAppN (.const ``MBody.RelOK.coreResult_casesOn [])
      #[sig, mctx.idxTy, mctx.inFam, mctx.outFam, aTy, eTy, gTy, ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, q1, q2, expectedQ, x, f, g, pfX, pfF, pfG]
  if let some pf ← tryCasesOnGeneric pr ctx m
      (fun ctxB body => pr.proveMBody ctxB body expectedQ)
      (fun expr => do
        let qTy ← whnfR (← inferType expectedQ)
        let retTy := qTy.bindingDomain!
        return mkAppN (.const ``MBody.RelOK [])
          #[.const `Leap.Host.Twin.signature [], mctx.idxTy, mctx.inFam, mctx.outFam, retTy,
            ctx.aCoarse, ctx.rCoarse, mctx.inOK, mctx.outOK, expectedQ, expr]) then
    return pf
  throwError "DerivePagesRel.proveMBody: cannot prove MBody\n  {← ppExpr m}"

def ensureBodyStep (pr : Provers) (fn : Name) : MetaM Name := do
  let thmNm := bodyRelName fn
  let env ← getEnv
  if env.contains thmNm then return thmNm
  let some (.defnInfo d) := env.find? fn | throwError "ensureBodyDerived: unknown {fn}"
  let (thmType, thmVal) ← withLocalDeclD `P (.const ``PagesPred []) fun P => do
    let ctx0 := RelCtx.mkInit P
    lambdaTelescope d.value fun params bodyExpr => do
      let rec go (idx : Nat) (ctx : RelCtx) (binders : Array Expr) : MetaM (Expr × Expr) := do
        if idx < params.size then
          let x := params[idx]!
          let (qX, ntX) ← predFor P (← inferType x)
          if ntX then
            withLocalDeclD `hx (qX.beta #[x]) fun hx =>
              go (idx + 1) (ctx.withHyp x hx) (binders.push x |>.push hx)
          else
            go (idx + 1) ctx (binders.push x)
        else
          let bodyTy ← inferType bodyExpr
          let sig := bodyTy.getAppArgs[0]!; let retTy := bodyTy.getAppArgs[1]!
          let (qRet, ntRet) ← predFor P retTy
          let fnApp := mkAppN (.const fn []) params
          let goal := mkApp6 (.const ``Body.RelOK []) sig retTy ctx.aCoarse ctx.rCoarse qRet fnApp
          let pf ← if !ntRet then
            if let some (rnm, sitesVal) := hasTrivialReadsThm (← getEnv) fn then
              let pTriv := Expr.lam `s (.const `Leap.Statement.PureSite [])
                (← mkEq (mkApp (.const ``trivialArgSite []) (.bvar 0)) (.const ``true [])) .default
              let hAll ← buildAllPTrivial sitesVal
              let hrw := mkAppN (mkApp2 (.const rnm []) pTriv hAll) params
              pure (mkAppN (.const ``Body.RelOK.of_readsWithin []) #[retTy, fnApp, P, hrw])
            else
              pr.proveBody ctx bodyExpr qRet
          else
            pr.proveBody ctx bodyExpr qRet
          return (← mkForallFVars binders goal, ← mkLambdaFVars binders pf)
      go 0 ctx0 #[P]
  addDecl (Declaration.thmDecl ⟨⟨thmNm, [], thmType⟩, thmVal, [thmNm]⟩)
  return thmNm

def ensurePureStep (pr : Provers) (fn : Name) : MetaM Name := do
  let thmNm := pureRelName fn
  let env ← getEnv
  if env.contains thmNm then return thmNm
  let some (.defnInfo d) := env.find? fn | throwError "ensurePureDerived: unknown {fn}"
  let (thmType, thmVal) ← withLocalDeclD `P (.const ``PagesPred []) fun P => do
    let ctx0 := RelCtx.mkInit P
    lambdaTelescope d.value fun params bodyExpr => do
      let rec go (idx : Nat) (ctx : RelCtx) (binders : Array Expr) : MetaM (Expr × Expr) := do
        if idx < params.size then
          let x := params[idx]!
          let xTy ← inferType x
          let xSort ← whnf (← inferType xTy)
          if xSort == .sort .one then
            let (qX, ntX) ← predFor P xTy
            if ntX then
              withLocalDeclD `hx (qX.beta #[x]) fun hx =>
                go (idx + 1) (ctx.withHyp x hx) (binders.push x |>.push hx)
            else
              go (idx + 1) ctx (binders.push x)
          else
            go (idx + 1) ctx (binders.push x)
        else
          let (qRet, _) ← predFor P (← inferType bodyExpr)
          let fnApp := mkAppN (.const fn (d.levelParams.map Level.param)) params
          let goal := qRet.beta #[fnApp]
          let pf ← pr.proveVal ctx bodyExpr qRet
          return (← mkForallFVars binders goal, ← mkLambdaFVars binders pf)
      go 0 ctx0 #[P]
  addDecl (Declaration.thmDecl ⟨⟨thmNm, d.levelParams, thmType⟩, thmVal, [thmNm]⟩)
  return thmNm

def extractMemberArms (memNm : Name) : MetaM (Array Expr) := do
  let some (.defnInfo dMem) := (← getEnv).find? memNm | throwError "missing {memNm}"
  let mut arms : Array Expr := #[]
  let mut curMem := dMem.value.consumeMData
  while curMem.isAppOfArity ``Fin.cases 4 do
    arms := arms.push curMem.getAppArgs[2]!
    curMem := curMem.getAppArgs[3]!.consumeMData
  return arms

def ensureMemberFamDefs (memNm : Name) : MetaM (Name × Name) := do
  let inOKNm := memberInOKName memNm
  let outOKNm := memberOutOKName memNm
  let basePrefix := memNm.getPrefix
  let inNm := basePrefix ++ `In
  let outNm := basePrefix ++ `Out
  let env ← getEnv
  let some (.defnInfo dIn) := env.find? inNm | throwError "missing {inNm}"
  let some (.defnInfo dOut) := env.find? outNm | throwError "missing {outNm}"
  let mkFamDef (famNm defNm : Name) (dFam : DefinitionVal) : MetaM Unit := do
    if (← getEnv).contains defNm then return
    let (defTy, defVal) ← withLocalDeclD `P (.const ``PagesPred []) fun P => do
      lambdaTelescope dFam.value fun iVars tree => do
        let iVar := iVars[0]!
        let predTree ← buildBalancedPredFamily P iVar tree
        let ty ← mkForallFVars #[P, iVar] (← mkArrow (mkApp (.const famNm []) iVar) (.sort .zero))
        let val ← mkLambdaFVars #[P, iVar] predTree
        return (ty, val)
    withExporting <| addDecl (Declaration.defnDecl ⟨⟨defNm, [], defTy⟩, defVal, .abbrev, .safe, [defNm]⟩)
  mkFamDef inNm inOKNm dIn
  mkFamDef outNm outOKNm dOut
  return (inOKNm, outOKNm)

def ensureMemberArm (pr : Provers) (memNm : Name) (arms : Array Expr) (k : Nat) : MetaM Name := do
  let armNm := memberArmRelName memNm k
  if (← getEnv).contains armNm then return armNm
  let (inOKNm, outOKNm) ← ensureMemberFamDefs memNm
  let basePrefix := memNm.getPrefix
  let inNm := basePrefix ++ `In
  let outNm := basePrefix ++ `Out
  let m := arms.size
  let finTy := mkApp (.const ``Fin []) (mkNatLit m)
  let armFn := arms[k]!
  let armBody ← match armFn with
    | .const cn _ =>
      match (← getEnv).find? cn with
      | some (.defnInfo da) => pure da.value
      | _ => pure armFn
    | _ => pure armFn
  let (armTy, armVal) ← withLocalDeclD `P (.const ``PagesPred []) fun P => do
    let ctx0 := RelCtx.mkInit P
    let inOK := mkApp (.const inOKNm []) P
    let outOK := mkApp (.const outOKNm []) P
    let mctx : MutCtx := { idxTy := finTy, inFam := .const inNm [], outFam := .const outNm [], inOK, outOK }
    let kLit ← mkAppM ``Fin.mk #[mkNatLit k, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit k, mkNatLit m])]
    let inTyK := mkApp (.const inNm []) kLit
    let outTyK := mkApp (.const outNm []) kLit
    let inOKK ← reduceBoolTree (mkApp inOK kLit)
    let outOKK ← reduceBoolTree (mkApp outOK kLit)
    withLocalDeclD `x inTyK fun x =>
      withLocalDeclD `hx (inOKK.beta #[x]) fun hx => do
        let ctxM := ({ ctx0 with mutCtx := some mctx }).withHyp x hx
        let pf ← pr.proveMBody ctxM (armBody.beta #[x]) outOKK
        let goal := mkAppN (.const ``MBody.RelOK [])
          #[.const `Leap.Statement.pureSignature [], finTy, .const inNm [], .const outNm [],
            outTyK, ctx0.aCoarse, ctx0.rCoarse, inOK, outOK, mkApp outOK kLit, mkApp armFn x]
        return (← mkForallFVars #[P, x, hx] goal, ← mkLambdaFVars #[P, x, hx] pf)
  addDecl (Declaration.thmDecl ⟨⟨armNm, [], armTy⟩, armVal, [armNm]⟩)
  return armNm

def ensureMembersStep (pr : Provers) (memNm : Name) : MetaM (Name × Name × Name) := do
  let inOKNm := memberInOKName memNm
  let outOKNm := memberOutOKName memNm
  let thmNm := membersRelName memNm
  if (← getEnv).contains thmNm then return (inOKNm, outOKNm, thmNm)
  let _ ← ensureMemberFamDefs memNm
  let basePrefix := memNm.getPrefix
  let inNm := basePrefix ++ `In
  let outNm := basePrefix ++ `Out
  let arms ← extractMemberArms memNm
  let m := arms.size
  let finTy := mkApp (.const ``Fin []) (mkNatLit m)
  let mut armThms : Array Name := #[]
  for k in [:m] do
    armThms := armThms.push (← ensureMemberArm pr memNm arms k)
  let (memTy, memVal) ← withLocalDeclD `P (.const ``PagesPred []) fun P => do
    let ctx0 := RelCtx.mkInit P
    let inOK := mkApp (.const inOKNm []) P
    let outOK := mkApp (.const outOKNm []) P
    let mot ← withLocalDeclD `i finTy fun i => do
      let body ← withLocalDeclD `x (mkApp (.const inNm []) i) fun x =>
        withLocalDeclD `hx (mkApp2 inOK i x) fun hx => do
          let goal := mkAppN (.const ``MBody.RelOK [])
            #[.const `Leap.Statement.pureSignature [], finTy, .const inNm [], .const outNm [],
              mkApp (.const outNm []) i, ctx0.aCoarse, ctx0.rCoarse, inOK, outOK,
              mkApp outOK i, mkApp2 (.const memNm []) i x]
          mkForallFVars #[x, hx] goal
      mkLambdaFVars #[i] body
    withLocalDeclD `i finTy fun i => do
      let iVal := Expr.proj ``Fin 0 i
      let goalI := mot.beta #[i]
      let rec buildTree : Nat → Nat → Nat → Expr → Expr → MetaM Expr
        | 0, lo, _, hlo, hhi => do
          let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit lo, mkNatLit m])
          let kLit := mkApp3 (.const ``Fin.mk []) (mkNatLit m) (mkNatLit lo) hk
          let heq := mkAppN (.const ``fin_eq_of_bounds []) #[mkNatLit m, mkNatLit lo, hk, i, hlo, hhi]
          let hsymm := mkApp4 (.const ``Eq.symm [Level.one]) finTy i kLit heq
          let leaf := mkApp (.const armThms[lo]! []) P
          return mkApp6 (.const ``Eq.ndrec [Level.zero, Level.one]) finTy kLit mot leaf i hsymm
        | fuel + 1, lo, hi, hlo, hhi => do
          if lo + 1 >= hi then
            buildTree 0 lo hi hlo hhi
          else
            let mid := (lo + hi) / 2
            let midLit := mkNatLit mid
            let prop := mkAppN (.const ``LT.lt [Level.zero]) #[.const ``Nat [], .const ``instLTNat [], iVal, midLit]
            let dec := mkApp2 (.const ``Nat.decLt []) iVal midLit
            let leftPf ← withLocalDeclD `hc prop fun hc => do
              mkLambdaFVars #[hc] (← buildTree fuel lo mid hlo hc)
            let rightPf ← withLocalDeclD `hc (mkNot prop) fun hc => do
              let hlo' := mkApp3 (.const ``Nat.le_of_not_lt []) iVal midLit hc
              mkLambdaFVars #[hc] (← buildTree fuel mid hi hlo' hhi)
            return mkAppN (.const ``Decidable.byCases [Level.zero]) #[prop, goalI, dec, leftPf, rightPf]
      let fullPf ←
        if m == 0 then
          pure (mkApp2 (.const ``Fin.elim0 [0]) goalI i)
        else
          let hlo0 := mkApp (.const ``Nat.zero_le []) iVal
          let hhi0 := mkApp2 (.const ``Fin.isLt []) (mkNatLit m) i
          buildTree 20 0 m hlo0 hhi0
      return (← mkForallFVars #[P, i] goalI, ← mkLambdaFVars #[P, i] fullPf)
  addDecl (Declaration.thmDecl ⟨⟨thmNm, [], memTy⟩, memVal, [thmNm]⟩)
  return (inOKNm, outOKNm, thmNm)

/-! ### 6. Tie the recursion knot and bottom-up dependency batching -/

inductive RelTask where
  | body (fn : Name)
  | memberFam (memNm : Name)
  | memberArm (memNm : Name) (idx : Nat) (arms : Array Expr)
  | members (memNm : Name)

def collectExprBodies (e : Expr) : Array Name :=
  let consts := e.getUsedConstants
  consts.filter fun c => (`Leap.Host.Twin.Body).isPrefixOf c

structure CollectState where
  visited : NameSet := {}
  tasks : Array RelTask := #[]
  totalPending : Nat := 0

def isBodyDefType (ty : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ _ b _ => go b
    | .letE _ _ _ b _ => go b
    | .mdata _ b => go b
    | e => e.isAppOf `Leap.Host.Occurrence.Body
  go ty

partial def visitPending (env : Environment) (derived : NameSet) (c : Name) : StateT CollectState MetaM Unit := do
  if (← get).visited.contains c then return
  modify fun st => { st with visited := st.visited.insert c }
  let present (n : Name) : Bool := derived.contains n || env.contains n
  if c.toString.endsWith ".members" then
    if present (membersRelName c) then return
    if !present (memberOutOKName c) then
      modify fun st => { st with tasks := st.tasks.push (.memberFam c), totalPending := st.totalPending + 1 }
    let arms ← extractMemberArms c
    for k in [:arms.size] do
      let armNm := memberArmRelName c k
      if !present armNm then
        let armExpr := match arms[k]! with
          | .const cn _ => match env.find? cn with | some (.defnInfo da) => da.value | _ => arms[k]!
          | other => other
        for dep in collectExprBodies armExpr do
          visitPending env derived dep
        modify fun st => { st with tasks := st.tasks.push (.memberArm c k arms), totalPending := st.totalPending + 1 }
    modify fun st => { st with tasks := st.tasks.push (.members c), totalPending := st.totalPending + 1 }
    return
  if present (bodyRelName c) then return
  let some (.defnInfo d) := env.find? c | return
  if !isBodyDefType d.type then return
  let skipCallees ←
    if (hasTrivialReadsThm env c).isSome then
      withLocalDeclD `P (.const ``PagesPred []) fun P =>
        forallTelescope d.type fun _ ret => do
          if ret.isAppOfArity `Leap.Host.Occurrence.Body 2 then
            let (_, nt) ← predFor P ret.appArg!
            return !nt
          return false
    else
      pure false
  if !skipCallees then
    for dep in collectExprBodies d.value do
      visitPending env derived dep
  modify fun st => { st with tasks := st.tasks.push (.body c), totalPending := st.totalPending + 1 }

def collectPendingTasksWith (env : Environment) (derived : NameSet) (root : Name) : MetaM (Array RelTask × Nat) := do
  let (_, st) ← (visitPending env derived root).run {}
  return (st.tasks, st.totalPending)

def collectPendingTasks (root : Name) : MetaM (Array RelTask × Nat) := do
  collectPendingTasksWith (← getEnv) {} root

def RelTask.declName : RelTask → Name
  | .body c => bodyRelName c
  | .memberFam c => memberOutOKName c
  | .memberArm c k _ => memberArmRelName c k
  | .members c => membersRelName c

partial def mkStrictProvers (_ : Unit) : Provers :=
  { proveVal := fun ctx e q => proveValStep (mkStrictProvers ()) ctx e q
    proveBody := fun ctx b q => proveBodyStep (mkStrictProvers ()) ctx b q
    proveMBody := fun ctx m q => proveMBodyStep (mkStrictProvers ()) ctx m q
    ensureBody := fun fn => do
      let nm := bodyRelName fn
      unless (← getEnv).contains nm do
        throwError "derive_pages_rel: missing derived body theorem {nm}; emit its derive_pages_rel_body command before this one"
      return nm
    ensurePure := fun fn => ensurePureStep (mkStrictProvers ()) fn
    ensureMembers := fun fn => do
      let env ← getEnv
      let inOK := memberInOKName fn
      let outOK := memberOutOKName fn
      let nm := membersRelName fn
      unless env.contains inOK do
        throwError "derive_pages_rel: missing family setup declaration {inOK}"
      unless env.contains outOK do
        throwError "derive_pages_rel: missing family setup declaration {outOK}"
      unless env.contains nm do
        throwError "derive_pages_rel: missing derived members theorem {nm}; emit its derive_pages_rel_members command before this one"
      return (inOK, outOK, nm) }

elab "derive_pages_rel_body " fn:ident : command => liftTermElabM do
  let fnNm ← resolveGlobalConstNoOverload fn
  let thmNm := bodyRelName fnNm
  if (← getEnv).contains thmNm then
    throwError "derive_pages_rel_body: {thmNm} is already derived"
  let _ ← ensureBodyStep (mkStrictProvers ()) fnNm
  logInfo m!"derived {thmNm}"

elab "derive_pages_rel_member_setup " memNm:ident : command => liftTermElabM do
  let mem ← resolveGlobalConstNoOverload memNm
  let inNm := memberInOKName mem
  let outNm := memberOutOKName mem
  let env ← getEnv
  if env.contains inNm || env.contains outNm then
    throwError "derive_pages_rel_member_setup: {inNm} or {outNm} is already derived"
  let _ ← ensureMemberFamDefs mem
  logInfo m!"derived {inNm} {outNm}"

elab "derive_pages_rel_member_arm " memNm:ident idx:num : command => liftTermElabM do
  let mem ← resolveGlobalConstNoOverload memNm
  let k := idx.getNat
  let armNm := memberArmRelName mem k
  let env ← getEnv
  if env.contains armNm then
    throwError "derive_pages_rel_member_arm: {armNm} is already derived"
  unless env.contains (memberInOKName mem) && env.contains (memberOutOKName mem) do
    throwError "derive_pages_rel_member_arm: missing family setup declarations for {mem}"
  let arms ← extractMemberArms mem
  unless k < arms.size do
    throwError "derive_pages_rel_member_arm: arm index {k} out of range for {mem} ({arms.size} arms)"
  let _ ← ensureMemberArm (mkStrictProvers ()) mem arms k
  logInfo m!"derived {armNm}"

elab "derive_pages_rel_members " memNm:ident : command => liftTermElabM do
  let mem ← resolveGlobalConstNoOverload memNm
  let thmNm := membersRelName mem
  let env ← getEnv
  if env.contains thmNm then
    throwError "derive_pages_rel_members: {thmNm} is already derived"
  unless env.contains (memberInOKName mem) && env.contains (memberOutOKName mem) do
    throwError "derive_pages_rel_members: missing family setup declarations for {mem}"
  let arms ← extractMemberArms mem
  for k in [:arms.size] do
    let armNm := memberArmRelName mem k
    unless env.contains armNm do
      throwError "derive_pages_rel_members: missing derived arm theorem {armNm}"
  let _ ← ensureMembersStep (mkStrictProvers ()) mem
  logInfo m!"derived {thmNm}"

elab "derive_pages_rel " fn:ident : command => liftTermElabM do
  let fnNm ← resolveGlobalConstNoOverload fn
  let thmNm := bodyRelName fnNm
  if (← getEnv).contains thmNm then
    throwError "derive_pages_rel: {thmNm} is already derived"
  let (tasks, _) ← collectPendingTasks fnNm
  let mut missing? : Option Name := none
  for t in tasks do
    let nm? := match t with
      | .body c => if c == fnNm then none else some (bodyRelName c)
      | .memberFam c => some (memberOutOKName c)
      | .memberArm c k _ => some (memberArmRelName c k)
      | .members c => some (membersRelName c)
    if missing?.isNone then missing? := nm?
  if let some nm := missing? then
    throwError "derive_pages_rel {fnNm}: missing derived declaration {nm} before root"
  if tasks.size != 1 then
    throwError "derive_pages_rel {fnNm}: expected only the root task, found {tasks.size} pending tasks"
  let _ ← ensureBodyStep (mkStrictProvers ()) fnNm
  logInfo m!"derived {thmNm}"

elab "check_pages_rel_roots " roots:(ppSpace ident)* : command => liftTermElabM do
  for r in roots do
    let nm ← resolveGlobalConstNoOverload r
    let thmNm := bodyRelName nm
    unless (← getEnv).contains thmNm do
      throwError "check_pages_rel_roots: missing derived root theorem {thmNm}"
  logInfo m!"checked {roots.size} PagesRel roots"

/-- Unfold `Leap.Host.Generated.Body.*` on the LHS of an equality so `Body.bind`/`Body.mutual`
align at the head before checking definitional equality. -/
elab "gen_body_rfl" : tactic => do
  let g ← Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← g.getType
    let some (_, lhs, rhs) := ty.eq? | throwError "gen_body_rfl: expected equality goal"
    let unfoldGen (e : Expr) : MetaM Expr :=
      Core.transform e (pre := fun sub => do
        let fn := sub.getAppFn
        if let .const n lvls := fn then
          if n.toString.startsWith "Leap.Host.Generated.Body." then
            if let some (.defnInfo di) := (← getEnv).find? n then
              return .visit ((di.value.instantiateLevelParams di.levelParams lvls).beta sub.getAppArgs)
        return .continue)
    let lhs' ← unfoldGen lhs
    let ok ← isDefEq lhs' rhs
    if !ok then
      throwError "gen_body_rfl: sides are not definitionally equal"
    g.assign (← mkEqRefl rhs)

end Leap.Host.DerivePagesRel
