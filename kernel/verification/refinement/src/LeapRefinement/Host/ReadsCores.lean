module

public import LeapRefinement.Host.ReadsWithin
public meta import Lean
public meta import LeapRefinement.Host.DeriveBodies

/-!
# Proved per-core read-site tables

`derive_reads_within I M` declares, for each core `Leap.Host.I.Body.c` (`I` = `Generated` or `Twin`) declared by
module `M`:
- `Leap.Host.I.Reads.c.sites : List σ.Site` (the deduplicated ground sites reachable from `c`, marked `.abbrev`);
- `Leap.Host.I.Reads.c : ∀ {P : σ.Site → Prop}, AllP P sites → ∀ args, (Body.c args).ReadsWithin P`.

Mutual blocks prove each member's local `MBody.ReadsWithin` and their combined `members` family once over the union of
the block's sites, and each function in the block reuses `members` in one step.

`reads_within` closes a goal `Body.ReadsWithin P B` over any entry body, closure, or derived core using the generated
tables.
-/

public meta section

open Lean Meta Elab Command Leap.Host.Occurrence

namespace Leap.Host.ReadsCores

def bodyNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Body
def readsNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Reads

def readsName (inst core : Name) : Name :=
  readsNs inst ++ core.replacePrefix (bodyNs inst) .anonymous

def sitesName (inst core : Name) : Name :=
  readsName inst core ++ `sites

def isCore (inst n : Name) : Bool := (bodyNs inst).isPrefixOf n

def isAnyCore (n : Name) : Bool := isCore `Generated n || isCore `Twin n

def coreInst? (n : Name) : Option Name :=
  if isCore `Generated n then some `Generated
  else if isCore `Twin n then some `Twin
  else none

/-- The combinators `proveReads` dispatches on; anything else at the head of a body is unfolded. -/
def shapes : List Name :=
  [``Body.bind, ``Body.lift, ``Body.read, ``Body.mutual, ``Body.mk, ``dite,
   ``MBody.bind, ``MBody.ofBody, ``MBody.lift, ``MBody.read, ``MBody.call]

def isShape (e : Expr) : MetaM Bool := do
  let some c := e.getAppFn.constName? | return true
  let env ← getEnv
  return shapes.contains c || isCasesOnRecursor env c || (env.find? c matches some (.recInfo _)) || isAnyCore c

/-- Unfold the head of a body to one of the dispatched shapes, leaving cores named. -/
def norm (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if ← isShape e then return e
  whnfHeadPred e fun e => return !(← isShape e)

/-- One layer of a core's definition, normalized. -/
def unfoldCore (e : Expr) : MetaM (Option Expr) := do
  let some e' ← unfoldDefinition? e | return none
  return some (← norm e')

def applyConst (g : MVarId) (c : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels c)

/-- The major premise of a `casesOn` or recursor application. -/
def casesMajor? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let env ← getEnv
  if let some (.recInfo r) := env.find? c then return e.getArg? r.getMajorIdx
  unless isCasesOnRecursor env c do return none
  let .inductInfo ind ← getConstInfo c.getPrefix | return none
  return e.getArg? (ind.numParams + 1 + ind.numIndices)

/-- Extract the elements of a concrete `List α` expression. -/
partial def decodeListExpr (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let e := e.headBeta
    if e.isAppOfArity ``List.nil 1 then return acc
    if e.isAppOfArity ``List.cons 3 then
      go (e.getArg! 2) (acc.push (e.getArg! 1))
    else
      throwError "expected a concrete list literal, got {e}"
  go e #[]

/-- Build a concrete `List siteTy` expression from its elements. -/
def encodeListExpr (siteTy : Expr) (xs : Array Expr) : MetaM Expr := do
  let nil := mkApp (mkConst ``List.nil [Level.zero]) siteTy
  let cons := mkApp (mkConst ``List.cons [Level.zero]) siteTy
  return xs.foldr (fun x acc => mkApp2 cons x acc) nil

/-- Read the site list declared at `nm` (must be a concrete `List` definition). -/
def readSiteList (nm : Name) : MetaM (Array Expr) := do
  let some info := (← getEnv).find? nm | throwError "missing site list {nm}"
  let some val := info.value? | throwError "site list {nm} has no value"
  decodeListExpr val

/-- Deduplicate and deterministically sort a collection of ground `Site` expressions. -/
def sortUniqueSites (xs : Array Expr) : MetaM (Array Expr) := do
  let mut seen : Std.HashSet Expr := {}
  let mut pairs : Array (String × Expr) := #[]
  for x in xs do
    let x ← instantiateMVars x
    if !seen.contains x then
      seen := seen.insert x
      pairs := pairs.push (toString (← ppExpr x), x)
  let sorted := pairs.qsort (fun a b => a.1 < b.1)
  return sorted.map (·.2)

/-- Collect all ground sites directly read by `val` or transitively read by already-declared `inst` cores it calls. -/
def collectSites (inst : Name) (selfNames : Std.HashSet Name) (val : Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  let accRef ← IO.mkRef (#[] : Array Expr)
  let seenCallee ← IO.mkRef ({} : Std.HashSet Name)
  val.forEach fun e => do
    if e.isAppOfArity ``Body.read 3 then
      let k := e.getArg! 1
      if k.hasLooseBVars || k.hasFVar then throwError "non-ground Body.read site: {k}"
      accRef.modify (·.push k)
    else if e.isAppOfArity ``MBody.read 6 then
      let k := e.getArg! 4
      if k.hasLooseBVars || k.hasFVar then throwError "non-ground MBody.read site: {k}"
      accRef.modify (·.push k)
    else if let .const n _ := e then
      if isCore inst n && !selfNames.contains n then
        if !(← seenCallee.get).contains n then
          seenCallee.modify (·.insert n)
          let sn := sitesName inst n
          if env.contains sn then
            for s in ← readSiteList sn do
              accRef.modify (·.push s)
  sortUniqueSites (← accRef.get)

/-- Unpack `h : AllP P sites` into O(m) chained `let` bindings so each `s ∈ sites` has an O(1) proof of `P s`. -/
partial def withUnpackedAllP (P h : Expr) (siteTy : Expr) (sites : Array Expr)
    (k : Std.HashMap Expr Expr → MetaM Expr) : MetaM Expr := do
  let rec go (i : Nat) (curH : Expr) (map : Std.HashMap Expr Expr) : MetaM Expr := do
    if hlt : i < sites.size then
      let s := sites[i]
      let tailList ← encodeListExpr siteTy (sites.extract (i + 1) sites.size)
      let pExpr := mkAppN (mkConst ``AllP.head) #[siteTy, P, s, tailList, curH]
      let map := map.insert s pExpr
      if i + 1 < sites.size then
        let tailTy := mkAppN (mkConst ``AllP) #[siteTy, P, tailList]
        let tailVal := mkAppN (mkConst ``AllP.tail) #[siteTy, P, s, tailList, curH]
        withLetDecl (.mkSimple s!"hr_{i}") tailTy tailVal fun nextH => do
          mkLetFVars #[nextH] (← go (i + 1) nextH map)
      else
        go (i + 1) curH map
    else
      k map
  go 0 h {}

/-- Pack `AllP P childSites` in O(r) from `siteMap`. -/
def packAllP (siteTy P : Expr) (siteMap : Std.HashMap Expr Expr) (childSites : Array Expr) : MetaM Expr := do
  let mut acc := mkApp2 (mkConst ``AllP.nil) siteTy P
  let mut tailList := mkApp (mkConst ``List.nil [Level.zero]) siteTy
  let consList := mkApp (mkConst ``List.cons [Level.zero]) siteTy
  for s in childSites.reverse do
    let ps ← match siteMap[s]? with
      | some p => pure p
      | none =>
        let mut found : Option Expr := none
        for (k, p) in siteMap.toList do
          if ← isDefEq k s then found := some p; break
        match found with
        | some p => pure p
        | none => throwError "site {s} missing from parent site list"
    acc := mkAppN (mkConst ``AllP.cons) #[siteTy, P, s, tailList, ps, acc]
    tailList := mkApp2 consList s tailList
  return acc

/-- Lookup `P s` in `siteMap`, falling back to definitional equality. -/
def lookupSiteProof (siteMap : Std.HashMap Expr Expr) (s : Expr) : MetaM Expr := do
  if let some p := siteMap[s]? then return p
  for (k, p) in siteMap.toList do
    if ← isDefEq k s then return p
  throwError "site {s} missing from parent site list"

/-- Replace the body argument (last argument) of `Body.ReadsWithin` / `MBody.ReadsWithin`. -/
def setBody (g : MVarId) (B : Expr) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  if ty.appArg! == B then return g
  g.change (mkApp ty.appFn! B) (checkDefEq := false)

/-- Discharge a ground site property `P s` (for `reads_within`): splits `∧`, introduces `∀`, tries `rfl` and
contradiction (`noConfusion` on distinct `Site` constructors). -/
partial def proveSiteProp (g : MVarId) : MetaM Unit := g.withContext do
  let (_, g) ← g.intros
  let ty ← whnf (← instantiateMVars (← g.getType))
  if ty.isForall then
    let (_, g) ← (← g.replaceTargetDefEq ty).intros
    return ← proveSiteProp g
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return
  if ty.isAppOfArity ``And 2 then
    for sub in ← applyConst g ``And.intro do proveSiteProp sub
    return
  if (← observing? g.refl).isSome then return
  if (← observing? g.contradiction).isSome then return
  -- Try `cases` or `injection` on any `Eq` hypothesis where outer or nested constructors differ.
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← whnf (← instantiateMVars decl.type)
    if dty.isAppOfArity ``Eq 3 then
      if (← observing? do
          let subs ← g.cases decl.fvarId
          unless subs.isEmpty do throwError "not contradictory").isSome then
        return
      if (← observing? do
          match ← Meta.injection g decl.fvarId with
          | .solved => return
          | .subgoal g' _ _ => proveSiteProp g').isSome then
        return
  throwError "reads_within: site property failed: {ty}"

/-- Discharge `AllP P sites` element by element using `proveSiteProp`. -/
partial def proveAllP (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← whnf (← instantiateMVars (← g.getType))
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return
  if ty.isAppOfArity ``And 2 then
    let [h1, h2] ← applyConst g ``And.intro | throwError "unexpected And.intro split"
    proveSiteProp h1
    proveAllP h2
    return
  throwError "reads_within: expected AllP conjunction, got {ty}"

mutual

/-- Prove `Body.ReadsWithin P B` or `MBody.ReadsWithin P M`. When `siteMap?` is `some map`, uses `map` (generation
mode); when `none`, discharges `P s` / `AllP P sites` directly with `proveSiteProp` (`reads_within` tactic mode). -/
partial def prove (inst? : Option Name) (P : Expr) (siteMap? : Option (Std.HashMap Expr Expr))
    (g : MVarId) : MetaM Unit := do
  let (_, g) ← g.intros
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOf ``Body.ReadsWithin then proveBody inst? P siteMap? g
  else if ty.isAppOf ``MBody.ReadsWithin then proveMember inst? P siteMap? g
  else throwError "not a ReadsWithin goal: {ty}"

partial def proveCases (inst? : Option Name) (P : Expr) (siteMap? : Option (Std.HashMap Expr Expr))
    (g : MVarId) (d : Expr) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let body := ty.appArg!
  let head := body.getAppFn
  let args := body.getAppArgs
  if let .const c usC := head then
    let env ← getEnv
    if isCasesOnRecursor env c then
      let .inductInfo ind ← getConstInfo c.getPrefix | unreachable!
      let majorIdx := ind.numParams + 1
      if ind.numIndices == 0 && args.size == majorIdx + 1 + ind.ctors.length then
        let us := if usC.length > ind.levelParams.length then usC.tail! else usC
        let params := args.extract 0 ind.numParams
        let dType := mkAppN (mkConst ind.name us) params
        let motive := mkLambda `x .default dType (mkApp ty.appFn! (mkAppN head (args.set! majorIdx (.bvar 0))))
        let alts := args.extract (majorIdx + 1) args.size
        let mut subProofs := #[]
        for (ctor, alt) in ind.ctors.zip alts.toList do
          let ctorTy := (← getConstInfo ctor).instantiateTypeLevelParams us
          let subProof ← forallTelescope (← instantiateForall ctorTy params) fun fields _ => do
            let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! (mkAppN alt fields).headBeta)
            prove inst? P siteMap? m.mvarId!
            mkLambdaFVars fields (← instantiateMVars m)
          subProofs := subProofs.push subProof
        let levels := if (← getConstInfo c).levelParams.length > us.length then Level.zero :: us else us
        g.assign (mkAppN (mkConst c levels) (params ++ #[motive, d] ++ subProofs))
        return
  let (fv, g) ← if d.isFVar then pure (d.fvarId!, g) else do
    let (fvs, g) ← g.generalize #[{ expr := d }]
    pure (fvs[0]!, g)
  for sub in ← g.cases fv do prove inst? P siteMap? sub.mvarId

partial def proveBody (inst? : Option Name) (P : Expr) (siteMap? : Option (Std.HashMap Expr Expr))
    (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let B ← norm ty.appArg!
  let g ← setBody g B
  let tyArgs := ty.getAppArgs
  let σ := tyArgs[0]!
  let α := tyArgs[1]!
  let some c := B.getAppFn.constName? | throwError "no ReadsWithin rule for {B}"
  if let some inst := coreInst? c then
    if (← getEnv).contains (readsName inst c) then
      let childSites ← readSiteList (sitesName inst c)
      match siteMap? with
      | some siteMap =>
        let siteTy := (← whnf (← inferType P)).bindingDomain!
        let hChild ← packAllP siteTy P siteMap childSites
        g.assign (mkAppN (mkConst (readsName inst c)) (#[P, hChild] ++ B.getAppArgs))
        return
      | none =>
        let gs ← g.apply (mkApp (mkConst (readsName inst c)) P)
        for sub in gs do proveAllP sub
        return
    let some B' ← unfoldCore B | throwError "cannot unfold {B}"
    return ← proveBody inst? P siteMap? (← setBody g B')
  if c == ``Body.lift && B.getAppNumArgs == 3 then
    g.assign (mkAppN (mkConst ``Body.ReadsWithin.lift) #[σ, α, P, B.getArg! 2])
  else if c == ``Body.read && B.getAppNumArgs == 3 then
    let k := B.getArg! 1
    let a := B.getArg! 2
    let pk ← match siteMap? with
      | some siteMap => lookupSiteProof siteMap k
      | none => do
        let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp P k)
        proveSiteProp sub.mvarId!
        instantiateMVars sub
    g.assign (mkAppN (mkConst ``Body.ReadsWithin.read) #[σ, P, k, pk, a])
  else if c == ``Body.mk then
    if (← observing? (do let [] ← applyConst g ``Body.ReadsWithin.done_const | throwError "")).isSome then return
    if let some sub ← observing? (do
        let [sub] ← applyConst g ``Body.ReadsWithin.bool_read | throwError ""
        return sub) then
      match siteMap? with
      | some siteMap =>
        let ty ← instantiateMVars (← sub.getType)
        let pk ← lookupSiteProof siteMap ty.appArg!
        sub.assign pk
      | none => proveSiteProp sub
      return
    throwError "unsupported Body.mk: {B}"
  else if c == ``Body.bind && B.getAppNumArgs == 5 then
    let a1 := B.getArg! 1
    let a2 := B.getArg! 2
    let b1 := B.getArg! 3
    let b2 := B.getArg! 4
    let sub1 ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Body.ReadsWithin) #[σ, a1, P, b1])
    let bn := if b2.isLambda then b2.bindingName! else `v
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall bn .default a1 (mkAppN (mkConst ``Body.ReadsWithin) #[σ, a2, P, mkApp b2 (.bvar 0)]))
    g.assign (mkAppN (mkConst ``Body.ReadsWithin.bind) #[σ, a1, a2, P, b1, b2, sub1, sub2])
    proveBody inst? P siteMap? sub1.mvarId!
    prove inst? P siteMap? sub2.mvarId!
  else if c == ``dite && B.getAppNumArgs == 5 then
    let cond := B.getArg! 1
    let dec := B.getArg! 2
    let t := B.getArg! 3
    let e := B.getArg! 4
    let sub1 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default cond (mkAppN (mkConst ``Body.ReadsWithin) #[σ, α, P, mkApp t (.bvar 0)]))
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default (mkNot cond) (mkAppN (mkConst ``Body.ReadsWithin) #[σ, α, P, mkApp e (.bvar 0)]))
    g.assign (mkAppN (mkConst ``Body.ReadsWithin.dite) #[σ, α, P, cond, dec, t, e, sub1, sub2])
    prove inst? P siteMap? sub1.mvarId!
    prove inst? P siteMap? sub2.mvarId!
  else if c == ``Body.mutual && B.getAppNumArgs == 7 then
    let I := B.getArg! 1
    let In := B.getArg! 2
    let Out := B.getArg! 3
    let M := B.getArg! 4
    let i₀ := B.getArg! 5
    let x₀ := B.getArg! 6
    if let some m := M.constName? then
      if let some inst := coreInst? m then
        if (← getEnv).contains (readsName inst m) then
          let childSites ← readSiteList (sitesName inst m)
          match siteMap? with
          | some siteMap =>
            let siteTy := (← whnf (← inferType P)).bindingDomain!
            let hChild ← packAllP siteTy P siteMap childSites
            g.assign (mkAppN (mkConst ``Body.ReadsWithin.block)
              #[σ, I, In, Out, P, M, mkApp2 (mkConst (readsName inst m)) P hChild, i₀, x₀])
            return
          | none =>
            let gs ← g.apply (← mkAppM ``Body.ReadsWithin.block #[mkApp (mkConst (readsName inst m)) P])
            for sub in gs do proveAllP sub
            return
    let hTy := mkForall `i .default I
      (mkForall `x .default (mkApp In (.bvar 0))
        (mkAppN (mkConst ``MBody.ReadsWithin) #[σ, I, In, Out, mkApp Out (.bvar 1), P, mkApp2 M (.bvar 1) (.bvar 0)]))
    let sub ← mkFreshExprSyntheticOpaqueMVar hTy
    g.assign (mkAppN (mkConst ``Body.ReadsWithin.block) #[σ, I, In, Out, P, M, sub, i₀, x₀])
    proveMembers inst? P siteMap? sub.mvarId!
  else if let some d ← casesMajor? B then
    proveCases inst? P siteMap? g d
  else throwError "no ReadsWithin rule for {B}"

partial def proveMembers (inst? : Option Name) (P : Expr) (siteMap? : Option (Std.HashMap Expr Expr))
    (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let .forallE n dom body bi := ty | throwError "not a family of members: {ty}"
  let dom ← whnf dom
  if dom.isConstOf ``Unit || dom.isConstOf ``PUnit then
    let u := if dom.isConstOf ``PUnit then dom.constLevels!.head! else Level.one
    let motive := Expr.lam n dom body bi
    let sub ← mkFreshExprSyntheticOpaqueMVar (body.instantiate1 (mkConst ``PUnit.unit [u])).headBeta
    prove inst? P siteMap? sub.mvarId!
    g.assign (Expr.lam n dom (mkAppN (mkConst ``PUnit.casesOn [Level.zero, u]) #[motive, .bvar 0, ← instantiateMVars sub]) bi)
  else throwError "unexpected mutual block domain {dom} (expected named members theorem)"

partial def proveMember (inst? : Option Name) (P : Expr) (siteMap? : Option (Std.HashMap Expr Expr))
    (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let M ← norm ty.appArg!
  let g ← setBody g M
  let tyArgs := ty.getAppArgs
  let σ := tyArgs[0]!
  let I := tyArgs[1]!
  let In := tyArgs[2]!
  let Out := tyArgs[3]!
  let α := tyArgs[4]!
  let some c := M.getAppFn.constName? | throwError "no local ReadsWithin rule for {M}"
  if isAnyCore c then
    let some M' ← unfoldCore M | throwError "cannot unfold {M}"
    return ← proveMember inst? P siteMap? (← setBody g M')
  if c == ``MBody.bind && M.getAppNumArgs == 8 then
    let a1 := M.getArg! 4
    let a2 := M.getArg! 5
    let m1 := M.getArg! 6
    let m2 := M.getArg! 7
    let sub1 ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``MBody.ReadsWithin) #[σ, I, In, Out, a1, P, m1])
    let bn := if m2.isLambda then m2.bindingName! else `v
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall bn .default a1 (mkAppN (mkConst ``MBody.ReadsWithin) #[σ, I, In, Out, a2, P, mkApp m2 (.bvar 0)]))
    g.assign (mkAppN (mkConst ``MBody.ReadsWithin.bind) #[σ, I, In, Out, a1, a2, P, m1, m2, sub1, sub2])
    proveMember inst? P siteMap? sub1.mvarId!
    prove inst? P siteMap? sub2.mvarId!
  else if c == ``MBody.ofBody && M.getAppNumArgs == 6 then
    let b := M.getArg! 5
    let sub ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Body.ReadsWithin) #[σ, α, P, b])
    g.assign (mkAppN (mkConst ``MBody.ReadsWithin.ofBody) #[σ, I, In, Out, α, P, b, sub])
    proveBody inst? P siteMap? sub.mvarId!
  else if c == ``MBody.lift && M.getAppNumArgs == 6 then
    g.assign (mkAppN (mkConst ``MBody.ReadsWithin.lift) #[σ, I, In, Out, α, P, M.getArg! 5])
  else if c == ``MBody.read && M.getAppNumArgs == 6 then
    let k := M.getArg! 4
    let a := M.getArg! 5
    let pk ← match siteMap? with
      | some siteMap => lookupSiteProof siteMap k
      | none => do
        let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp P k)
        proveSiteProp sub.mvarId!
        instantiateMVars sub
    g.assign (mkAppN (mkConst ``MBody.ReadsWithin.read) #[σ, I, In, Out, P, k, pk, a])
  else if c == ``MBody.call && M.getAppNumArgs == 6 then
    g.assign (mkAppN (mkConst ``MBody.ReadsWithin.call) #[σ, I, In, Out, P, M.getArg! 4, M.getArg! 5])
  else if c == ``dite && M.getAppNumArgs == 5 then
    let cond := M.getArg! 1
    let dec := M.getArg! 2
    let t := M.getArg! 3
    let e := M.getArg! 4
    let sub1 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default cond (mkAppN (mkConst ``MBody.ReadsWithin) #[σ, I, In, Out, α, P, mkApp t (.bvar 0)]))
    let sub2 ← mkFreshExprSyntheticOpaqueMVar
      (mkForall `h .default (mkNot cond) (mkAppN (mkConst ``MBody.ReadsWithin) #[σ, I, In, Out, α, P, mkApp e (.bvar 0)]))
    g.assign (mkAppN (mkConst ``MBody.ReadsWithin.dite) #[σ, I, In, Out, α, P, cond, dec, t, e, sub1, sub2])
    prove inst? P siteMap? sub1.mvarId!
    prove inst? P siteMap? sub2.mvarId!
  else if let some d ← casesMajor? M then
    proveCases inst? P siteMap? g d
  else throwError "no local ReadsWithin rule for {M}"

end

/-- Declare a `.abbrev` site list `nm : List siteTy := sites`. -/
def declareSites (nm : Name) (siteTy : Expr) (sites : Array Expr) : MetaM Unit := do
  let listTy := mkApp (mkConst ``List [Level.zero]) siteTy
  let value ← encodeListExpr siteTy sites
  withExporting (addDecl (.defnDecl (DefinitionVal.mk ⟨nm, [], listTy⟩ value .abbrev .safe [nm])))

/-- Prove `Body.ReadsWithin P B` over any entry body, closure, or derived core using the generated tables. -/
elab "reads_within" : tactic => Tactic.liftMetaTactic fun g => do
  let (_, g) ← g.intros
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOf ``Body.ReadsWithin || ty.isAppOf ``MBody.ReadsWithin do
    throwError "reads_within: expected Body.ReadsWithin or MBody.ReadsWithin, got {ty}"
  let P := ty.appFn!.appArg!
  prove none P none g
  return []

/-- Topologically sort a module's cores so callees within the same module come before callers (including callees
referenced by any member of a mutual block before the block is visited). -/
partial def topoSortCores (inst : Name) (keyOf : Std.HashMap Name Expr) (cores : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let coreSet : Std.HashSet Name := cores.foldl (·.insert ·) {}
  let visited ← IO.mkRef ({} : Std.HashSet Name)
  let out ← IO.mkRef (#[] : Array Name)
  let rec visit (c : Name) : MetaM Unit := do
    if (← visited.get).contains c then return
    visited.modify (·.insert c)
    let mut vals : Array Expr := #[]
    if let some v := (env.find? c).bind (·.value?) then vals := vals.push v
    if let some key := keyOf[c]? then
      if let some fn := key.getAppFn.constName? then
        let group ← DeriveBodies.mutualGroupOf fn
        if group.size > 1 then
          for f in group do
            if let some v := (env.find? (bodyNs inst ++ f ++ `member)).bind (·.value?) then vals := vals.push v
        else if let some v := (env.find? (c ++ `member)).bind (·.value?) then vals := vals.push v
    let depsRef ← IO.mkRef (#[] : Array Name)
    for val in vals do
      val.forEach fun e => do
        if let .const n _ := e then
          if isCore inst n then
            if coreSet.contains n then
              depsRef.modify (·.push n)
            else if n.getString! == "members" && coreSet.contains n.getPrefix then
              depsRef.modify (·.push n.getPrefix)
    for d in ← depsRef.get do
      visit d
    out.modify (·.push c)
  for c in cores do
    visit c
  out.get

/-- Declare `Leap.Host.<inst>.Reads.<c>.sites` and `Leap.Host.<inst>.Reads.<c>` for every core declared in `mod`. -/
elab "derive_reads_within " inst:ident mod:ident : command => liftTermElabM do
  let env ← getEnv
  let instName := inst.getId
  let some idx := env.getModuleIdx? mod.getId | throwError "{mod.getId} is not imported"
  let cores := DeriveBodies.coreExt.getState env
  let mut keyOf : Std.HashMap Name Expr := {}
  for ((i, key), n) in cores.toList do
    if i == instName then keyOf := keyOf.insert n key
  -- Per-function commands have already proved most cores. Only missing bounds need a dependency order.
  let pending := env.header.moduleData[idx.toNat]!.constNames.filter fun c =>
    keyOf.contains c && !env.contains (readsName instName c)
  let modCores ← topoSortCores instName keyOf pending
  let mut done : Nat := 0
  let mut failed : Nat := 0
  for c in modCores do
    let some key := keyOf[c]? | continue
    if (← getEnv).contains (readsName instName c) then continue
    let sig ← forallTelescope (← inferType (mkConst c)) fun _ ret => do
      let ret ← whnfR ret
      unless ret.isAppOfArity ``Body 2 do throwError "{c} does not return a Body: {ret}"
      return ret.getArg! 0
    let siteTy ← whnf (← mkAppM ``Leap.Host.Signature.Site #[sig])
    let predTy ← mkArrow siteTy (mkSort Level.zero)
    if let some fn := key.getAppFn.constName? then
      let group ← DeriveBodies.mutualGroupOf fn
      if group.size > 1 then
        let membersR := readsName instName (bodyNs instName ++ group[0]! ++ `members)
        unless (← getEnv).contains membersR do
          throwError "unproved mutual block {group[0]!} (missing {membersR})"
    let proved ← tryCatchRuntimeEx
      (do
        let some val := ((← getEnv).find? c).bind (·.value?) | throwError "{c} has no value"
        let sites ← collectSites instName (({} : Std.HashSet Name).insert c) val
        let sitesNm := sitesName instName c
        declareSites sitesNm siteTy sites
        let sitesConst := mkConst sitesNm
        let (stmt, value) ← withLocalDecl `P .implicit predTy fun P => do
          let allPTy := mkAppN (mkConst ``AllP) #[siteTy, P, sitesConst]
          withLocalDeclD `h allPTy fun h => do
            forallTelescope (← inferType (mkConst c)) fun xs _ => do
              let goalTy ← mkAppOptM ``Body.ReadsWithin #[some sig, none, some P, some (mkAppN (mkConst c) xs)]
              let stmt ← mkForallFVars (#[P, h] ++ xs) goalTy
              let bodyProof ← withUnpackedAllP P h siteTy sites fun siteMap => do
                let mvar ← mkFreshExprMVar goalTy
                prove (some instName) P (some siteMap) mvar.mvarId!
                instantiateMVars mvar
              let value ← mkLambdaFVars (#[P, h] ++ xs) bodyProof
              return (stmt, value)
        if value.hasMVar then throwError "the ReadsWithin proof has metavariables"
        addDecl (.thmDecl (TheoremVal.mk ⟨readsName instName c, [], stmt⟩ value [readsName instName c]))
        pure true)
      fun e => do
        logError m!"{c}: {e.toMessageData}"
        pure false
    if proved then done := done + 1 else failed := failed + 1
  logInfo m!"{done} read bounds, {failed} failed"
  if failed > 0 then throwError "{failed} read bounds failed in {mod.getId}"


/-- Declare the deduplicated site list `Reads.<f₀>.members.sites` for a mutual block. -/
def deriveMutualSites (inst : Name) (f0 : Name) : MetaM Unit := do
  let fs ← DeriveBodies.mutualGroupOf f0
  let baseB := bodyNs inst ++ fs[0]!
  let membersB := baseB ++ `members
  let membersSitesNm := sitesName inst membersB
  let env ← getEnv
  if env.contains membersSitesNm then return
  unless env.contains membersB do throwError "{membersB} is not declared"
  let siteTy := mkConst (`Leap.Host ++ inst ++ `Site)
  let mut selfNames : Std.HashSet Name := ({} : Std.HashSet Name).insert membersB
  for f in fs do
    selfNames := selfNames.insert (bodyNs inst ++ f)
    selfNames := selfNames.insert (bodyNs inst ++ f ++ `member)
  let mut allSites : Array Expr := #[]
  for f in fs do
    let memB := bodyNs inst ++ f ++ `member
    if let some val := (env.find? memB).bind (·.value?) then
      for s in ← collectSites inst selfNames val do
        allSites := allSites.push s
  let sites ← sortUniqueSites allSites
  declareSites membersSitesNm siteTy sites

/-- Prove and declare `Reads.<fⱼ>.member` for one member of a mutual block. -/
def deriveMutualMember (inst : Name) (f0 : Name) (j : Nat) : MetaM Unit := do
  let fs ← DeriveBodies.mutualGroupOf f0
  let baseB := bodyNs inst ++ fs[0]!
  let membersB := baseB ++ `members
  let membersSitesNm := sitesName inst membersB
  let memB := bodyNs inst ++ fs[j]! ++ `member
  let memR := readsName inst memB
  let env ← getEnv
  if env.contains memR then return
  unless env.contains membersB do throwError "{membersB} is not declared"
  let sig := mkConst (`Leap.Host ++ inst ++ `signature)
  let siteTy := mkConst (`Leap.Host ++ inst ++ `Site)
  let predTy ← mkArrow siteTy (mkSort Level.zero)
  let sites ← readSiteList membersSitesNm
  let sitesConst := mkConst membersSitesNm
  let (stmt, value) ← withLocalDecl `P .implicit predTy fun P => do
    let allPTy := mkAppN (mkConst ``AllP) #[siteTy, P, sitesConst]
    withLocalDeclD `h allPTy fun h => do
      forallTelescope (← inferType (mkConst memB)) fun xs _ => do
        let goalTy ← mkAppOptM ``MBody.ReadsWithin #[some sig, none, none, none, none, some P, some (mkAppN (mkConst memB) xs)]
        let stmt ← mkForallFVars (#[P, h] ++ xs) goalTy
        let bodyProof ← withUnpackedAllP P h siteTy sites fun siteMap => do
          let mvar ← mkFreshExprMVar goalTy
          prove (some inst) P (some siteMap) mvar.mvarId!
          instantiateMVars mvar
        let value ← mkLambdaFVars (#[P, h] ++ xs) bodyProof
        return (stmt, value)
  if value.hasMVar then throwError "{memB}: the member ReadsWithin proof has metavariables"
  addDecl (.thmDecl (TheoremVal.mk ⟨memR, [], stmt⟩ value [memR]))

/-- Prove and declare `Reads.<f₀>.members` combining all member bounds. -/
def deriveMutualFinish (inst : Name) (f0 : Name) : MetaM Unit := do
  let fs ← DeriveBodies.mutualGroupOf f0
  let n := fs.size
  let baseB := bodyNs inst ++ fs[0]!
  let membersB := baseB ++ `members
  let membersR := readsName inst membersB
  let membersSitesNm := sitesName inst membersB
  let env ← getEnv
  if env.contains membersR then return
  unless env.contains membersB do throwError "{membersB} is not declared"
  let sig := mkConst (`Leap.Host ++ inst ++ `signature)
  let siteTy := mkConst (`Leap.Host ++ inst ++ `Site)
  let predTy ← mkArrow siteTy (mkSort Level.zero)
  let sitesConst := mkConst membersSitesNm
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let bIn := mkConst (baseB ++ `In)
  let bMembers := mkConst membersB
  let (stmt, value) ← withLocalDecl `P .implicit predTy fun P => do
    let allPTy := mkAppN (mkConst ``AllP) #[siteTy, P, sitesConst]
    withLocalDeclD `h allPTy fun h => do
      let motive ← withLocalDeclD `i I fun i => do
        mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp bIn i) fun x => do
          mkForallFVars #[x] (← mkAppOptM ``MBody.ReadsWithin #[some sig, none, none, none, none, some P, some (mkApp (mkApp bMembers i) x)]))
      let famStmt ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp motive i).headBeta
      let memberProofs := fs.map fun f =>
        mkApp2 (mkConst (readsName inst (bodyNs inst ++ f ++ `member))) P h
      let famVal ← instantiateMVars (← DeriveBodies.finFamily n motive memberProofs)
      return (← mkForallFVars #[P, h] famStmt, ← mkLambdaFVars #[P, h] famVal)
  if value.hasMVar then throwError "{membersB}: the block ReadsWithin proof has metavariables"
  addDecl (.thmDecl (TheoremVal.mk ⟨membersR, [], stmt⟩ value [membersR]))

/-- Prove and declare `Reads.<c>` for one core `c` (and any unproved local callee cores in `mod`). -/
partial def deriveReadsFor (instName mod : Name) (targets : Array Name) : MetaM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "{mod} is not imported"
  let cores := DeriveBodies.coreExt.getState env
  let mut keyOf : Std.HashMap Name Expr := {}
  for ((inst, key), n) in cores.toList do
    if inst == instName then keyOf := keyOf.insert n key
  let modCoreSet : Std.HashSet Name :=
    env.header.moduleData[idx.toNat]!.constNames.foldl (fun s c => if keyOf[c]?.isSome then s.insert c else s) {}
  let visited ← IO.mkRef ({} : Std.HashSet Name)
  let order ← IO.mkRef (#[] : Array Name)
  let rec visit (c : Name) : MetaM Unit := do
    if (← visited.get).contains c || (← getEnv).contains (readsName instName c) then return
    visited.modify (·.insert c)
    if let some v := ((← getEnv).find? c).bind (·.value?) then
      for u in v.getUsedConstants do
        if modCoreSet.contains u && u != c then visit u
    order.modify (·.push c)
  for f in targets do
    let c := bodyNs instName ++ f
    unless modCoreSet.contains c do throwError "{c} is not a core declared in {mod}"
    visit c
  let sig := mkConst (`Leap.Host ++ instName ++ `signature)
  let siteTy := mkConst (`Leap.Host ++ instName ++ `Site)
  let predTy ← mkArrow siteTy (mkSort Level.zero)
  for c in ← order.get do
    if (← getEnv).contains (readsName instName c) then continue
    let some val := ((← getEnv).find? c).bind (·.value?) | throwError "{c} has no value"
    let sites ← collectSites instName (({} : Std.HashSet Name).insert c) val
    let sitesNm := sitesName instName c
    declareSites sitesNm siteTy sites
    let sitesConst := mkConst sitesNm
    let (stmt, value) ← withLocalDecl `P .implicit predTy fun P => do
      let allPTy := mkAppN (mkConst ``AllP) #[siteTy, P, sitesConst]
      withLocalDeclD `h allPTy fun h => do
        forallTelescope (← inferType (mkConst c)) fun xs ret => do
          let goalTy := mkAppN (mkConst ``Body.ReadsWithin) #[sig, ret.getArg! 1, P, mkAppN (mkConst c) xs]
          let stmt ← mkForallFVars (#[P, h] ++ xs) goalTy
          let bodyProof ← withUnpackedAllP P h siteTy sites fun siteMap => do
            let mvar ← mkFreshExprMVar goalTy
            prove (some instName) P (some siteMap) mvar.mvarId!
            instantiateMVars mvar
          let value ← mkLambdaFVars (#[P, h] ++ xs) bodyProof
          return (stmt, value)
    if value.hasMVar then throwError "{c}: the ReadsWithin proof has metavariables"
    let rNm := readsName instName c
    addDecl (.thmDecl (TheoremVal.mk ⟨rNm, [], stmt⟩ value [rNm]))

elab "derive_reads_mutual_sites " inst:ident f0:ident : command => liftTermElabM do
  deriveMutualSites inst.getId (← realizeGlobalConstNoOverloadWithInfo f0)

elab "derive_reads_mutual_member " inst:ident f0:ident j:num : command => liftTermElabM do
  deriveMutualMember inst.getId (← realizeGlobalConstNoOverloadWithInfo f0) j.getNat

elab "derive_reads_mutual_finish " inst:ident f0:ident : command => liftTermElabM do
  deriveMutualFinish inst.getId (← realizeGlobalConstNoOverloadWithInfo f0)

elab "derive_reads_for " inst:ident mod:ident fs:(ppSpace ident)* : command => liftTermElabM do
  let nms ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  deriveReadsFor inst.getId mod.getId nms

end Leap.Host.ReadsCores
