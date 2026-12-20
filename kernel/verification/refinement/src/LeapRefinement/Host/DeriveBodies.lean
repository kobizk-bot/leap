module

public import LeapRefinement.Host.BodyComposition
public meta import Lean
public meta import LeapRefinement.Fixpoint

/-!
# Deriving the body of every site-reaching function instance

`derive_host_bodies I [refused] f₁ … fₙ` declares, for each monomorphic source function `fᵢ` and every instance it
reaches, a core `Leap.Host.I.Body.fᵢ : ∀ args, Body α` of the host instance `I` (`Generated`, the fine host, or
`Twin`) that names no source function. The fine host derives one core `Body.g.i<hash>` per generic function
applied to its type and dictionary arguments. Its layers form an import chain. Parallel Twin modules can each
derive the same specialization, so Twin names include the declaring module.
`derive_host_recovers I [refused] f₁ … fₙ`, in a
module of its own, declares `Body.fᵢ.recovers : ∀ args, Recovers sourceCall (fᵢ args) ((Body.fᵢ args).eval …)` for
the same cores. A mutual block also gets its argument and result families `In`, `Out` and its members' family as cores,
each member's local body `Body.fⱼ.member`, and, beside the recoveries, its `target` family.

Both commands derive a `BodyImplementation` of the instance from its unfolded source: binds, tuple continuations,
`let`s, matches and conditionals keep their shape, and a subterm that reaches no host site and no listed refused
symbol is lifted. A conditional is `BodyImplementation.dite`, and a match the `casesOn` of its first discriminant,
so that the derivation's body is a term of `Body` operations alone. The core is that term; the recovery is the
derivation's, whose body is the core by definition. A call is implemented by, in order:
* a rule, a definition in `Leap.Host.I.Rule` whose type is `∀ args, BodyImplementation sourceCall (callee args)`. Its
  leading binders of finite enumeration types (the site kinds) range over every value. Exactly one instantiation must
  apply, or exactly one named for the function being derived, or exactly one whose binders are named as the call's
  arguments;
* the projection of a concrete dictionary, reduced to the method it names;
* the core of the callee's instance. A single `partial_fixpoint` callee is compiled by `BodyImplementation.fix`, a
  mutual block by `BodyImplementation.mutual`: a member's local body unfolds its equation, and its recursive calls are
  `MBodyImpl.call`.

A site-reaching subterm in an argument, a match discriminant or a condition, and a rule with no or several applying
instantiations are errors.
-/

public meta section

open Lean Meta Elab Tactic Command

namespace Leap.Host.DeriveBodies

/-- The namespace of a host instance's cores. -/
def bodyNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Body
/-- The namespace of a host instance's rules. -/
def ruleNs (inst : Name) : Name := `Leap.Host ++ inst ++ `Rule

/-- The core of each instance, by host instance and instance. A core module cannot name its instances' source
functions, so the map is kept beside the constants. -/
initialize coreExt : SimplePersistentEnvExtension ((Name × Expr) × Name) (Std.HashMap (Name × Expr) Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, n) => m.insert k n
    addImportedFn := fun arrs => arrs.foldl (fun m a => a.foldl (fun m (k, n) => m.insert k n) m) {} }

structure Context where
  /-- The host instance whose cores are derived. -/
  inst : Name
  /-- The instance's site signature, `Leap.Host.I.signature`. -/
  sig : Expr
  /-- The instance's source call of each site, `Leap.Host.I.sourceCall`. -/
  call : Expr
  /-- Rule constants by the source function they implement. -/
  rules : NameMap (Array Name)
  /-- Constants whose value reaches a rule's source function or a listed refused symbol. -/
  reaching : NameSet
  /-- Whether the command declares recoveries rather than cores. -/
  recovers : Bool
  /-- The instances whose cores or recoveries are being derived. -/
  pending : IO.Ref (Std.HashSet Expr)
  /-- The source function whose body is being derived: a site rule named for it wins over the others. -/
  owner : IO.Ref Name
  /-- Local free variable `∀ P : Prop, P` used as a transient proof placeholder in bodies-only mode. -/
  placeholder : Option Expr := none

/-- The source function a `∀ args, BodyImplementation sourceCall (f …)` type implements. -/
def implementedHead (type : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing type fun _ ty => do
    let ty ← whnfR ty
    unless ty.isAppOf ``Leap.Host.Occurrence.BodyImplementation do return none
    return ty.appArg!.getAppFn.constName?

def kernelName (n : Name) : Bool := n.getRoot == `Kernel

/-- A declaration of the kernel's external models, which `Kernel.FunsExternal` declares outside the `Kernel` namespace.
One defined over a refused std operation (`CancelToken::poll` over `AtomicBool::load`) reaches a site; a derivation
unfolds it in place, as a library function. -/
def externalModel (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => env.allImportedModuleNames[i.toNat]! == `Kernel.FunsExternal

initialize contextCache : IO.Ref (Std.HashMap (Name × Name × Array Name) (NameMap (Array Name) × NameSet)) ←
  IO.mkRef {}

def context (inst : Name) (refused : Array Name) (recovers : Bool) : MetaM Context := do
  let env ← getEnv
  let cacheKey := (env.mainModule, inst, refused)
  let (rules, reaching) ← match (← contextCache.get)[cacheKey]? with
    | some cached => pure cached
    | none =>
      let mut rules : NameMap (Array Name) := {}
      let mut uses : Std.HashMap Name (Array Name) := {}
      let rulesMod := `LeapRefinement.Host ++ inst ++ `Rules
      let relevantMod (m : Name) : Bool :=
        m == rulesMod || m.getRoot == `Kernel || m == `Kernel.FunsExternal
      for idx in [0:env.allImportedModuleNames.size] do
        let m := env.allImportedModuleNames[idx]!
        unless relevantMod m do continue
        for n in env.header.moduleData[idx]!.constNames do
          let some info := env.find? n | continue
          if (ruleNs inst).isPrefixOf n && !n.isInternal then
            if let some head ← implementedHead info.type then
              rules := rules.insert head ((rules.getD head #[]).push n)
          if kernelName n || externalModel env n then
            if let some value := info.value? (allowOpaque := true) then
              for c in value.getUsedConstants do
                uses := uses.insert c ((uses.getD c #[]).push n)
      for (n, info) in env.constants.map₂.toList do
        if (ruleNs inst).isPrefixOf n && !n.isInternal then
          if let some head ← implementedHead info.type then
            rules := rules.insert head ((rules.getD head #[]).push n)
        if kernelName n || externalModel env n then
          if let some value := info.value? (allowOpaque := true) then
            for c in value.getUsedConstants do
              uses := uses.insert c ((uses.getD c #[]).push n)
      let mut reaching : NameSet := {}
      -- A rule for `ok (back v)` names a local function the host handed out, not a source function: it marks nothing.
      let heads := rules.toList.map (·.1) |>.filter (· != ``Aeneas.Std.Result.ok)
      let mut stack : Array Name := heads.toArray ++ refused
      while stack.size > 0 do
        let n := stack.back!
        stack := stack.pop
        if reaching.contains n then continue
        reaching := reaching.insert n
        stack := stack ++ uses.getD n #[]
      contextCache.modify (·.insert cacheKey (rules, reaching))
      pure (rules, reaching)
  return { inst, sig := mkConst (`Leap.Host ++ inst ++ `signature), call := mkConst (`Leap.Host ++ inst ++ `sourceCall),
           rules, reaching, recovers, pending := ← IO.mkRef {}, owner := ← IO.mkRef .anonymous }

/-- Ordered members of `f`'s mutual group via the shared `Fixpoint.fixInfo?` accessor (covering both stock
`partial_fixpoint` groups and explicit `Lean.Order.fix` packs), falling back to `ConstantInfo.all`. -/
def mutualGroupOf (f : Name) : MetaM (Array Name) := do
  if let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) f then
    return info.declNames
  return (← getConstInfo f).all.toArray

/-- The registered transparent open-body helper of an explicit `Lean.Order.fix` group member, if any. -/
def openHelperOf? (f : Name) : MetaM (Option Name) := do
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) f | return none
  if info.components.isEmpty then return none
  let some idx := info.declNames.idxOf? f
    | throwError "{f} missing from fixpoint group {info.declNameNonRec}"
  let some openName := info.components[idx]!.getAppFn.constName?
    | throwError "expected open body constant for {f} in {info.declNameNonRec}"
  return some openName

/-- `f` is a `partial_fixpoint` (stock or explicit `Lean.Order.fix` pack), or a non-Aeneas fixpoint whose value or
auxiliary definition contains `Lean.Order.fix`. -/
def isFixpoint (f : Name) : MetaM Bool := do
  if (← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) f).isSome then return true
  let .defnInfo d ← getConstInfo f | return false
  let fix (e : Expr) := (e.find? (·.isConstOf ``Lean.Order.fix)).isSome
  if fix d.value then return true
  for c in d.value.getUsedConstants do
    if c != f && d.all.any (·.isPrefixOf c) then
      if let some v := (← getConstInfo c).value? then
        if fix v then return true
  return false

def marked (cx : Context) (e : Expr) : Bool :=
  (e.find? fun s => s.isConst && cx.reaching.contains s.constName!).isSome

/-- Whether `e` applies the back function an `OnceLock::get_mut` reply hands out: the second component of a local
pair whose second type is a function into `OnceLock`, as `r.2 v` or `Prod.snd r v`. -/
def appliesBackFn (e : Expr) : MetaM Bool := do
  let some (f, r) := (match e.getAppFn with
    | .proj ``Prod 1 r => if e.isApp then some (e.getAppFn, r) else none
    | .const ``Prod.snd _ =>
      if e.getAppNumArgs ≥ 4 then some (mkAppN e.getAppFn (e.getAppArgs.extract 0 3), e.getArg! 2) else none
    | _ => none) | return false
  unless r.isFVar && !f.hasLooseBVars do return false
  let .forallE _ _ out _ ← whnf (← inferType f) | return false
  return out.getAppFn.isConstOf ``std.sync.once_lock.OnceLock

/-- Whether the local context contains any variable whose type mentions `OnceLock`. -/
def hasOnceLockInLCtx : MetaM Bool := do
  let lctx ← getLCtx
  return lctx.any fun d => !d.isImplementationDetail &&
    d.type.containsConst (· == ``std.sync.once_lock.OnceLock)

/-- Whether `e` applies such a back function anywhere: its write-back is a site. -/
def appliesGetMutBack (e : Expr) : MetaM Bool := do
  unless ← hasOnceLockInLCtx do return false
  let found ← IO.mkRef false
  e.forEach fun s => do
    if s.isApp && !(← found.get) then
      if ← appliesBackFn s then found.set true
  found.get

/-- Every value of a finite enumeration type, built from constructors whose arguments are finite enumerations. -/
partial def enumerate (type : Expr) : MetaM (Option (Array Expr)) := do
  let type ← whnf type
  let some n := type.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  unless info.levelParams.isEmpty && info.numParams == 0 && info.numIndices == 0 && !info.isRec do return none
  let mut out := #[]
  for ctor in info.ctors do
    let some values ← forallTelescope (← inferType (.const ctor [])) fun xs _ => do
        let mut products : Array (Array Expr) := #[#[]]
        for x in xs do
          let some vs ← enumerate (← inferType x) | return none
          products := products.flatMap fun p => vs.map p.push
        return some (products.map (mkAppN (.const ctor [])))
      | return none
    out := out ++ values
  return some out

/-- The rule's instantiations at every value of its leading kind binders. -/
partial def instantiate (e : Expr) : MetaM (Array Expr) := do
  match ← whnfR (← inferType e) with
  | .forallE _ d _ _ =>
    match ← enumerate d with
    | some vs => vs.flatMapM fun v => instantiate (mkApp e v)
    | none => return #[e]
  | _ => return #[e]

/-- Reduce an expression's head and (if it is an inductive/ctor application) its arguments to a ground key for fast
disjointness checks in `applyRule`. Leaves free variables / metavariables untouched. -/
partial def normKey (e : Expr) : MetaM Expr := do
  if e.hasFVar || e.hasMVar then return e
  let e ← whnf e
  let some c := e.getAppFn.constName? | return e
  let some ci := (← getEnv).find? c | return e
  if ci.isInductive || ci.isCtor then
    let args ← e.getAppArgs.mapM normKey
    return mkAppN e.getAppFn args
  return e

/-- Conservative syntactic disjointness of two reduced keys: returns `true` only when both have ground inductive/ctor
heads that differ (or differ at some argument position), so they cannot be definitionally equal. -/
partial def keyDisjoint (env : Environment) (a b : Expr) : Bool :=
  if a.hasFVar || a.hasMVar || b.hasFVar || b.hasMVar then false
  else match a.getAppFn.constName?, b.getAppFn.constName? with
  | some ca, some cb =>
    let isRig (c : Name) := match env.find? c with
      | some ci => ci.isInductive || ci.isCtor
      | none => false
    if isRig ca && isRig cb then
      if ca != cb then true
      else
        let argsA := a.getAppArgs
        let argsB := b.getAppArgs
        if argsA.size != argsB.size then false
        else (argsA.zip argsB).any fun (x, y) => keyDisjoint env x y
    else false
  | _, _ => false

/-- Pre-reduced ground target-argument keys for a rule instantiation (`none` if the arg depends on rule binders). -/
def ruleArgKeys (inst : Expr) : MetaM (Array (Option Expr)) := do
  forallTelescopeReducing (← inferType inst) fun _ ty => do
    let ty ← whnfR ty
    unless ty.isAppOf ``Leap.Host.Occurrence.BodyImplementation do return #[]
    let target := ty.appArg!
    target.getAppArgs.mapM fun a => do
      if a.hasFVar || a.hasMVar then return none
      return some (← normKey a)

initialize instCache : IO.Ref (Std.HashMap Name (Array (Expr × Array (Option Expr)))) ← IO.mkRef {}

def instantiationsWithKeys (rule : Name) : MetaM (Array (Expr × Array (Option Expr))) := do
  let ci ← getConstInfo rule
  if ci.levelParams.isEmpty then
    if let some arr := (← instCache.get)[rule]? then return arr
    let insts ← instantiate (mkConst rule)
    let arr ← insts.mapM fun e => return (e, ← ruleArgKeys e)
    instCache.modify (·.insert rule arr)
    return arr
  let insts ← instantiate (← mkConstWithFreshMVarLevels rule)
  insts.mapM fun e => return (e, ← ruleArgKeys e)

def instantiations (rule : Name) : MetaM (Array Expr) := do
  return (← instantiationsWithKeys rule).map (·.1)

def implementationName (type : Expr) : Option Name := do
  let head ← type.getAppFn.constName?
  if head == ``Leap.Host.Occurrence.BodyImplementation || head == ``Leap.Host.Occurrence.MBodyImpl then some head
  else none

/-- Close `goal` with `term : BodyImplementation sourceCall original`, through `MBodyImpl.ofBody` in a local member. -/
def applyBody (goal : MVarId) (term : Expr) : MetaM Bool := do
  let s ← saveState
  try
    let ty ← whnfR (← goal.getType)
    let goal ← if ty.isAppOf ``Leap.Host.Occurrence.MBodyImpl then do
        let [g] ← goal.apply (← mkConstWithFreshMVarLevels ``Leap.Host.Occurrence.MBodyImpl.ofBody)
          | throwError "ofBody"
        pure g
      else pure goal
    let [] ← goal.apply term | throwError "incomplete"
    return true
  catch _ =>
    s.restore
    return false

/-- How a rule instantiation's remaining binders name the call's arguments: `none` when one names a local variable
other than the argument passed there, else how many name the argument passed. -/
def nameScore (inst : Expr) (args : Array Expr) : MetaM (Option Nat) := do
  let lctx ← getLCtx
  let localName (e : Expr) : Option Name := match e with
    | .fvar id => (lctx.find? id).map (·.userName.eraseMacroScopes)
    | _ => none
  forallTelescopeReducing (← inferType inst) fun xs _ => do
    if xs.size > args.size then return none
    let passed := args.extract (args.size - xs.size) args.size
    let binderLctx ← getLCtx
    let mut score := 0
    for x in xs, a in passed do
      let some binder := match x with
          | .fvar id => (binderLctx.find? id).map (·.userName.eraseMacroScopes)
          | _ => none
        | continue
      if localName a == some binder then
        score := score + 1
      else if lctx.any fun d => d.userName.eraseMacroScopes == binder then
        return none
    return some score

/-- A dictionary type: a non-empty structure whose fields are all functions, `Result`-valued associated constants, or dictionaries. -/
partial def isDictionary (type : Expr) : MetaM Bool := do
  let type ← whnf type
  let some n := type.getAppFn.constName? | return false
  let some info := getStructureInfo? (← getEnv) n | return false
  if info.fieldNames.isEmpty then return false
  let some ctor := (← getEnv).find? (n ++ `mk) | return false
  forallTelescope (← instantiateForall ctor.type type.getAppArgs) fun fields _ => do
    if fields.size != info.fieldNames.size then return false
    fields.allM fun x => do
      let t ← whnf (← inferType x)
      pure (t.isForall || t.getAppFn.isConstOf ``Aeneas.Std.Result) <||> isDictionary t

/-- The type and dictionary arguments that select a generic function's instance: a prefix of its binders, which are
types, or dictionaries (named `…Inst`, or wildcarded `_` of dictionary type, in generated code; in a library function,
dictionaries and functions). -/
def staticArity (f : Expr) : MetaM Nat := do
  let generated := f.getAppFn.constName?.any kernelName
  forallTelescope (← inferType f) fun xs _ => do
    let mut n := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let nm := d.userName.eraseMacroScopes.toString
      let isSort := (← whnf d.type).isSort
      let base := String.ofList (nm.toList.reverse.dropWhile Char.isDigit).reverse
      let dictionary ← if generated then
        if base.endsWith "Inst" then pure true
        else if d.userName.isAnonymous || d.userName.hasMacroScopes || nm == "_" then isDictionary d.type
        else pure false
      else pure (← whnf d.type).isForall <||> isDictionary d.type
      if !(isSort || dictionary) then break
      n := n + 1
    return n

/-- A concrete dictionary's field, for a projection applied to one. -/
def reduceProjection (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? c | return none
  let args := e.getAppArgs
  if h : info.numParams < args.size then
    let s ← whnf args[info.numParams]
    if s.isAppOf info.ctorName then
      let field := s.getArg! ((← getConstInfoCtor info.ctorName).numParams + info.i)
      return some (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta
  return none

/-- Whether `ty` (after stripping leading `∀` binders) returns `Aeneas.Std.Result _`, so a constant of this type
is a host computation rather than a dictionary that `specialize` could project away. -/
def returnsResult : Expr → Bool
  | .forallE _ _ b _ => returnsResult b
  | e => e.getAppFn.isConstOf ``Aeneas.Std.Result

/-- `e` with every dictionary that reaches a site only as data specialized away: a concrete dictionary's projection
is reduced, and a function that reaches no site itself but is applied to such a dictionary is unfolded. Definitionally
`e`; site calls are kept. -/
def specialize (cx : Context) (e : Expr) : MetaM Expr := do
  unless marked cx e do return e
  Meta.transform e
    (pre := fun e => return if marked cx e then .continue else .done e)
    (post := fun e => do
    let some c := e.getAppFn.constName? | return .continue
    unless marked cx e do return .continue
    if cx.reaching.contains c then return .continue
    if let some field ← reduceProjection e then return .visit field
    if (← getConstInfo c).isDefinition && !(← isMatcher c) then
      if let some next ← unfoldDefinition? e then return .visit next.headBeta
    return .continue)

/-- The recursive calls a local member resolves: the instances of its group, and how to build a call to one. -/
structure Local where
  keys : Array Expr
  keyNames : NameSet
  call : Nat → Array Expr → MetaM Expr

def Local.hasCall (l : Local) (e : Expr) : Bool :=
  (e.find? fun s => match s with
    | .const n _ => l.keyNames.contains n
    | _ => false).isSome

/-- Tuple types, projections and tuples of a function's arguments, nested to the right; `Unit` for none. -/
def tupleType (tys : Array Expr) : MetaM Expr := do
  if tys.isEmpty then return mkConst ``Unit
  let us ← tys.mapM getDecLevel
  let mut acc := tys.back!
  let mut uAcc := us.back!
  for i in [0:tys.size - 1] do
    let k := tys.size - 2 - i
    let tv := tys[k]!
    let uv := us[k]!
    acc := mkApp2 (mkConst ``Prod [uv, uAcc]) tv acc
    uAcc := mkLevelMax' uv uAcc
  return acc

def untuple (n : Nat) (p : Expr) : MetaM (Array Expr) := do
  if n == 0 then return #[]
  let mut out := #[]
  let mut cur := p
  let useFn := n ≤ 32
  let mut curTy ← if useFn then whnf (← inferType p) else pure (mkConst ``Unit)
  for _ in [0:n - 1] do
    if useFn && curTy.isAppOfArity ``Prod 2 then
      let us := curTy.getAppFn.constLevels!
      let a := curTy.getArg! 0
      let b := curTy.getArg! 1
      out := out.push (mkApp3 (mkConst ``Prod.fst us) a b cur)
      cur := mkApp3 (mkConst ``Prod.snd us) a b cur
      curTy := b
    else
      out := out.push (.proj ``Prod 0 cur)
      cur := .proj ``Prod 1 cur
  return out.push cur

def tuple (vs : Array Expr) : MetaM Expr := do
  if vs.isEmpty then return mkConst ``Unit.unit
  let tys ← vs.mapM inferType
  let us ← tys.mapM getDecLevel
  let mut acc := vs.back!
  let mut tAcc := tys.back!
  let mut uAcc := us.back!
  for i in [0:vs.size - 1] do
    let k := vs.size - 2 - i
    let v := vs[k]!
    let tv := tys[k]!
    let uv := us[k]!
    acc := mkApp4 (mkConst ``Prod.mk [uv, uAcc]) tv tAcc v acc
    tAcc := mkApp2 (mkConst ``Prod [uv, uAcc]) tv tAcc
    uAcc := mkLevelMax' uv uAcc
  return acc

/-- A function's tupled argument type `A`, its result type, and `F := fun p : A => f p.1 … pₙ`. -/
def tupled (key : Expr) : MetaM (Nat × Expr × Expr × Expr) := do
  forallTelescope (← inferType key) fun xs res => do
    let res ← whnfR res
    unless res.isApp do throwError "{key} does not return a Result"
    let out := res.appArg!
    let tys ← xs.mapM fun x => inferType x
    if tys.any (fun t => t.hasAnyFVar fun fv => xs.contains (.fvar fv)) || out.hasAnyFVar (fun fv => xs.contains (.fvar fv)) then
      throwError "dependent arguments of {key}"
    let A ← tupleType tys
    let F ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (mkAppN key (← untuple xs.size p))
    return (xs.size, A, out, F)

/-- `∀ i : Fin m, motive i` from one case per index, by nested `Fin.cases` (direct `mkAppN`, no per-step `isDefEq`). -/
partial def finFamilyAux (u : Level) (m : Nat) (motive : Expr) (cases : Array Expr) (idx : Nat) : Expr :=
  if m == 0 then
    let i0 := Expr.bvar 0
    .lam `i (mkApp (mkConst ``Fin) (mkNatLit 0))
      (mkApp2 (mkConst ``Fin.elim0 [u]) (mkApp motive i0).headBeta i0) .default
  else
    let m1 := mkNatLit (m - 1)
    let pred := mkApp (mkConst ``Fin) m1
    let succMotive := .lam `i pred (mkApp motive (mkApp2 (mkConst ``Fin.succ) m1 (.bvar 0))).headBeta .default
    let rest := finFamilyAux u (m - 1) succMotive cases (idx + 1)
    mkApp4 (mkConst ``Fin.cases [u]) m1 motive cases[idx]! rest

def finFamily (m : Nat) (motive : Expr) (cases : Array Expr) : MetaM Expr := do
  let u ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit m)) fun i => do
    getLevel (mkApp motive i).headBeta
  return finFamilyAux u m motive cases 0

/-- Balanced binary tree over `i.val` (`Nat.ble mid i.val`) for a nondependent `Fin m → Type` family.
Evaluates at any concrete `Fin` index in `⌈log₂ m⌉` steps instead of linear `Fin.cases` depth. -/
partial def finTypeTree (iVal : Expr) (cases : Array Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    cases[lo]!
  else
    let mid := (lo + hi) / 2
    let cond := mkApp2 (mkConst ``Nat.ble) (mkNatLit mid) iVal
    let motive := Expr.lam `_ (mkConst ``Bool) (mkSort Level.one) .default
    let left := finTypeTree iVal cases lo mid
    let right := finTypeTree iVal cases mid hi
    mkApp4 (mkConst ``Bool.casesOn [Level.succ (Level.succ Level.zero)]) motive cond left right

def finTypeFamily (m : Nat) (cases : Array Expr) : Expr :=
  let I := mkApp (mkConst ``Fin) (mkNatLit m)
  if m == 0 then
    let i0 := Expr.bvar 0
    .lam `i I
      (mkApp2 (mkConst ``Fin.elim0 [Level.succ (Level.succ Level.zero)])
        (mkSort Level.one) i0) .default
  else if m == 1 then
    .lam `_ I cases[0]! .default
  else
    let iVal := Expr.proj ``Fin 0 (.bvar 0)
    .lam `i I (finTypeTree iVal cases 0 m) .default

def finLit (n j : Nat) : MetaM Expr := do
  mkAppOptM ``Fin.mk #[mkNatLit n, mkNatLit j, ← mkDecideProof (← mkLt (mkNatLit j) (mkNatLit n))]

/-- Declare a noncomputable definition whose value importing modules see: a recovery reduces the core it states. -/
def declare (nm : Name) (type value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  if value.hasMVar then throwError "{nm} has metavariables"
  if value.hasFVar then throwError "{nm} has free variables"
  if value.containsConst (· == ``sorryAx) then throwError "{nm} mentions sorryAx"
  withExporting (addDecl (.defnDecl (DefinitionVal.mk ⟨nm, [], type⟩ value .abbrev .safe [nm])))
  modifyEnv (addNoncomputable · nm)

/-- Declare a theorem. -/
def declareTheorem (nm : Name) (type value : Expr) : MetaM Unit := do
  let value ← instantiateMVars value
  if value.hasMVar then throwError "{nm} has metavariables"
  if value.hasFVar then throwError "{nm} has free variables"
  if value.containsConst (· == ``sorryAx) then throwError "{nm} mentions sorryAx"
  addDecl (.thmDecl (TheoremVal.mk ⟨nm, [], type⟩ value [nm]))

/-- Declare a derived body and its one-layer equation `nm.eq_body`: the definition at its arguments, with the bodies it
calls named rather than unfolded. -/
def declareBody (nm : Name) (type value : Expr) : MetaM Unit := do
  declare nm type value
  let value ← instantiateMVars value
  let (eq, proof) ← forallTelescope type fun xs _ => do
    let lhs := mkAppN (mkConst nm) xs
    pure (← mkForallFVars xs (← mkEq lhs (value.beta xs)), ← mkLambdaFVars xs (← mkEqRefl lhs))
  declareTheorem (nm ++ `eq_body) eq proof

/-! ### Bodies of derivations -/

section bodies
open Leap.Host.Occurrence

/-- `fun x => body (t x)`, eta-expanding `t`. -/
def mapFun (t : Expr) (body : Expr → MetaM Expr) : MetaM Expr := do
  match t.headBeta with
  | .lam n d b bi => withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← body (b.instantiate1 x))
  | t =>
    let .forallE n d _ bi ← whnf (← inferType t) | throwError "not a function: {t}"
    withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← body (mkApp t x))

mutual

/-- The body of a derivation of a `BodyImplementation`: the term of `Body` operations its `body` field reduces to. -/
partial def bodyOf (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if let .letE _ _ v b _ := e then return ← bodyOf (b.instantiate1 v)
  let args := e.getAppArgs
  let some c := e.getAppFn.constName? | throwError "no body for {e}"
  -- A derivation's arguments open with the signature and the source call (`[σ, call, …]`); a body's with the
  -- signature alone.
  if c == ``BodyImplementation.lift then return mkAppN (mkConst ``Body.lift) #[args[0]!, args[2]!, args[3]!]
  if c == ``BodyImplementation.read then return mkAppN (mkConst ``Body.read) #[args[0]!, args[2]!, args[3]!]
  if c == ``BodyImplementation.bindBody then
    return mkAppN (mkConst ``Body.bind) #[args[0]!, args[2]!, args[3]!, args[8]!, args[9]!]
  if c == ``BodyImplementation.bind then
    return mkAppN (mkConst ``Body.bind) #[args[0]!, args[2]!, args[3]!, ← bodyOf args[6]!, ← mapFun args[7]! bodyOf]
  if c == ``BodyImplementation.of_eq then return ← bodyOf args[6]!
  if c == ``BodyImplementation.dite then
    let α := mkAppN (mkConst ``Body) #[args[0]!, args[2]!]
    return mkAppN (mkConst ``dite [← getLevel α])
      #[α, args[4]!, args[5]!, ← mapFun args[6]! bodyOf, ← mapFun args[7]! bodyOf]
  if c == ``BodyImplementation.mk then return (← unproject args[4]!).headBeta
  if c == ``BodyImplementation.fix then
    let unit := mkConst ``Unit
    let members ← withLocalDeclD `i unit fun i => do mkLambdaFVars #[i] (← mapFun args[5]! bodyOfM)
    return mkAppN (mkConst ``Body.mutual)
      #[args[0]!, unit, mkLambda `_ .default unit args[2]!, mkLambda `_ .default unit args[3]!, members,
        mkConst ``Unit.unit, args[6]!]
  if c == ``BodyImplementation.mutual then
    let members ← mapFun args[6]! fun i => do mapFun (mkApp args[6]! i) bodyOfM
    return mkAppN (mkConst ``Body.mutual) #[args[0]!, args[2]!, args[3]!, args[4]!, members, args[7]!, args[8]!]
  let some next ← unfoldDefinition? e | throwError "no body for {e}"
  bodyOf next

/-- The body of a derivation of a local member `MBodyImpl`. -/
partial def bodyOfM (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if let .letE _ _ v b _ := e then return ← bodyOfM (b.instantiate1 v)
  let args := e.getAppArgs
  let some c := e.getAppFn.constName? | throwError "no local body for {e}"
  -- A member derivation's arguments open with `[σ, call, I, In, Out, target, …]`, a local body's with
  -- `[σ, I, In, Out, …]`; the structure's own parameters are `[σ, I, In, Out, call, target, α, original]`.
  -- Only an `MBodyImpl` combinator has the group's arguments; any other head is unfolded below.
  let group (_ : Unit) := #[args[0]!, args[2]!, args[3]!, args[4]!]
  if c == ``MBodyImpl.lift then return mkAppN (mkConst ``MBody.lift) (group () ++ #[args[6]!, args[7]!])
  if c == ``MBodyImpl.read then return mkAppN (mkConst ``MBody.read) (group () ++ #[args[6]!, args[7]!])
  if c == ``MBodyImpl.call then return mkAppN (mkConst ``MBody.call) (group () ++ #[args[6]!, args[7]!])
  if c == ``MBodyImpl.bindBody then
    return mkAppN (mkConst ``MBody.bind) (group () ++ #[args[6]!, args[7]!, args[12]!, args[13]!])
  if c == ``MBodyImpl.bind then
    return mkAppN (mkConst ``MBody.bind)
      (group () ++ #[args[6]!, args[7]!, ← bodyOfM args[10]!, ← mapFun args[11]! bodyOfM])
  if c == ``MBodyImpl.ofBody then return mkAppN (mkConst ``MBody.ofBody) (group () ++ #[args[6]!, ← bodyOf args[8]!])
  if c == ``MBodyImpl.of_eq then return ← bodyOfM args[10]!
  if c == ``MBodyImpl.dite then
    let α := mkAppN (mkConst ``MBody) (group () ++ #[args[6]!])
    return mkAppN (mkConst ``dite [← getLevel α])
      #[α, args[8]!, args[9]!, ← mapFun args[10]! bodyOfM, ← mapFun args[11]! bodyOfM]
  if c == ``MBodyImpl.mk then return (← unproject args[8]!).headBeta
  let some next ← unfoldDefinition? e | throwError "no local body for {e}"
  bodyOfM next

/-- A `Body` term in which the `body` field of each derivation it names is replaced by that derivation's body. -/
partial def unproject (e : Expr) : MetaM Expr := do
  let hasProj (x : Expr) : Bool :=
    x.containsConst fun n => n == ``BodyImplementation.body || n == ``MBodyImpl.body
  unless hasProj e do return e
  Meta.transform e
    (pre := fun x => do
      if x.isAppOfArity ``BodyImplementation.body 5 then return .done (← bodyOf (x.getArg! 4))
      if x.isAppOfArity ``MBodyImpl.body 9 then return .done (← bodyOfM (x.getArg! 8))
      return if hasProj x then .continue else .done x)

end

/-- The type of an instance's core: `∀ args, Body α`. -/
def coreType (sig key : Expr) : MetaM Expr := do
  forallTelescope (← inferType key) fun xs res => do
    let res ← whnfR res
    mkForallFVars xs (mkAppN (mkConst ``Body) #[sig, res.appArg!])

/-- The type of an instance's recovery: `∀ args, Recovers sourceCall (f args) ((core args).eval …)`. -/
def recoversType (sig call key core : Expr) : MetaM Expr := do
  forallTelescope (← inferType key) fun xs _ => do
    let b := mkAppN core xs
    let run ← mkAppM ``Body.eval #[b, ← mkAppM ``Body.entry #[b]]
    mkForallFVars xs (← mkAppOptM ``Leap.Host.Recovers #[sig, none, call, mkAppN key xs, run])

/-- An instance's implementation from its core and its recovery; while cores are derived, the recovery is not
needed and is left as a placeholder that is never declared. -/
def withPlaceholder {α : Type} (cx : Context) (k : Context → TacticM α) : TacticM α :=
  if cx.recovers then k cx
  else withLocalDeclD `bodyOnlyPlaceholder (mkForall `P .default (mkSort Level.zero) (.bvar 0)) fun ph =>
    k { cx with placeholder := some ph }

def instanceImpl (core : Name) (cx : Context) (keyE : Expr) : MetaM Expr := do
  forallTelescope (← inferType keyE) fun xs _ => do
    let b := mkAppN (mkConst core) xs
    let proof ← if cx.recovers then pure (mkAppN (mkConst (core ++ `recovers)) xs) else do
      let some ph := cx.placeholder | throwError "missing body-only placeholder"
      let ty ← instantiateForall (← recoversType cx.sig cx.call keyE (mkConst core)) xs
      pure (mkApp ph ty)
    mkLambdaFVars xs (← mkAppM ``BodyImplementation.mk #[b, proof])

end bodies

/-- Syntactic abstraction of a closed-in-bvars term `pat` inside `e` without running `isDefEq`. -/
partial def abstractSyntactic (pat : Expr) (e : Expr) : Expr :=
  let patHasFVar := pat.hasFVar
  let rec go (e : Expr) (idx : Nat) : Expr :=
    if e == pat then .bvar idx
    else if patHasFVar && !e.hasFVar then e
    else match e with
    | .app f a => e.updateApp! (go f idx) (go a idx)
    | .lam _ d b _ => e.updateLambdaE! (go d idx) (go b (idx + 1))
    | .forallE _ d b _ => e.updateForallE! (go d idx) (go b (idx + 1))
    | .letE _ t v b _ => e.updateLetE! (go t idx) (go v idx) (go b (idx + 1))
    | .mdata _ b => e.updateMData! (go b idx)
    | .proj _ _ b => e.updateProj! (go b idx)
    | _ => e
  go e 0

/-- Whether the match `body` reduces once its discriminant `d` is any constructor of its type. -/
def splitsByConstructor (body d : Expr) : MetaM Bool := do
  let dType ← whnf (← inferType d)
  let .const ind us := dType.getAppFn | return false
  let .inductInfo info ← getConstInfo ind | return false
  let params := dType.getAppArgs
  let srcFun := mkLambda `x .default dType (abstractSyntactic d body)
  info.ctors.allM fun ctor => do
    forallTelescope (← instantiateForall (← inferType (mkConst ctor us)) (params.extract 0 info.numParams)) fun fields _ => do
      let value := mkAppN (mkConst ctor us) (params.extract 0 info.numParams ++ fields)
      return (← reduceRecMatcher? (mkApp srcFun value).headBeta).isSome

/-- Whether `e` contains any `cx.reaching` constant that returns `Result` (never a dictionary) outside a
constructor application, so `specialize` can never eliminate it. -/
partial def hasDirectReaching (env : Environment) (cx : Context) (e : Expr) : Bool :=
  let head := e.getAppFn
  match head with
  | .const c _ =>
    if cx.reaching.contains c && (env.find? c).any (fun ci => returnsResult ci.type) then true
    else if (env.find? c).any (·.isCtor) then false
    else e.getAppArgs.any (hasDirectReaching env cx)
  | .lam _ _ b _ => hasDirectReaching env cx b
  | .letE _ _ v b _ => hasDirectReaching env cx v || hasDirectReaching env cx b
  | .mdata _ x => hasDirectReaching env cx x
  | .proj _ _ x => hasDirectReaching env cx x
  | _ => if e.isApp then hasDirectReaching env cx head || e.getAppArgs.any (hasDirectReaching env cx) else false

def applyRule (cx : Context) (c : Name) (body : Expr) (args : Array Expr) (rules : Array Name)
    (goal : MVarId) : MetaM Unit := do
  let env ← getEnv
  let argKeys ← args.mapM fun a => do
    if a.hasFVar || a.hasMVar then return none
    return some (← normKey a)
  let compatible (rKeys : Array (Option Expr)) : Bool :=
    if rKeys.size != argKeys.size then true
    else !(argKeys.zip rKeys).any fun (ak, rk) =>
      match ak, rk with
      | some a, some r => keyDisjoint env a r
      | _, _ => false
  let mut applying := #[]
  for r in rules do
    for (inst, rKeys) in ← instantiationsWithKeys r do
      unless compatible rKeys do continue
      let s ← saveState
      if (← applyBody goal inst) then
        let sAfter ← saveState
        applying := applying.push (r, inst, sAfter)
      s.restore
  if applying.size > 1 then
    let owner := (← cx.owner.get).replacePrefix `Kernel .anonymous |>.toString.replace "." "_"
    let named := applying.filter fun (r, _, _) => r.getString!.endsWith owner
    if named.size == 1 then applying := named
  if applying.size > 1 then
    let scored ← applying.filterMapM fun (r, inst, sAfter) => do
      try return (← nameScore inst args).map ((r, inst, sAfter), ·)
      catch e => throwError "naming {r}: {e.toMessageData}"
    let best := scored.foldl (fun m (_, n) => max m n) 0
    let named := scored.filter (·.2 == best) |>.map (·.1)
    if named.size == 1 then applying := named
  match applying with
  | #[(_, _, sAfter)] => sAfter.restore
  | #[] => throwError "no rule for {c} applies to {body} : {← inferType body}, with arguments {← args.mapM fun a => inferType a}"
  | _ =>
    let names ← args.filterMapM fun a => if a.isFVar then some <$> a.fvarId!.getUserName else pure none
    throwError "{applying.size} rules for {c} apply to {body} (local arguments {names}): {applying.map (·.1)}"

def countHeadForalls : Expr → Nat
  | .forallE _ _ b _ => 1 + countHeadForalls b
  | _ => 0

def implPrefix (impl : Name) (ty : Expr) : Array Expr :=
  let a := ty.getAppArgs
  if impl == ``Leap.Host.Occurrence.MBodyImpl then
    #[a[0]!, a[4]!, a[1]!, a[2]!, a[3]!, a[5]!]
  else
    #[a[0]!, a[1]!]

def implType (impl : Name) (ty : Expr) (α orig : Expr) : Expr :=
  let a := ty.getAppArgs
  if impl == ``Leap.Host.Occurrence.MBodyImpl then
    mkAppN ty.getAppFn #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, α, orig]
  else
    mkAppN ty.getAppFn #[a[0]!, a[1]!, α, orig]

def mkImplLift (impl : Name) (ty : Expr) : Expr :=
  let a := ty.getAppArgs
  mkAppN (mkConst (impl ++ `lift)) (implPrefix impl ty ++ #[a[a.size - 2]!, a[a.size - 1]!])

def mkImplOfEq (impl : Name) (ty : Expr) (o₁ o₂ h b : Expr) : Expr :=
  let a := ty.getAppArgs
  mkAppN (mkConst (impl ++ `of_eq)) (implPrefix impl ty ++ #[a[a.size - 2]!, o₁, o₂, h, b])

def mkImplDite (impl : Name) (ty : Expr) (c inst t e : Expr) : Expr :=
  let a := ty.getAppArgs
  mkAppN (mkConst (impl ++ `dite)) (implPrefix impl ty ++ #[a[a.size - 2]!, a[a.size - 1]!, c, inst, t, e])

/-- Certify each ordinary recovery bind once its children have been derived. -/
def mkImplBind (recovers : Bool) (impl : Name) (ty : Expr) (α β first next f g : Expr) : MetaM Expr := do
  let args := implPrefix impl ty ++ #[α, β, first, next, f, g]
  unless recovers do
    return mkAppN (mkConst (impl ++ `bind)) args
  let project := if impl == ``Leap.Host.Occurrence.MBodyImpl then bodyOfM else bodyOf
  let left ← project f
  let right ← mapFun (← instantiateMVars g) project
  let bind := mkAppN (mkConst (impl ++ `bindBody)) args
  return mkApp4 bind left right (← mkEqRefl left) (← mapFun right mkEqRefl)

def handleEqRec (impl : Name) (ty body : Expr) (args : Array Expr) (goal : MVarId)
    (deriveFn : MVarId → TacticM Unit) : TacticM Bool := do
  let constant ← lambdaTelescope args[2]! fun xs b => do
    let b ← Core.betaReduce (← instantiateMVars b)
    return xs.size == 2 && !xs.any fun x => b.containsFVar x.fvarId!
  unless constant do return false
  let extra := args.extract 6 args.size
  let eq ← match extra with
    | #[] => mkAppM ``Leap.Host.Occurrence.eqRec_const #[args[3]!, args[5]!]
    | #[x] => mkAppM ``Leap.Host.Occurrence.eqRec_const_apply #[args[3]!, args[5]!, x]
    | _ => throwError "a cast applied to {extra.size} arguments: {body}"
  let next := (mkAppN args[3]! extra).headBeta
  let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! next)
  goal.assign (mkImplOfEq impl ty body next eq sub)
  deriveFn sub.mvarId!
  return true

def handleBackLet (cx : Context) (impl : Name) (ty body : Expr) (goal : MVarId)
    (deriveFn : MVarId → TacticM Unit) : TacticM Bool := do
  let some rules := cx.rules.get? ``Aeneas.Std.Result.ok | return false
  let v := body.letValue!
  let okv ← mkAppM ``Aeneas.Std.Result.ok #[v]
  let readType ← if impl == ``Leap.Host.Occurrence.MBodyImpl then
      pure (mkAppN ty.getAppFn (ty.getAppArgs.extract 0 6 ++ #[← inferType v, okv]))
    else mkAppM ``Leap.Host.Occurrence.BodyImplementation #[cx.call, okv]
  let mut found := #[]
  for r in rules do
    for inst in ← instantiations r do
      let m ← mkFreshExprMVar readType
      let s ← saveState
      if (← applyBody m.mvarId! inst) then found := found.push (← instantiateMVars m)
      else s.restore
  if found.size == 1 then
    let k := Expr.lam body.letName! body.letType! body.letBody! .default
    let bound ← mkAppM ``Aeneas.Std.bind #[okv, k]
    let eq ← mkAppM ``Eq.symm #[← mkAppM ``Aeneas.Std.bind_ok #[v, k]]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! bound)
    goal.assign (← mkAppM (impl ++ `of_eq) #[eq, m])
    let subs ← m.mvarId!.apply (← mkConstWithFreshMVarLevels (impl ++ `bind))
    let [first, rest] := subs | throwError "bind of {bound}"
    first.assign found[0]!
    deriveFn rest
    return true
  if found.size > 1 then throwError "{found.size} rules apply to {v}"
  return false

def handleIte (cx : Context) (impl : Name) (ty body head : Expr) (args : Array Expr) (goal : MVarId)
    (deriveFn : MVarId → TacticM Unit) : TacticM Unit := do
  if marked cx args[1]! then throwError "host instruction in branch condition: {body}"
  let (α, c, inst, t, e) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
  let dep := head.isConstOf ``dite
  let mut subs := #[]
  let mut branches := #[]
  for (pos, hyp) in [(true, c), (false, mkNot c)] do
    let (branch, m) ← withLocalDeclD `h hyp fun h => do
      let value := if pos then (if dep then mkApp t h else t) else (if dep then mkApp e h else e)
      let eq ← mkAppOptM (if dep then (if pos then ``dite_eq_left else ``dite_eq_right) else (if pos then ``ite_eq_left else ``ite_eq_right))
        #[c, inst, h, α, t, e]
      let next := value.headBeta
      let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! next)
      return (← mkLambdaFVars #[h] (mkImplOfEq impl ty body next eq m), m.mvarId!)
    subs := subs.push m
    branches := branches.push branch
  goal.assign (mkImplDite impl ty c inst branches[0]! branches[1]!)
  for sub in subs do deriveFn sub

/-- A match on `d`: the `casesOn` of `d`'s type, whose body is the `casesOn` of the cases' bodies and whose recovery
is the `casesOn` of theirs. -/
def deriveCases (recovers : Bool) (deriveFn : Option Local → MVarId → TacticM Unit) (loc : Option Local) (goal : MVarId) (ty body d : Expr) : TacticM Unit := do
  let dType ← whnf (← inferType d)
  let .const ind us := dType.getAppFn | throwError "match on {d} : {dType}"
  let .inductInfo info ← getConstInfo ind | throwError "match on {d} : {dType}"
  unless info.numIndices == 0 do throwError "match on an indexed family {dType}"
  let params := dType.getAppArgs
  let implArgs := ty.getAppArgs
  let prefixArgs := implArgs.pop
  let impl := ty.getAppFn
  let mk := mkConst ((impl.constName! ++ `mk)) impl.constLevels!
  let bodyField := mkConst ((impl.constName! ++ `body)) impl.constLevels!
  let recoversField := mkConst ((impl.constName! ++ `recovers)) impl.constLevels!
  let srcFun := mkLambda `x .default dType (abstractSyntactic d body)
  -- The cases, each derived at its constructor, keeping each case's original expression to avoid re-inferring `alt`.
  let mut alts := #[]
  let mut origs := #[]
  let mut arities := #[]
  for ctor in info.ctors do
    let (alt, orig, arity) ← forallTelescope (← instantiateForall (← inferType (mkConst ctor us)) params) fun fields _ => do
      let value := mkAppN (mkConst ctor us) (params ++ fields)
      let origE := (mkApp srcFun value).headBeta
      let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! origE)
      deriveFn loc sub.mvarId!
      pure (← mkLambdaFVars fields (← instantiateMVars sub), ← mkLambdaFVars fields origE, fields.size)
    alts := alts.push alt
    origs := origs.push orig
    arities := arities.push arity
  let bodyType :=
    if impl.isConstOf ``Leap.Host.Occurrence.MBodyImpl then
      mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[prefixArgs[0]!, prefixArgs[1]!, prefixArgs[2]!, prefixArgs[3]!, prefixArgs[6]!]
    else
      mkApp2 (mkConst ``Leap.Host.Occurrence.Body) prefixArgs[0]! prefixArgs[2]!
  let casesOn := mkCasesOnName ind
  let elimWithLevel (level : Level) (motive : Expr) (major : Expr) (minors : Array Expr) : MetaM Expr := do
    let levels := if (← getConstInfo casesOn).levelParams.length > us.length then level :: us else us
    return mkAppN (mkConst casesOn levels) (params ++ #[motive, major] ++ minors)
  let bodyLevel ← getLevel bodyType
  let elim := elimWithLevel bodyLevel
  let rec fieldAux (proj : Expr) (alt orig : Expr) : Nat → MetaM Expr
    | 0 => do
      let args := prefixArgs ++ #[orig, alt]
      if recovers then
        let b ← if impl.isConstOf ``Leap.Host.Occurrence.MBodyImpl then bodyOfM alt else bodyOf alt
        if proj == bodyField then return b
        let bridge := mkAppN (mkConst (impl.constName! ++ `recoversBody)) args
        return mkApp2 bridge b (← mkEqRefl b)
      return mkAppN proj args
    | n + 1 =>
      match alt, orig with
      | .lam nm d ba bi, .lam _ _ bo _ =>
        withLocalDecl nm bi d fun x => do
          mkLambdaFVars #[x] (← fieldAux proj (ba.instantiate1 x) (bo.instantiate1 x) n)
      | _, _ => do
        let .forallE nm d _ bi ← whnf (← inferType alt) | throwError "not a function: {alt}"
        withLocalDecl nm bi d fun x => do
          mkLambdaFVars #[x] (← fieldAux proj (mkApp alt x).headBeta (mkApp orig x).headBeta n)
  let mut bodyAlts := #[]
  let mut proofAlts := #[]
  for i in [0:alts.size] do
    bodyAlts := bodyAlts.push (← fieldAux bodyField alts[i]! origs[i]! arities[i]!)
    proofAlts := proofAlts.push (← fieldAux recoversField alts[i]! origs[i]! arities[i]!)
  let bodyMotive := mkLambda `x .default dType bodyType
  let bodyFn ← withLocalDeclD `x dType fun x => do mkLambdaFVars #[x] (← elim bodyMotive x bodyAlts)
  -- The cases' bodies are bound once: the recovery's motive names them through `B`, so a nested split's body is not
  -- copied into every enclosing motive.
  let mkType := (← getConstInfo mk.constName!).instantiateTypeLevelParams mk.constLevels!
  let value ← withLetDecl `B (← mkArrow dType bodyType) bodyFn fun B => do
    let proofMotive ← withLocalDeclD `x dType fun x => do
      let src := (mkApp srcFun x).headBeta
      mkLambdaFVars #[x] (← instantiateForall mkType (prefixArgs ++ #[src, mkApp B x])).bindingDomain!
    let proof ← elimWithLevel Level.zero proofMotive d proofAlts
    mkLetFVars #[B] (mkAppN mk (prefixArgs ++ #[body, mkApp B d, proof]))
  goal.assign value


/-- A single `partial_fixpoint` instance, through `BodyImplementation.fix` over its tupled arguments. -/
def fixBody (deriveFn : Option Local → MVarId → TacticM Unit) (cx : Context) (f : Name) (key : Expr) (goal : MVarId) : TacticM Unit := do
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
  let (arity, A, out, F) ← tupled key
  forallTelescope (← inferType key) fun xs _ => do
    let I := mkConst ``Unit
    let In := mkLambda `_ .default I A
    let Out := mkLambda `_ .default I out
    let target := mkLambda `_ .default I F
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[cx.sig, I, In, Out, cx.call, target, out, mkApp F p |>.headBeta])
    let member ← mkFreshExprMVar memberType
    let loc : Local := { keys := #[key], keyNames := ({} : NameSet).insert key.getAppFn.constName!, call := fun _ vs => do
      pure (mkAppN (mkConst ``Leap.Host.Occurrence.MBodyImpl.call)
        #[cx.sig, cx.call, I, In, Out, target, mkConst ``Unit.unit, ← tuple vs]) }
    let remaining ← Tactic.run member.mvarId! do
      let (p, g) ← (← getMainGoal).intro1P
      g.withContext do
        let eq := mkAppN (mkConst eqn key.getAppFn.constLevels!) (key.getAppArgs ++ (← untuple arity (.fvar p)))
        let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
        let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
          #[cx.sig, I, In, Out, cx.call, target, out, rhs])
        g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq
          #[cx.sig, cx.call, I, In, Out, target, out, lhs, rhs, eq, m])
        deriveFn loc m.mvarId!
    unless remaining.isEmpty do throwError "unsolved member goals for {f}"
    let body ← mkAppOptM ``Leap.Host.Occurrence.BodyImplementation.fix
      #[cx.sig, cx.call, A, out, F, ← instantiateMVars member, ← tuple xs]
    goal.assign (← mkLambdaFVars xs body)


/-- A mutual block of monomorphic `partial_fixpoint`s, through `BodyImplementation.mutual` indexed by `Fin n`. Cores:
the block's argument and result families `Body.f₀.{In, Out}`, each member's local body `Body.fⱼ.member`, their family
`Body.f₀.members`, and each member's `Body.fⱼ`, the block at its index. Recoveries: the block's `Body.f₀.target`, each
local body's `Body.fⱼ.member.recovers`, and each member's `Body.fⱼ.recovers`. -/
def mutualBodies (deriveFn : Context → Option Local → MVarId → TacticM Unit) (cx : Context) (fs : Array Name) : TacticM Unit := do
  let keys := fs.map (Expr.const · [])
  for key in keys do cx.pending.modify (·.insert key)
  let shapes ← keys.mapM fun k => tupled k
  let n := fs.size
  let base := bodyNs cx.inst ++ fs[0]!
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let typeFamily ← mkArrow I (mkSort Level.one)
  unless cx.recovers do
    declare (base ++ `In) typeFamily (finTypeFamily n (shapes.map (·.2.1)))
    declare (base ++ `Out) typeFamily (finTypeFamily n (shapes.map (·.2.2.1)))
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let targetMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp In i) (← mkAppM ``Aeneas.Std.Result #[mkApp Out i]))
  let targetType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp targetMotive i).headBeta
  let targetFamily ← finFamily n targetMotive (shapes.map (·.2.2.2))
  let target ← if cx.recovers then do
      declare (base ++ `target) targetType targetFamily
      pure (mkConst (base ++ `target))
    else pure targetFamily
  let keyNames := fs.foldl (·.insert ·) ({} : NameSet)
  let loc : Local := { keys, keyNames, call := fun j vs => do
    mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.call #[cx.sig, cx.call, I, In, Out, target, ← finLit n j, ← tuple vs] }
  let mut memberRecovers := #[]
  for j in [0:n] do
    let f := fs[j]!
    let (arity, A, out, F) := shapes[j]!
    let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[cx.sig, I, In, Out, cx.call, target, out, (mkApp F p).headBeta])
    let outer ← cx.owner.get
    cx.owner.set f
    let localName := bodyNs cx.inst ++ f ++ `member
    withLCtx {} {} do withPlaceholder cx fun cx => do
      let member ← mkFreshExprMVar memberType
      let remaining ← Tactic.run member.mvarId! do
        let (p, g) ← (← getMainGoal).intro1P
        g.withContext do
          let eq := mkAppN (mkConst eqn []) (← untuple arity (.fvar p))
          let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
          let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
            #[cx.sig, I, In, Out, cx.call, target, out, rhs])
          g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq
            #[cx.sig, cx.call, I, In, Out, target, out, lhs, rhs, eq, m])
          let mId ← match ← openHelperOf? f with
            | some openName =>
              unless rhs.getAppFn.isConstOf openName do
                throwError "expected unfolding RHS of {f} to call {openName}, got {rhs}"
              let some openVal := ((← getEnv).find? openName).bind (·.value?)
                | throwError "{openName} has no definition"
              let next := (mkAppN openVal rhs.getAppArgs).headBeta
              m.mvarId!.change (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
                #[cx.sig, I, In, Out, cx.call, target, out, next]) (checkDefEq := false)
            | none => pure m.mvarId!
          deriveFn cx loc mId
      unless remaining.isEmpty do throwError "unsolved member goals for {f}"
      let member ← instantiateMVars member
      cx.owner.set outer
      if cx.recovers then
        let (type, value) ← withLocalDeclD `p A fun p => do
          let recovers ← mkAppM ``Leap.Host.Occurrence.MBodyImpl.recovers #[mkApp member p]
          let ty ← inferType recovers
          let stated := mkAppN ty.getAppFn (ty.getAppArgs.set! (ty.getAppNumArgs - 1) (mkApp (mkConst localName) p))
          pure (← mkForallFVars #[p] stated, ← mkLambdaFVars #[p] recovers)
        declareTheorem (localName ++ `recovers) type value
      else
        let type ← withLocalDeclD `p A fun p => do
          mkForallFVars #[p] (mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[cx.sig, I, In, Out, out])
        let value ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (← bodyOfM (mkApp member p))
        declareBody localName type value
        declare (bodyNs cx.inst ++ f ++ `index) I (← finLit n j)
    if cx.recovers then
      memberRecovers := memberRecovers.push (mkConst (localName ++ `recovers))
  let membersMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
      mkForallFVars #[x] (mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[cx.sig, I, In, Out, mkApp Out i]))
  let membersType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp membersMotive i).headBeta
  let members := mkConst (base ++ `members)
  unless cx.recovers do
    declare (base ++ `members) membersType (← finFamily n membersMotive (fs.map (mkConst <| bodyNs cx.inst ++ · ++ `member)))
  -- The members' recoveries as one family over the block's indices.
  let hrec ← if cx.recovers then do
      let first ← inferType (mkConst (bodyNs cx.inst ++ fs[0]! ++ `member ++ `recovers))
      let P ← forallTelescope first fun _ ty => pure ty.getAppArgs[4]!
      let motive ← withLocalDeclD `i I fun i => do
        mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
          mkForallFVars #[x] (mkAppN (mkConst ``Leap.Host.Occurrence.MBodyRecovers)
            #[cx.sig, I, In, Out, P, target, mkApp Out i, mkApp (mkApp target i) x, mkApp (mkApp members i) x]))
      let hrecTy ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp motive i).headBeta
      let hrecVal ← finFamily n motive memberRecovers
      declareTheorem (base ++ `members ++ `recovers) hrecTy hrecVal
      pure (some (mkConst (base ++ `members ++ `recovers)))
    else pure none
  for j in [0:n] do
    let key := keys[j]!
    let core := bodyNs cx.inst ++ fs[j]!
    withLCtx {} {} do
      if cx.recovers then
        let value ← forallTelescope (← inferType key) fun xs _ => do
          mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.Body.mutual_recovers
            #[members, hrec.get!, ← finLit n j, ← tuple xs])
        declareTheorem (core ++ `recovers) (← recoversType cx.sig cx.call key (mkConst core)) value
      else
        let value ← forallTelescope (← inferType key) fun xs _ => do
          mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.Body.mutual #[members, ← finLit n j, ← tuple xs])
        declareBody core (← coreType cx.sig key) value
        modifyEnv (coreExt.addEntry · ((cx.inst, key), core))

mutual

partial def derive (cx : Context) (loc : Option Local) (goal : MVarId) : TacticM Unit := do
  try deriveStep cx loc goal
  catch e =>
    let msg ← e.toMessageData.toString
    if msg.startsWith "unknown free variable" then
      throwError "{msg} while deriving {← goal.withContext do ppGoal goal}"
    throw e

partial def deriveStep (cx : Context) (loc : Option Local) (goal : MVarId) : TacticM Unit :=
  goal.withContext do
    let ty0 ← instantiateMVars (← goal.getType)
    let ty ← if ty0.isForall || (implementationName ty0).isSome then pure ty0 else whnf ty0
    if ty.isForall then
      let (_, sub) ← goal.intro1P
      return ← derive cx loc sub
    let some impl := implementationName ty | throwError "expected a host implementation, got {ty}"
    let body := ty.appArg!.headBeta
    if body != ty.appArg! then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! body) (checkDefEq := false))
    let lift := do
      goal.assign (mkImplLift impl ty)
    let writesBack ← appliesGetMutBack body
    let hasLoc := loc.any fun l => l.hasCall body
    let isMarked := marked cx body || writesBack || hasLoc
    if !isMarked then return ← lift
    let head0 := body.getAppFn
    let (isCompound, matcherOpt) ← do
      if body.isLet || head0.isConstOf ``Bind.bind || head0.isConstOf ``Aeneas.Std.bind || head0.isConstOf ``Aeneas.Std.uncurry then
        pure (true, none)
      else if (head0.isConstOf ``ite || head0.isConstOf ``dite) && body.getAppNumArgs ≥ 2 then
        pure (!marked cx (body.getArg! 1), none)
      else if let some m ← matchMatcherApp? body (alsoCasesOn := true) then
        pure (!m.discrs.any (marked cx), some m)
      else pure (false, none)
    if !isCompound && !hasLoc && !writesBack && !hasDirectReaching (← getEnv) cx body then
      let special ← specialize cx body
      if !marked cx special then
        let specialTy := mkApp ty.appFn! special
        let g ← goal.change specialTy
        g.assign (mkImplLift impl specialTy)
        return
    let head := body.getAppFn
    let args := body.getAppArgs
    if let .const c us := head then
      if let some l := loc then
        if l.keyNames.contains c then
          if let some j := l.keys.findIdx? (·.getAppFn.constName! == c) then
            let key := l.keys[j]!
            let n := key.getAppNumArgs
            unless (← isDefEq (mkAppN head (args.extract 0 n)) key) do throwError "recursive call at another instance: {body}"
            let call ← l.call j (args.extract n args.size)
            goal.assign call
            return
      if let some rules := cx.rules.get? c then
        return ← applyRule cx c body args rules goal
      if c == ``Eq.rec && args.size ≥ 6 then
        if ← handleEqRec impl ty body args goal (derive cx loc) then return
      if let some next ← reduceProjection body then
        return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
      let structural := [``Bind.bind, ``Aeneas.Std.bind, ``Aeneas.Std.uncurry, ``ite, ``dite]
      if !kernelName c && !structural.contains c && (← getConstInfo c).isDefinition && !(← isMatcher c) &&
          !(← isFixpoint c) then
        if let some next ← unfoldDefinition? body then
          return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
      if !structural.contains c && (← getConstInfo c).isDefinition && !(← isMatcher c) &&
          !isCasesOnRecursor (← getEnv) c then
        let n ← staticArity head
        if args.size < n then throwError "partial application {body}"
        let static := args.extract 0 n
        let dynamic := args.extract n args.size
        if dynamic.any (marked cx) then throwError "nested host instruction at {body}"
        let ofGroup := loc.any fun l => static.any fun a => l.hasCall a
        if ofGroup then
          if ← isFixpoint c then throwError "recursive {c} at a dictionary of its caller's group: {body}"
          let some next ← unfoldDefinition? body | throwError "cannot unfold {c}"
          return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
        let key ← instantiateMVars (mkAppN head static)
        let core ← ensureCore cx c us static
        if countHeadForalls (← getConstInfo core).type == dynamic.size then
          let tyArgs := ty.getAppArgs
          let α := tyArgs[tyArgs.size - 2]!
          let b := mkAppN (mkConst core) dynamic
          let proof ← if cx.recovers then pure (mkAppN (mkConst (core ++ `recovers)) dynamic) else do
            let some ph := cx.placeholder | throwError "missing body-only placeholder"
            let evalB := mkAppN (mkConst ``Leap.Host.Occurrence.Body.eval)
              #[cx.sig, α, b, mkAppN (mkConst ``Leap.Host.Occurrence.Body.entry) #[cx.sig, α, b]]
            let recTy := mkAppN (mkConst ``Leap.Host.Recovers) #[cx.sig, α, cx.call, body, evalB]
            pure (mkApp ph recTy)
          let bodyImpl := mkAppN (mkConst ``Leap.Host.Occurrence.BodyImplementation.mk)
            #[cx.sig, cx.call, α, body, b, proof]
          if impl == ``Leap.Host.Occurrence.MBodyImpl then
            goal.assign (mkAppN (mkConst ``Leap.Host.Occurrence.MBodyImpl.ofBody)
              (implPrefix impl ty ++ #[α, body, bodyImpl]))
          else
            goal.assign bodyImpl
        else
          unless (← applyBody goal (← instanceImpl core cx key)) do
            throwError "the core {core} does not implement {body}"
        return
    if (head.isConstOf ``Aeneas.Std.bind && args.size == 4) ||
        (head.isConstOf ``Bind.bind && args.size == 6) then
      let (α, β, first, next) := if args.size == 4 then (args[0]!, args[1]!, args[2]!, args[3]!)
        else (args[2]!, args[3]!, args[4]!, args[5]!)
      let sub1 ← mkFreshExprSyntheticOpaqueMVar (implType impl ty α first)
      let binderName := if next.isLambda then next.bindingName! else `a
      let sub2Ty := mkForall binderName .default α (implType impl ty β (mkApp next (.bvar 0)))
      let sub2 ← mkFreshExprSyntheticOpaqueMVar sub2Ty
      derive cx loc sub1.mvarId!
      derive cx loc sub2.mvarId!
      goal.assign (← mkImplBind cx.recovers impl ty α β first next sub1 sub2)
      return
    if head.isConstOf ``Bind.bind || head.isConstOf ``Aeneas.Std.bind then
      let subs ← goal.apply (← mkConstWithFreshMVarLevels (impl ++ `bind))
      for sub in subs do derive cx loc sub
      return
    if head.isConstOf ``Aeneas.Std.uncurry && args.size ≥ 5 then
      let rec prodDepth (e : Expr) : Nat → Nat
        | 0 => 0
        | n + 1 => if e.isAppOfArity ``Prod 2 then 1 + prodDepth (e.getArg! 1) n else 0
      let (fst, snd) :=
        if prodDepth args[1]! 16 < 16 then
          let us := head.constLevels!
          (mkApp3 (mkConst ``Prod.fst [us[0]!, us[1]!]) args[0]! args[1]! args[4]!,
           mkApp3 (mkConst ``Prod.snd [us[0]!, us[1]!]) args[0]! args[1]! args[4]!)
        else
          (.proj ``Prod 0 args[4]!, .proj ``Prod 1 args[4]!)
      let next := (mkAppN (mkApp2 args[3]! fst snd) (args.extract 5 args.size)).headBeta
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
    if head.isConstOf ``Aeneas.Std.uncurry then
      let some next ← unfoldDefinition? body | throwError "failed to open tuple continuation"
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
    let backLet ← if body.isLet then
        pure (body.letValue!.getAppFn.isFVar || (← appliesBackFn body.letValue!)) else pure false
    if backLet then
      if ← handleBackLet cx impl ty body goal (derive cx loc) then return
    if body.isLet then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! (body.letBody!.instantiate1 body.letValue!)) (checkDefEq := false))
    if let some m := matcherOpt then
      if m.discrs.any (marked cx) then throwError "host instruction in match discriminant: {body}"
      if m.discrs.size == 1 && m.alts.size == 1 then
        let d := m.discrs[0]!
        let dty ← whnf (← inferType d)
        if let .const tn us := dty.getAppFn then
          if isStructure (← getEnv) tn then
            let ctor := getStructureCtor (← getEnv) tn
            let env ← getEnv
            let projs ← (getStructureFields env tn).mapM fun field =>
              match getProjFnForField? env tn field with
              | some projFn =>
                if (env.find? projFn).any (·.levelParams.length == us.length) then
                  pure (mkAppN (mkConst projFn us) (dty.getAppArgs.push d))
                else
                  mkProjection d field
              | none => mkProjection d field
            let eta := mkAppN (mkConst ctor.name us) (dty.getAppArgs ++ projs)
            let margs := args.set! (m.numParams + 1) eta
            if let some next ← reduceRecMatcher? (mkAppN head margs) then
              return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
    if let some next ← reduceRecMatcher? body then
      return ← derive cx loc (← goal.change (mkApp ty.appFn! next) (checkDefEq := false))
    if let some m := matcherOpt then
      if let some d := m.discrs[0]? then
        if (← isMatcher head.constName!) && !(← splitsByConstructor body d) then
          let .const c us := head | throwError "a match without a matcher head: {body}"
          let next := (mkAppN (← instantiateValueLevelParams (← getConstInfo c) us) args).headBeta
          let m ← mkFreshExprSyntheticOpaqueMVar (mkApp ty.appFn! next)
          goal.assign (← mkExpectedTypeHint m (← goal.getType))
          return ← derive cx loc m.mvarId!
        return ← deriveCases cx.recovers (derive cx) loc goal ty body d
    unless head.isConstOf ``ite || head.isConstOf ``dite do
      let detail ← match head with
        | .const c _ => pure m!" {c}, definition {(← getConstInfo c).isDefinition}, matcher {← isMatcher c}, {args.size} arguments{if c == ``Eq.rec then m!", motive {args[2]!}" else m!""}"
        | _ => pure m!""
      throwError "unsupported host call in {body} (head {head.ctorName}{detail})"
    handleIte cx impl ty body head args goal (derive cx loc)

/-- The core of `f` at its static arguments, declared on first use; or, in a recovery module, its recovery. -/
partial def ensureCore (cx : Context) (f : Name) (us : List Level) (static : Array Expr) : TacticM Name := do
  let key ← instantiateMVars (mkAppN (.const f us) static)
  if key.hasMVar || key.hasFVar || key.hasLevelParam then throwError "open instance {key}"
  let known := (coreExt.getState (← getEnv))[(cx.inst, key)]?
  if let some n := known then
    if !cx.recovers || (← getEnv).contains (n ++ `recovers) then return n
  else if cx.recovers then throwError "no core for {key}"
  if (← cx.pending.get).contains key then throwError "{f} is mutually recursive with an instance in progress"
  cx.pending.modify (·.insert key)
  let outer ← cx.owner.get
  cx.owner.set f
  let module ← getMainModule
  let suffix := if cx.inst == `Generated then Name.anonymous else module
  let nm := known.getD (if static.isEmpty then bodyNs cx.inst ++ f
    else bodyNs cx.inst ++ f ++ .mkSimple s!"i{hash key}" ++ suffix)
  let info ← getConstInfo f
  let group ← mutualGroupOf f
  if group.size > 1 then
    unless static.isEmpty do throwError "generic mutual block {group}"
    mutualBodies derive cx group
    cx.owner.set outer
    let some n := (coreExt.getState (← getEnv))[(cx.inst, key)]? | throwError "mutual block {group} misses {f}"
    return n
  withLCtx {} {} do withPlaceholder cx fun cx => do
    let type ← forallTelescope (← inferType key) fun xs _ => do
      mkForallFVars xs (← mkAppM ``Leap.Host.Occurrence.BodyImplementation #[cx.call, mkAppN key xs])
    let mvar ← mkFreshExprMVar type
    unless info.value?.isSome do throwError "{f} has no definition"
    if ← isFixpoint f then
      fixBody (derive cx) cx f key mvar.mvarId!
    else
      let remaining ← Tactic.run mvar.mvarId! do
        let goal ← getMainGoal
        let (_, goal) ← goal.intros
        goal.withContext do
          let ty ← whnf (← goal.getType)
          -- A static (`@[irreducible]` in the extraction, like the pool's `CHECKERS`) unfolds too.
          let some next ← withTransparency .all (unfoldDefinition? ty.appArg!) | throwError "cannot unfold {f}"
          derive cx none (← withTransparency .all (goal.change (mkApp ty.appFn! next)))
      unless remaining.isEmpty do throwError "unsolved body goals for {f}"
    let implementation ← instantiateMVars mvar
    if cx.recovers then
      let value ← forallTelescope (← inferType key) fun xs _ => do
        let impl := mkAppN implementation xs
        let core := mkAppN (mkConst nm) xs
        let recovery ← mkAppM ``Leap.Host.Occurrence.BodyImplementation.recovers #[impl]
        let bridge := mkAppN (mkConst ``Leap.Host.Occurrence.BodyImplementation.recoversBody) recovery.getAppArgs
        mkLambdaFVars xs (mkApp2 bridge core (← mkEqRefl core))
      declareTheorem (nm ++ `recovers) (← recoversType cx.sig cx.call key (mkConst nm)) value
    else
      let value ← forallTelescope (← inferType key) fun xs _ => do
        mkLambdaFVars xs (← bodyOf (mkAppN implementation xs))
      declareBody nm (← coreType cx.sig key) value
      modifyEnv (coreExt.addEntry · ((cx.inst, key), nm))
  cx.owner.set outer
  return nm


end


structure MutualBlockInfo where
  fs : Array Name
  keys : Array Expr
  shapes : Array (Nat × Expr × Expr × Expr)
  targetType : Expr
  targetFamily : Expr

initialize mutualCache : IO.Ref (Std.HashMap (Name × Name × Name) MutualBlockInfo) ← IO.mkRef {}

def getMutualBlockInfo (inst f0 : Name) : MetaM MutualBlockInfo := do
  let env ← getEnv
  let cacheKey := (env.mainModule, inst, f0)
  if let some info := (← mutualCache.get)[cacheKey]? then return info
  let fs ← mutualGroupOf f0
  let keys := fs.map (Expr.const · [])
  let shapes ← keys.mapM fun k => tupled k
  let n := fs.size
  let base := bodyNs inst ++ fs[0]!
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let targetMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp In i) (← mkAppM ``Aeneas.Std.Result #[mkApp Out i]))
  let targetType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp targetMotive i).headBeta
  let targetFamily ← finFamily n targetMotive (shapes.map (·.2.2.2))
  let info : MutualBlockInfo := { fs, keys, shapes, targetType, targetFamily }
  mutualCache.modify (·.insert cacheKey info)
  return info

def mutualSetup (inst f0 : Name) (recovers : Bool) : MetaM Unit := do
  let fs ← mutualGroupOf f0
  let keys := fs.map (Expr.const · [])
  let shapes ← keys.mapM fun k => tupled k
  let n := fs.size
  let base := bodyNs inst ++ fs[0]!
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let typeFamily ← mkArrow I (mkSort Level.one)
  unless recovers do
    declare (base ++ `In) typeFamily (finTypeFamily n (shapes.map (·.2.1)))
    declare (base ++ `Out) typeFamily (finTypeFamily n (shapes.map (·.2.2.1)))
    let In := mkConst (base ++ `In)
    let Out := mkConst (base ++ `Out)
    let targetMotive ← withLocalDeclD `i I fun i => do
      mkLambdaFVars #[i] (← mkArrow (mkApp In i) (← mkAppM ``Aeneas.Std.Result #[mkApp Out i]))
    let targetType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp targetMotive i).headBeta
    let targetFamily ← finFamily n targetMotive (shapes.map (·.2.2.2))
    mutualCache.modify (·.insert ((← getEnv).mainModule, inst, f0) { fs, keys, shapes, targetType, targetFamily })
    return
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let targetMotive ← withLocalDeclD `i I fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp In i) (← mkAppM ``Aeneas.Std.Result #[mkApp Out i]))
  let targetType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp targetMotive i).headBeta
  let targetFamily ← finFamily n targetMotive (shapes.map (·.2.2.2))
  declare (base ++ `target) targetType targetFamily
  mutualCache.modify (·.insert ((← getEnv).mainModule, inst, f0) { fs, keys, shapes, targetType, targetFamily })

def mutualMember (cx : Context) (f0 : Name) (j : Nat) : TacticM Unit := do
  let info ← getMutualBlockInfo cx.inst f0
  let fs := info.fs
  let n := fs.size
  let base := bodyNs cx.inst ++ fs[0]!
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let keyNames := fs.foldl (·.insert ·) ({} : NameSet)
  for key in info.keys do cx.pending.modify (·.insert key)
  let f := fs[j]!
  let (arity, A, out, F) := info.shapes[j]!
  let some eqn ← getUnfoldEqnFor? f (nonRec := true) | throwError "no unfolding equation for {f}"
  let localName := bodyNs cx.inst ++ f ++ `member
  let outer ← cx.owner.get
  cx.owner.set f
  let runWith (cx : Context) (target : Expr) : TacticM Unit := do
    let loc : Local := { keys := info.keys, keyNames, call := fun k vs => do
      pure (mkAppN (mkConst ``Leap.Host.Occurrence.MBodyImpl.call)
        #[cx.sig, cx.call, I, In, Out, target, ← finLit n k, ← tuple vs]) }
    let memberType ← withLocalDeclD `p A fun p => do
      mkForallFVars #[p] (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
        #[cx.sig, I, In, Out, cx.call, target, out, (mkApp F p).headBeta])
    let member ← mkFreshExprMVar memberType
    let remaining ← Tactic.run member.mvarId! do
      let (p, g) ← (← getMainGoal).intro1P
      g.withContext do
        let eq := mkAppN (mkConst eqn []) (← untuple arity (.fvar p))
        let some (_, lhs, rhs) := (← instantiateMVars (← inferType eq)).eq? | throwError "equation of {f}"
        let m ← mkFreshExprMVar (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
          #[cx.sig, I, In, Out, cx.call, target, out, rhs])
        g.assign (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl.of_eq
          #[cx.sig, cx.call, I, In, Out, target, out, lhs, rhs, eq, m])
        let mId ← match ← openHelperOf? f with
          | some openName =>
            unless rhs.getAppFn.isConstOf openName do
              throwError "expected unfolding RHS of {f} to call {openName}, got {rhs}"
            let some openVal := ((← getEnv).find? openName).bind (·.value?)
              | throwError "{openName} has no definition"
            let next := (mkAppN openVal rhs.getAppArgs).headBeta
            m.mvarId!.change (← mkAppOptM ``Leap.Host.Occurrence.MBodyImpl
              #[cx.sig, I, In, Out, cx.call, target, out, next]) (checkDefEq := false)
          | none => pure m.mvarId!
        derive cx loc mId
    unless remaining.isEmpty do throwError "unsolved member goals for {f}"
    let member ← instantiateMVars member
    if cx.recovers then
      let (type, value) ← withLocalDeclD `p A fun p => do
        let recovers ← mkAppM ``Leap.Host.Occurrence.MBodyImpl.recovers #[mkApp member p]
        let ty ← inferType recovers
        let core := mkApp (mkConst localName) p
        let stated := mkAppN ty.getAppFn (ty.getAppArgs.set! (ty.getAppNumArgs - 1) core)
        let recover := mkAppN (mkConst ``Leap.Host.Occurrence.MBodyImpl.recoversBody) recovers.getAppArgs
        let bridge := mkApp2 recover core (← mkEqRefl core)
        pure (← mkForallFVars #[p] stated, ← mkLambdaFVars #[p] bridge)
      declareTheorem (localName ++ `recovers) type value
    else
      let type ← withLocalDeclD `p A fun p => do
        mkForallFVars #[p] (mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[cx.sig, I, In, Out, out])
      let value ← withLocalDeclD `p A fun p => do mkLambdaFVars #[p] (← bodyOfM (mkApp member p))
      declareBody localName type value
      declare (bodyNs cx.inst ++ f ++ `index) I (← finLit n j)
  withLCtx {} {} do withPlaceholder cx fun cx => do
    if cx.recovers then
      runWith cx (mkConst (base ++ `target))
    else
      withLetDecl `target info.targetType info.targetFamily fun t => runWith cx t
  cx.owner.set outer

def mutualMembers (inst f0 : Name) (recovers : Bool) : MetaM Unit := do
  let fs ← mutualGroupOf f0
  let n := fs.size
  let base := bodyNs inst ++ fs[0]!
  let sig := mkConst (`Leap.Host ++ inst ++ `signature)
  let I := mkApp (mkConst ``Fin) (mkNatLit n)
  let In := mkConst (base ++ `In)
  let Out := mkConst (base ++ `Out)
  let members := mkConst (base ++ `members)
  if !recovers then
    let membersMotive ← withLocalDeclD `i I fun i => do
      mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
        mkForallFVars #[x] (mkAppN (mkConst ``Leap.Host.Occurrence.MBody) #[sig, I, In, Out, mkApp Out i]))
    let membersType ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp membersMotive i).headBeta
    declare (base ++ `members) membersType (← finFamily n membersMotive (fs.map (mkConst <| bodyNs inst ++ · ++ `member)))
  else
    let target := mkConst (base ++ `target)
    let first ← inferType (mkConst (bodyNs inst ++ fs[0]! ++ `member ++ `recovers))
    let P ← forallTelescope first fun _ ty => pure ty.getAppArgs[4]!
    let motive ← withLocalDeclD `i I fun i => do
      mkLambdaFVars #[i] (← withLocalDeclD `x (mkApp In i) fun x => do
        mkForallFVars #[x] (mkAppN (mkConst ``Leap.Host.Occurrence.MBodyRecovers)
          #[sig, I, In, Out, P, target, mkApp Out i, mkApp (mkApp target i) x, mkApp (mkApp members i) x]))
    let hrecTy ← withLocalDeclD `i I fun i => do mkForallFVars #[i] (mkApp motive i).headBeta
    let memberRecovers := fs.map (mkConst <| bodyNs inst ++ · ++ `member ++ `recovers)
    let hrecVal ← finFamily n motive memberRecovers
    declareTheorem (base ++ `members ++ `recovers) hrecTy hrecVal

def mutualWrap (inst f0 : Name) (recovers : Bool) (js : Array Nat) : MetaM Unit := do
  let fs ← mutualGroupOf f0
  let n := fs.size
  let base := bodyNs inst ++ fs[0]!
  let sig := mkConst (`Leap.Host ++ inst ++ `signature)
  let call := mkConst (`Leap.Host ++ inst ++ `sourceCall)
  let members := mkConst (base ++ `members)
  let hrec := mkConst (base ++ `members ++ `recovers)
  for j in js do
    let key := Expr.const fs[j]! []
    let core := bodyNs inst ++ fs[j]!
    withLCtx {} {} do
      if recovers then
        let value ← forallTelescope (← inferType key) fun xs _ => do
          mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.Body.mutual_recovers
            #[members, hrec, ← finLit n j, ← tuple xs])
        declareTheorem (core ++ `recovers) (← recoversType sig call key (mkConst core)) value
      else
        let value ← forallTelescope (← inferType key) fun xs _ => do
          mkLambdaFVars xs (← mkAppM ``Leap.Host.Occurrence.Body.mutual #[members, ← finLit n j, ← tuple xs])
        declareBody core (← coreType sig key) value
        modifyEnv (coreExt.addEntry · ((inst, key), core))

end Leap.Host.DeriveBodies

open Leap.Host.DeriveBodies in
/-- Declare the cores of the host instance `I` for the named monomorphic source functions and every instance they
reach. A subterm that reaches a listed refused symbol is never lifted. -/
elab "derive_host_bodies " inst:ident " [" refused:ident,* "]" fs:(ppSpace ident)* : command => liftTermElabM do
  let refused ← refused.getElems.filterMapM fun id => do
    try some <$> realizeGlobalConstNoOverload id catch _ => pure none
  let m := (← getEnv).mainModule
  unless (`LeapRefinement.Host ++ inst.getId ++ `Bodies).isPrefixOf m do
    throwError "derive_host_bodies {inst.getId} runs in {m}, not in a Bodies module of {inst.getId}"
  let cx ← context inst.getId refused false
  if fs.isEmpty then throwError "derive_host_bodies {inst.getId} names no function"
  for f in fs do
    let nm ← realizeGlobalConstNoOverloadWithInfo f
    let info ← getConstInfo nm
    let mvar ← mkFreshExprMVar (mkConst ``Unit)
    let _ ← Tactic.run mvar.mvarId! do
      let _ ← ensureCore cx nm (info.levelParams.map fun _ => Level.zero) #[]
      (← getMainGoal).assign (mkConst ``Unit.unit)

open Leap.Host.DeriveBodies in
/-- Declare the recoveries of the cores `derive_host_bodies` declared for the named functions and their instances. -/
elab "derive_host_recovers " inst:ident " [" refused:ident,* "]" fs:(ppSpace ident)* : command => liftTermElabM do
  let refused ← refused.getElems.filterMapM fun id => do
    try some <$> realizeGlobalConstNoOverload id catch _ => pure none
  let m := (← getEnv).mainModule
  unless (`LeapRefinement.Host ++ inst.getId ++ `Recovers).isPrefixOf m do
    throwError "derive_host_recovers {inst.getId} runs in {m}, not in a Recovers module of {inst.getId}"
  let cx ← context inst.getId refused true
  if fs.isEmpty then throwError "derive_host_recovers {inst.getId} names no function"
  for f in fs do
    let nm ← realizeGlobalConstNoOverloadWithInfo f
    let info ← getConstInfo nm
    let mvar ← mkFreshExprMVar (mkConst ``Unit)
    let _ ← Tactic.run mvar.mvarId! do
      let _ ← ensureCore cx nm (info.levelParams.map fun _ => Level.zero) #[]
      (← getMainGoal).assign (mkConst ``Unit.unit)

open Leap.Host.DeriveBodies in
/-- Realize the unfolding equation of every `partial_fixpoint` of the generated kernel, its models and the Aeneas
standard library whose definitions this module sees, so that the core modules, which may declare nothing that names a
source function, find them imported. -/
elab "realize_unfold_equations" : command => liftTermElabM do
  let env ← getEnv
  for (n, info) in env.constants.map₁.toList do
    unless info.isDefinition && !n.isInternal do continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[idx.toNat]!
    unless m.getRoot ∈ [`Kernel, `KernelModel] || (`Aeneas.Std).isPrefixOf m do continue
    if ← isFixpoint n then
      let _ ← getUnfoldEqnFor? n (nonRec := true)

open Leap.Host.DeriveBodies in
/-- Declare `In`/`Out` (for Bodies) or `target` (for Recovers) for a mutual block. -/
elab "derive_host_mutual_setup " inst:ident f0:ident : command => liftTermElabM do
  let m := (← getEnv).mainModule
  let recovers := (`LeapRefinement.Host ++ inst.getId ++ `Recovers).isPrefixOf m
  unless recovers || (`LeapRefinement.Host ++ inst.getId ++ `Bodies).isPrefixOf m do
    throwError "derive_host_mutual_setup {inst.getId} runs in {m}"
  mutualSetup inst.getId (← realizeGlobalConstNoOverloadWithInfo f0) recovers

open Leap.Host.DeriveBodies in
/-- Derive and declare member `j` of a mutual block in its own command budget. -/
elab "derive_host_mutual_member " inst:ident " [" refused:ident,* "]" f0:ident j:num : command => liftTermElabM do
  let refused ← refused.getElems.filterMapM fun id => do
    try some <$> realizeGlobalConstNoOverload id catch _ => pure none
  let m := (← getEnv).mainModule
  let recovers := (`LeapRefinement.Host ++ inst.getId ++ `Recovers).isPrefixOf m
  unless recovers || (`LeapRefinement.Host ++ inst.getId ++ `Bodies).isPrefixOf m do
    throwError "derive_host_mutual_member {inst.getId} runs in {m}"
  let cx ← context inst.getId refused recovers
  let nm ← realizeGlobalConstNoOverloadWithInfo f0
  let mvar ← mkFreshExprMVar (mkConst ``Unit)
  let _ ← Tactic.run mvar.mvarId! do
    mutualMember cx nm j.getNat
    (← getMainGoal).assign (mkConst ``Unit.unit)

open Leap.Host.DeriveBodies in
/-- Declare `members` (for Bodies) or `members.recovers` (for Recovers) for a mutual block. -/
elab "derive_host_mutual_members " inst:ident f0:ident : command => liftTermElabM do
  let m := (← getEnv).mainModule
  let recovers := (`LeapRefinement.Host ++ inst.getId ++ `Recovers).isPrefixOf m
  unless recovers || (`LeapRefinement.Host ++ inst.getId ++ `Bodies).isPrefixOf m do
    throwError "derive_host_mutual_members {inst.getId} runs in {m}"
  mutualMembers inst.getId (← realizeGlobalConstNoOverloadWithInfo f0) recovers

open Leap.Host.DeriveBodies in
/-- Declare top-level wrappers (`Body.fⱼ` + `eq_body`, or `Body.fⱼ.recovers`) for selected member indices. -/
elab "derive_host_mutual_wrap " inst:ident f0:ident js:(ppSpace num)* : command => liftTermElabM do
  let m := (← getEnv).mainModule
  let recovers := (`LeapRefinement.Host ++ inst.getId ++ `Recovers).isPrefixOf m
  unless recovers || (`LeapRefinement.Host ++ inst.getId ++ `Bodies).isPrefixOf m do
    throwError "derive_host_mutual_wrap {inst.getId} runs in {m}"
  mutualWrap inst.getId (← realizeGlobalConstNoOverloadWithInfo f0) recovers (js.map (·.getNat))
