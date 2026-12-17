module

public import Lean
import all Lean.Compiler.LCNF.InferBorrow
import all Lean.Compiler.LCNF.ElimDeadBranches
import all Lean.Compiler.LCNF.Visibility

public section

namespace Leap.BorrowWorklist

open Lean Lean.Compiler.LCNF Lean.Compiler.LCNF.ImpureType

/-- Ownership is monotone. Each edge propagates ownership from a variable to one
of its uses, subject to the destination's explicit borrow annotation. -/
private structure Constraints where
  owners : FVarIdHashSet := {}
  queue : Array FVarId := #[]
  edges : Std.HashMap FVarId (List FVarId) := {}

private structure Context where
  params : ParamMap
  decl : Name := .anonymous
  inScope : FVarIdSet := {}

private abbrev BuildM := ReaderT Context (StateRefT Constraints CompilerM)

private def seed (x : FVarId) (reason : OwnReason) : BuildM Unit := do
  if reason.isForced || !(← read).params.annotatedBorrows.contains x then
    modify fun state =>
      if state.owners.contains x then state
      else { state with owners := state.owners.insert x, queue := state.queue.push x }

private def edge (src dst : FVarId) (reason : OwnReason) : BuildM Unit := do
  if reason.isForced || !(← read).params.annotatedBorrows.contains dst then
    modify fun state =>
      { state with edges := state.edges.alter src fun old => some (dst :: old.getD []) }

private def markArgs (args : Array (Arg .impure)) (reason : OwnReason) : BuildM Unit :=
  args.forM fun arg => arg.forFVarM (seed · reason)

private def markPackedArgs (args : Array (Arg .impure)) (result : FVarId) : BuildM Unit := do
  let scope := (← read).inScope
  args.forM fun arg => arg.forFVarM fun x => do
    if scope.contains x then seed x (.constructorArg result)

private def passArgs (args : Array (Arg .impure)) (params : Array (Param .impure))
    (isLocal : Bool) (reason : OwnReason) : BuildM Unit := do
  for h : i in 0...args.size do
    let p := params[i]!
    unless p.type.isScalar do
      args[i].forFVarM fun x => do
        if !p.borrow then
          seed x reason
        else if isLocal then
          edge p.fvarId x reason

private def ownParams (args : Array (Arg .impure)) (params : Array (Param .impure))
    (reason : OwnReason) : BuildM Unit := do
  for h : i in 0...args.size do
    let p := params[i]!
    args[i].forFVarM fun x => edge x p.fvarId reason

private def projection (args : Array (Arg .impure)) (idx : Nat) (result : FVarId) :
    BuildM Unit := do
  args[idx]!.forFVarM fun x => edge x result (.forwardProjectionProp result)

private def letValue (result : FVarId) (value : LetValue .impure) : BuildM Unit := do
  match value with
  | .reset _ x => seed result (.resetReuse result); seed x (.resetReuse result)
  | .reuse x _ _ args =>
    seed result (.resetReuse result)
    seed x (.resetReuse result)
    markPackedArgs args result
  | .oproj _ x _ =>
    edge x result (.forwardProjectionProp result)
    edge result x (.backwardProjectionProp result)
  | .fap ``Array.getInternal args => projection args 1 result
  | .fap ``Array.get!Internal args => projection args 1 result; projection args 2 result
  | .fap ``Array.uget args => projection args 1 result
  | .fap f args =>
    if !args.isEmpty then
      seed result (.functionCallResult result)
      if let some localParams := (← read).params.map[ParamMap.Key.decl f]? then
        passArgs args localParams true (.functionCallArg result)
      else
        let some sig ← getImpureSignature? f | throwError "Failed to find LCNF signature for {f}"
        passArgs args sig.params false (.functionCallArg result)
  | .ctor info args =>
    unless info.isScalar do
      seed result (.constructorResult result)
      markPackedArgs args result
  | .fvar x args =>
    seed result (.functionCallResult result)
    seed x (.fvarCall result)
    markArgs args (.fvarCall result)
  | .pap _ args =>
    seed result (.functionCallResult result)
    markArgs args (.partialApplication result)
  | _ => pure ()

private def inParams (params : Array (Param .impure)) (f : BuildM α) : BuildM α :=
  withReader (fun ctx => { ctx with
    inScope := params.foldl (fun scope p => scope.insert p.fvarId) ctx.inScope }) f

private partial def code (body : Code .impure) : BuildM Unit := do
  match body with
  | .jp jp next =>
    inParams jp.params (code jp.value)
    code next
  | .let decl next =>
    code next
    letValue decl.fvarId decl.value
    if let (.fap f args, .return result) := (decl.value, next) then
      let ctx ← read
      if f == ctx.decl && result == decl.fvarId then
        ownParams args ctx.params.map[ParamMap.Key.decl f]! (.tailCallPreservation f)
  | .jmp jp args =>
    let ctx ← read
    let params := ctx.params.map[ParamMap.Key.jp ctx.decl jp]!
    passArgs args params true (.jpArgPropagation jp)
    ownParams args params (.jpTailCallPreservation jp)
  | .cases cs => cs.alts.forM (·.forCodeM code)
  | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ => code next
  | .return .. | .unreach .. => pure ()
  | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!

/-- Solve the same ownership constraints with a worklist of newly owned variables. -/
private def infer (decls : Array (Decl .impure)) : CompilerM ParamMap := do
  let params ← mkInitParamMap decls
  let build : BuildM Unit := do
    for (_, ps) in params.map do
      for p in ps do
        if !p.borrow && p.type.isPossibleRef then seed p.fvarId .ownedAnnotation
    for decl in decls do
      if let .code body := decl.value then
        withReader (fun ctx => { ctx with decl := decl.name }) <|
          inParams decl.params (code body)
  let (_, constraints) ← build.run { params } |>.run {}
  let mut seen := constraints.owners
  let mut queue := constraints.queue
  let mut pos := 0
  while pos < queue.size do
    let x := queue[pos]!
    pos := pos + 1
    for y in constraints.edges.getD x [] do
      if !seen.contains y then
        seen := seen.insert y
        queue := queue.push y
  let mut out := params
  for (key, ps) in params.map do
    out := out.insert key (ps.map fun p =>
      if p.borrow && seen.contains p.fvarId then { p with borrow := false } else p)
  return out

end Leap.BorrowWorklist

namespace Leap.BranchWorklist

open Lean Lean.Compiler.LCNF Lean.Compiler.LCNF.UnreachableBranches

/-!
The abstract interpreter of `ElimDeadBranches`, run on a compiled form of each declaration.
Variables are numbered per declaration, and the assignment is an array indexed by those numbers.
Slot 0 always holds `top`: it stands for arguments that are not variables, which
`findArgValue` treats as `top`. Each local function is resolved once through the local context,
as `findFunDecl?` resolves it at every use, and its parameters, its body and the parameters that
`resetNestedFunDeclParams` resets are stored by number. The value operations are the compiler's
own (`Value.widening`, `Value.beq`, `Value.getCtorArgs`, `Value.proj`).
-/

/-- The value of a `let`, with everything that depends only on the environment and the block
resolved. Every variant except `value` and `proj` first handles its arguments as
`handleFunArg` does: `funArgs` are the arguments that are local functions, in order, since
`handleFunArg` does nothing for the others. -/
inductive LetV where
  | value (v : Value)
  | proj (idx : Nat) (struct : Nat)
  | const (funArgs : Array Nat) (v : Value)
  | funVal (funArgs : Array Nat) (fnIdx : Nat)
  | ctor (name : Name) (funArgs : Array Nat) (fields : Array Nat)
  /-- A call of variable `f`. -/
  | fvar (args : Array Nat) (funArgs : Array Nat) (f : Nat)

structure LetI where
  x : Nat
  v : LetV

mutual
inductive Node where
  /-- Consecutive `let`s, then the continuation. -/
  | lets (decls : Array LetI) (k : Node)
  /-- A `jp` or `fun`: its value as written in the code, then the continuation. -/
  | fdecl (value : Node) (k : Node)
  | jmp (fn : Nat) (args : Array Nat) (funArgs : Array Nat)
  | cases (discr : Nat) (alts : Array Branch)
  | ret (x : Nat)
  | unreach
inductive Branch where
  | alt (ctor : Name) (params : Array Nat) (body : Node)
  | default (body : Node)
end

instance : Inhabited Node := ⟨.unreach⟩

/-- A local function as the local context has it. -/
structure Fn where
  params : Array Nat
  body : Node
  /-- The parameters `resetNestedFunDeclParams body` resets. -/
  reset : Array Nat
  deriving Inhabited

structure Prog where
  params : Array Nat
  body : Option Node
  funs : Array Fn
  /-- Per variable, its local function plus one, or 0. -/
  varFun : Array Nat
  vars : Array FVarId

private structure CState where
  vars : Std.HashMap FVarId Nat := {}
  names : Array FVarId := #[default]
  varFun : Array Nat := #[0]
  /-- Per variable, whether the local context has a local function for it. -/
  isFun : Array Bool := #[false]
  funs : Array Fn := #[]
  /-- Local functions by variable, plus one; 0 while the function's body is being compiled. -/
  funOf : Std.HashMap FVarId Nat := {}

private abbrev CompM := ReaderT (Array (Decl .pure)) (StateRefT CState CompilerM)

private unsafe def sameCodeUnsafe (a b : Code .pure) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

@[implemented_by sameCodeUnsafe]
private def sameCode (_ _ : Code .pure) : Bool := false

private partial def resetParams (code : Code .pure) (acc : Array FVarId) : Array FVarId :=
  match code with
  | .let _ k => resetParams k acc
  | .jp decl k | .fun decl k => resetParams k (decl.params.foldl (·.push ·.fvarId) acc)
  | .cases cs => cs.alts.foldl (fun acc alt => resetParams alt.getCode acc) acc
  | .return .. | .unreach .. | .jmp .. => acc

private def funArgs (ids : Array Nat) : CompM (Array Nat) := do
  let isFun := (← get).isFun
  return ids.filter (isFun[·]!)

mutual

/-- The number of `x`, resolving its local function on first sight. -/
private partial def var (x : FVarId) : CompM Nat := do
  if let some i := (← get).vars[x]? then
    return i
  let i := (← get).names.size
  modify fun s => { s with
    vars := s.vars.insert x i, names := s.names.push x, varFun := s.varFun.push 0, isFun := s.isFun.push false }
  if (← findFunDecl? (pu := .pure) x).isSome then
    modify fun s => { s with isFun := s.isFun.set! i true }
    let some fn ← funOf x | unreachable!
    modify fun s => { s with varFun := s.varFun.set! i (fn + 1) }
  return i

/-- The local function the local context has for `x`, compiled once. -/
private partial def funOf (x : FVarId) : CompM (Option Nat) := do
  match (← get).funOf[x]? with
  | some 0 => throwError "Leap.BranchWorklist: local function {x.name} occurs in its own body"
  | some (n + 1) => return some n
  | none =>
    let some (decl : FunDecl .pure) ← findFunDecl? x | return none
    modify fun s => { s with funOf := s.funOf.insert x 0 }
    let params ← decl.params.mapM (var ·.fvarId)
    let body ← code decl.value
    let reset ← (resetParams decl.value #[]).mapM var
    let n := (← get).funs.size
    modify fun s => { s with funs := s.funs.push { params, body, reset }, funOf := s.funOf.insert x (n + 1) }
    return some n

private partial def args (as : Array (Arg .pure)) : CompM (Array Nat) :=
  as.mapM fun
    | .fvar x => var x
    | _ => pure 0

private partial def letValue (value : LetValue .pure) : CompM LetV := do
  match value with
  | .lit v => return .value (.ofLCNFLit v)
  | .erased => return .value .top
  | .proj _ idx struct => return .proj idx (← var struct)
  | .fvar f as =>
    let ids ← args as
    return .fvar ids (← funArgs ids) (← var f)
  | .const declName _ as =>
    let env ← getEnv
    let ids ← args as
    let fs ← funArgs ids
    match (← getDecl? declName) with
    | some ⟨_, decl⟩ =>
      if decl.getArity == as.size then
        match getFunctionSummary? env declName with
        | some v => return .const fs v
        | none =>
          match (← read).findIdx? (·.name == declName) with
          | some idx => return .funVal fs idx
          | none => return .const fs .top
      else
        return .const fs .top
    | none =>
      let some (.ctorInfo info) := env.find? declName | return .const fs .top
      if info.numFields == as.size - info.numParams then
        return .ctor declName fs (ids.extract info.numParams ids.size)
      else
        return .const fs .top

private partial def code (c : Code .pure) : CompM Node := do
  let mut c := c
  let mut lets := #[]
  repeat
    match c with
    | .let decl k =>
      let v ← letValue decl.value
      lets := lets.push { x := ← var decl.fvarId, v }
      c := k
    | _ => break
  let k ← match c with
    | .let .. => unreachable!
    | .jp decl k | .fun decl k => do
      let i ← var decl.fvarId
      let fn := (← get).varFun[i]!
      let value ←
        if let some (fd : FunDecl .pure) ← findFunDecl? decl.fvarId then
          if fn != 0 && sameCode fd.value decl.value then pure (← get).funs[fn - 1]!.body
          else code decl.value
        else code decl.value
      pure (.fdecl value (← code k))
    | .jmp fn as => do
      let some n ← funOf fn | do let _ ← getFunDecl (pu := .pure) fn; unreachable!
      let ids ← args as
      pure (.jmp n ids (← funArgs ids))
    | .cases cs => do
      let discr ← var cs.discr
      let alts ← cs.alts.mapM fun
        | .alt ctor ps body => return .alt ctor (← ps.mapM (var ·.fvarId)) (← code body)
        | .default body => return .default (← code body)
      pure (.cases discr alts)
    | .return x => pure (.ret (← var x))
    | .unreach .. => pure .unreach
  return if lets.isEmpty then k else .lets lets k

end

private def compile (decls : Array (Decl .pure)) (decl : Decl .pure) : CompilerM Prog := do
  let go : CompM (Array Nat × Option Node) := do
    let params ← decl.params.mapM (var ·.fvarId)
    match decl.value with
    | .code c => return (params, some (← code c))
    | .extern .. => return (params, none)
  let ((params, body), s) ← go.run decls |>.run {}
  return { params, body, funs := s.funs, varFun := s.varFun, vars := s.names }

structure St where
  vals : Array Value
  funVals : Array Value

private abbrev IM := StateM St

/-- `Value.widening`, whose result is `top` when either side is `top`, and `bot` for two `bot`s. -/
@[inline] private def widen (env : Environment) (a b : Value) : Value :=
  match a, b with
  | .top, _ | _, .top => .top
  | .bot, .bot => .bot
  | a, b => .widening env a b

/-- `Value.beq`. -/
@[inline] private def same (a b : Value) : Bool :=
  match a, b with
  | .top, .top | .bot, .bot => true
  | .top, .bot | .bot, .top => false
  | a, b => a == b

@[inline] private def find (x : Nat) : IM Value :=
  return (← get).vals[x]!

@[inline] private def store (x : Nat) (v : Value) : IM Unit :=
  modify fun s => { s with vals := s.vals.set! x v }

@[inline] private def update (env : Environment) (x : Nat) (v : Value) : IM Unit := do
  let old ← find x
  store x (widen env old v)

/-- `updateFunDeclParamsAssignment`. -/
private def updateParams (env : Environment) (params args : Array Nat) : IM Bool := do
  let mut ret := false
  for param in params, arg in args do
    let paramVal ← find param
    -- `top` widens to `top`.
    if paramVal matches .top then continue
    let newVal := widen env paramVal (← find arg)
    if !same newVal paramVal then
      store param newVal
      ret := true
  if params.size != args.size then
    for param in params[args.size...*] do
      ret := (← find param) == .bot
      update env param .top
  return ret

/-- `updateFunDeclParamsTop`. -/
private def updateParamsTop (params : Array Nat) : IM Bool := do
  let mut ret := false
  for param in params do
    unless (← find param) matches .top do
      store param .top
      ret := true
  return ret

private partial def run (env : Environment) (p : Prog) (cur : Nat) : Node → IM Unit
  | .lets decls k => do
    for decl in decls do
      let v ← letValue decl.v
      update env decl.x v
      if let .fvar as _ f := decl.v then
        let fn := p.varFun[f]!
        if fn != 0 then call (fn - 1) as
    run env p cur k
  | .fdecl value k => do
    run env p cur value
    run env p cur k
  | .jmp fn as fs => do
    handleArgs fs
    call fn as
  | .cases discr alts => do
    let discrVal ← find discr
    for alt in alts do
      match alt with
      | .alt ctor params body =>
        if let some argValues := discrVal.getCtorArgs ctor then
          params.zip argValues |>.forM fun (param, val) => update env param val
        else
          params.forM (update env · .top)
        run env p cur body
      | .default body => run env p cur body
  | .ret x => do
    handleVar x
    let val ← find x
    modify fun s => { s with funVals := s.funVals.modify cur (widen env val ·) }
  | .unreach => pure ()
where
  letValue : LetV → IM Value
    | .value v => pure v
    | .proj idx struct => return (← find struct).proj env idx
    | .const fs v => do handleArgs fs; pure v
    | .funVal fs idx => do handleArgs fs; return (← get).funVals[idx]!
    | .ctor name fs fields => do
      handleArgs fs
      return .ctor name (← fields.mapM find)
    | .fvar _ fs _ => do handleArgs fs; pure .top
  handleArgs (as : Array Nat) : IM Unit :=
    as.forM handleVar
  handleVar (x : Nat) : IM Unit := do
    let fn := p.varFun[x]!
    if fn != 0 then
      let f := p.funs[fn - 1]!
      if ← updateParamsTop f.params then
        enter f
  call (fn : Nat) (as : Array Nat) : IM Unit := do
    let f := p.funs[fn]!
    if ← updateParams env f.params as then
      enter f
  enter (f : Fn) : IM Unit := do
    f.reset.forM (store · .bot)
    run env p cur f.body

/-- Analyze declaration `i` from an empty assignment, as one step of the compiler's scan does. -/
private def visit (env : Environment) (p : Prog) (i : Nat) : IM Unit := do
  modify fun s => { s with vals := (Array.replicate p.vars.size Value.bot).set! 0 .top }
  p.params.forM (update env · .top)
  match p.body with
  | some body => run env p i body
  | none => modify fun s => { s with funVals := s.funVals.modify i (widen env .top ·) }

private def assignment (p : Prog) (vals : Array Value) : Assignment := Id.run do
  let mut out : Assignment := {}
  for h : i in 1...p.vars.size do
    let v := vals[i]!
    unless v matches .bot do
      out := out.insert p.vars[i] v
  return out

/-- Revisit a declaration only when an earlier analysis was invalidated by a
callee's summary. Picking the smallest index preserves the widening order of
the compiler's repeated scans of the size-sorted declarations. -/
def infer : InterpM Unit := do
  let ctx ← read
  let env ← getEnv
  let mut callers : Array (Array Nat) := ctx.decls.map fun _ => #[]
  let mut indices : NameMap Nat := {}
  for h : i in 0...ctx.decls.size do
    let name := ctx.decls[i].name
    unless indices.contains name do
      indices := indices.insert name i
  let mut dirty : Std.TreeSet Nat := {}
  let mut progs : Array (Option Prog) := #[]
  for h : i in 0...ctx.decls.size do
    let decl := ctx.decls[i]
    if !decl.safe then
      progs := progs.push none
      continue
    progs := progs.push (some (← compile ctx.decls decl))
    dirty := dirty.insert i
    if let .code code := decl.value then
      for dependency in collectUsedDecls code do
        if let some callee := indices.find? dependency then
          callers := callers.modify callee (·.push i)
  let mut st : St := { vals := #[], funVals := (← get).funVals }
  let mut last : Array (Option (Array Value)) := progs.map fun _ => none
  while !dirty.isEmpty do
    let i := dirty.min!
    dirty := dirty.erase i
    let some p := progs[i]! | unreachable!
    let current := st.funVals[i]!
    st := (visit env p i |>.run st).2
    let updated := st.funVals[i]!
    last := last.set! i (some st.vals)
    st := { st with vals := #[] }
    if updated != current then
      dirty := dirty.insertMany callers[i]!
      -- A constructor summary can still change when its returns are replayed. Top absorbs every return.
      if updated != .top then
        dirty := dirty.insert i
  let funVals := st.funVals
  modify fun s => { s with
    funVals := funVals
    assignments := s.assignments.mapIdx fun i a =>
      match progs[i]!, last[i]! with
      | some p, some vals => assignment p vals
      | _, _ => a }

end Leap.BranchWorklist

namespace Leap

open Lean Lean.Compiler.LCNF

/-- The tracing mode uses the compiler's step-by-step report. -/
private def solveBorrowConstraints (decls : Array (Decl .impure)) : CompilerM (Option ParamMap) := do
  if ← isTracingEnabledFor `Compiler.inferBorrow then
    return none
  return some (← BorrowWorklist.infer decls)

/-- The tracing mode uses the compiler's step-by-step report. -/
def solveBranchAssignments (_iterations : Nat) : UnreachableBranches.InterpM (Option Unit) := do
  if ← isTracingEnabledFor `Compiler.elimDeadBranches then
    return none
  return some (← BranchWorklist.infer)

end Leap
