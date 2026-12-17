import JS.Builtins.Error

/-!
# Promises

Promise objects (§27.2): the promise abstract operations, the jobs they enqueue, the Promise
constructor and its methods, and the abstract closures they create as built-in functions
(`BuiltinClosure`). The jobs run when the host drains the job queue (`JS.Run`).

Built-ins receive only the call operation; Construct (§7.3.14) and IsConstructor (§7.2.4) of
arbitrary constructors are the internal functions %Construct% and %IsConstructor% of the realm,
which the interpreter implements.
-/

namespace JS.Builtins.Promise

open JSString (ofString)

/-- Completion(x): the value of `x`, or the value it throws. -/
abbrev catchThrow (x : M α) : M (Except Value α) :=
  tryCatch (Except.ok <$> x) fun
    | .throw v => pure (.error v)
    | a => throw a

/-- CreateBuiltinFunction (§10.3.4) of an abstract closure, with the given `length` and the name
`""`. -/
def createClosure (c : BuiltinClosure) (length : Nat) : M Value := do
  let props : List (PropertyKey × Property) := [
    (.string lengthKey, .data (.number (.ofNat length)) (writable := false) (enumerable := false)),
    (.ofString "name", .data (.string (ofString "")) (writable := false) (enumerable := false))]
  pure (.object (← allocObj { kind := .builtinClosure c, proto := some (← intrinsics).functionPrototype, props }))

/-- Construct (§7.3.14) of a constructor with the arguments and itself as new.target. -/
def construct (call : CallFn) (c : Value) (args : List Value) : M Value := do
  call (.object (← intrinsics).construct) .undefined (c :: args)

/-- IsConstructor (§7.2.4). -/
def isConstructor (call : CallFn) (v : Value) : M Bool := do
  pure (toBoolean (← call (.object (← intrinsics).isConstructor) .undefined [v]))

/-- Invoke (§7.3.21). -/
def invoke (call : CallFn) (v : Value) (p : String) (args : List Value) : M Value := do
  callValue call (← getV call v (.ofString p)) v args

/-- A new Record (§6.2.1) with the fields. -/
def newRecord (fields : Array Value) : M Loc :=
  allocObj { kind := .record fields, proto := none }

def recordFields (l : Loc) : M (Array Value) := do
  let .record fields := (← getObj l).kind | unsupported "a record that is not a record"
  pure fields

def setRecordFields (l : Loc) (fields : Array Value) : M Unit :=
  modifyObj l fun o => { o with kind := .record fields }

def recordGet (l : Loc) (i : Nat) : M Value := do
  pure ((← recordFields l)[i]?.getD .undefined)

def recordSet (l : Loc) (i : Nat) (v : Value) : M Unit := do
  setRecordFields l ((← recordFields l).set! i v)

/-- Decrements a count Record (`remainingElementsCount`) and tells whether it reached zero. -/
def decrementCount (l : Loc) : M Bool := do
  let .number n ← recordGet l 0 | unsupported "a count that is not a number"
  let n' := Number.sub n (.ofNat 1)
  recordSet l 0 (.number n')
  pure (Number.equal n' (.ofNat 0))

def incrementCount (l : Loc) : M Unit := do
  let .number n ← recordGet l 0 | unsupported "a count that is not a number"
  recordSet l 0 (.number (Number.add n (.ofNat 1)))

/-- IsPromise (§27.2.1.6). -/
def isPromise : Value → M Bool
  | .object l => do pure ((← getObj l).kind matches .promise ..)
  | _ => pure false

/-- TriggerPromiseReactions (§27.2.1.8). -/
def triggerPromiseReactions (reactions : List PromiseReaction) (argument : Value) : M Unit := do
  for reaction in reactions do enqueueJob (.promiseReaction reaction argument)

/-- The fields of a pending promise. -/
def pendingPromise (promise : Loc) : M (List PromiseReaction × List PromiseReaction × Bool) := do
  let .promise .pending fulfill reject handled := (← getObj promise).kind
    | unsupported "settling a promise that is not pending"
  pure (fulfill, reject, handled)

/-- FulfillPromise (§27.2.1.4). -/
def fulfillPromise (promise : Loc) (value : Value) : M Unit := do
  let (reactions, _, handled) ← pendingPromise promise
  modifyObj promise fun o => { o with kind := .promise (.fulfilled value) [] [] handled }
  triggerPromiseReactions reactions value

/-- RejectPromise (§27.2.1.7). The host's HostPromiseRejectionTracker (§27.2.1.9) does
nothing. -/
def rejectPromise (promise : Loc) (reason : Value) : M Unit := do
  let (_, reactions, handled) ← pendingPromise promise
  modifyObj promise fun o => { o with kind := .promise (.rejected reason) [] [] handled }
  triggerPromiseReactions reactions reason

/-- CreateResolvingFunctions (§27.2.1.3): the resolve and reject functions. -/
def createResolvingFunctions (promise : Loc) : M (Value × Value) := do
  let alreadyResolved ← newRecord #[.bool false]
  let resolve ← createClosure (.promiseResolve promise alreadyResolved) 1
  let reject ← createClosure (.promiseReject promise alreadyResolved) 1
  pure (resolve, reject)

/-- Promise Reject Functions (§27.2.1.3.1). -/
def rejectFunction (promise alreadyResolved : Loc) (reason : Value) : M Value := do
  if (← recordGet alreadyResolved 0) == .bool true then return .undefined
  recordSet alreadyResolved 0 (.bool true)
  rejectPromise promise reason
  pure .undefined

/-- Promise Resolve Functions (§27.2.1.3.2). -/
def resolveFunction (call : CallFn) (promise alreadyResolved : Loc) (resolution : Value) :
    M Value := do
  if (← recordGet alreadyResolved 0) == .bool true then return .undefined
  recordSet alreadyResolved 0 (.bool true)
  if Value.sameValue resolution (.object promise) then
    rejectPromise promise (← newError .type "Chaining cycle detected for promise")
    return .undefined
  let .object r := resolution
    | do fulfillPromise promise resolution; return .undefined
  match ← catchThrow (getProp call r (ofString "then")) with
  | .error v => rejectPromise promise v; pure .undefined
  | .ok thenAction =>
    unless ← isCallable thenAction do
      fulfillPromise promise resolution
      return .undefined
    enqueueJob (.promiseResolveThenable promise resolution thenAction)
    pure .undefined

/-- NewPromiseCapability (§27.2.1.5), with the executor of GetCapabilitiesExecutor
(`capabilitiesExecutor`). -/
def newPromiseCapability (call : CallFn) (c : Value) : M PromiseCapability := do
  unless ← isConstructor call c do throwError .type "Promise capability constructor is not a constructor"
  let resolvingFunctions ← newRecord #[.undefined, .undefined]
  let executor ← createClosure (.capabilitiesExecutor resolvingFunctions) 2
  let promise ← construct call c [executor]
  let resolve ← recordGet resolvingFunctions 0
  let reject ← recordGet resolvingFunctions 1
  unless ← isCallable resolve do throwError .type "Promise resolve function is not callable"
  unless ← isCallable reject do throwError .type "Promise reject function is not callable"
  pure { promise, resolve, reject }

/-- NewPromiseCapability(%Promise%) (§27.2.1.5). With %Promise% as the constructor and new.target
the steps run no ECMAScript code: the Promise constructor (§27.2.3.1) creates a pending promise
whose [[Prototype]] is %Promise.prototype% (the non-writable, non-configurable `prototype` of
%Promise%) and its resolving functions, which the executor of GetCapabilitiesExecutor records,
so the capability is the promise with those functions. -/
def newIntrinsicPromiseCapability : M PromiseCapability := do
  let promise ← allocObj { kind := .promise .pending [] [] false, proto := some (← intrinsics).promisePrototype }
  let (resolve, reject) ← createResolvingFunctions promise
  pure { promise := .object promise, resolve, reject }

/-- The executor closure of NewPromiseCapability (§27.2.1.5, step 4). -/
def capabilitiesExecutor (record : Loc) (resolve reject : Value) : M Value := do
  unless (← recordGet record 0) == .undefined do throwError .type "Promise executor has already been invoked"
  unless (← recordGet record 1) == .undefined do throwError .type "Promise executor has already been invoked"
  recordSet record 0 resolve
  recordSet record 1 reject
  pure .undefined

/-- PerformPromiseThen (§27.2.5.4.1). -/
def performPromiseThen (promise : Loc) (onFulfilled onRejected : Value)
    (resultCapability : Option PromiseCapability) : M Value := do
  let fulfillHandler := if ← isCallable onFulfilled then some onFulfilled else none
  let rejectHandler := if ← isCallable onRejected then some onRejected else none
  let fulfillReaction : PromiseReaction := { capability := resultCapability, type := .fulfill, handler := fulfillHandler }
  let rejectReaction : PromiseReaction := { capability := resultCapability, type := .reject, handler := rejectHandler }
  let .promise state fulfill reject _ := (← getObj promise).kind
    | unsupported "PerformPromiseThen on a non-promise"
  match state with
  | .pending =>
    modifyObj promise fun o =>
      { o with kind := .promise .pending (fulfill ++ [fulfillReaction]) (reject ++ [rejectReaction]) true }
  | .fulfilled value =>
    enqueueJob (.promiseReaction fulfillReaction value)
    modifyObj promise fun o => { o with kind := .promise state [] [] true }
  | .rejected reason =>
    enqueueJob (.promiseReaction rejectReaction reason)
    modifyObj promise fun o => { o with kind := .promise state [] [] true }
  pure (match resultCapability with
    | some c => c.promise
    | none => .undefined)

/-- PromiseResolve (§27.2.4.7.1). -/
def promiseResolve (call : CallFn) (c x : Value) : M Value := do
  if ← isPromise x then
    let .object xl := x | unsupported "a promise that is not an object"
    let xConstructor ← getProp call xl (ofString "constructor")
    if Value.sameValue xConstructor c then return x
  let capability ← newPromiseCapability call c
  let _ ← callValue call capability.resolve .undefined [x]
  pure capability.promise

/-- SpeciesConstructor (§7.3.22). -/
def speciesConstructor (call : CallFn) (o : Loc) (defaultConstructor : Value) : M Value := do
  let c ← getProp call o (ofString "constructor")
  if c matches .undefined then return defaultConstructor
  let .object cl := c | throwError .type "The constructor property is not an object"
  let s ← getProp call cl (.ofWellKnown .species)
  if s matches .undefined | .null then return defaultConstructor
  if ← isConstructor call s then return s
  throwError .type "The species is not a constructor"

/-- The job of NewPromiseReactionJob (§27.2.2.1). HostCallJobCallback (§9.5.3) is Call. -/
def promiseReactionJob (call : CallFn) (reaction : PromiseReaction) (argument : Value) : M Unit := do
  let handlerResult ← match reaction.handler with
    | none => pure (if reaction.type = .fulfill then .ok argument else .error argument)
    | some handler => catchThrow (callValue call handler .undefined [argument])
  match reaction.capability, handlerResult with
  | none, .ok _ => pure ()
  | none, .error _ => unsupported "an abrupt completion of a reaction without a capability"
  | some c, .error v => let _ ← callValue call c.reject .undefined [v]
  | some c, .ok v => let _ ← callValue call c.resolve .undefined [v]

/-- The job of NewPromiseResolveThenableJob (§27.2.2.2). -/
def promiseResolveThenableJob (call : CallFn) (promise : Loc) (thenable thenCallback : Value) :
    M Unit := do
  let (resolve, reject) ← createResolvingFunctions promise
  match ← catchThrow (callValue call thenCallback thenable [resolve, reject]) with
  | .error v => let _ ← callValue call reject .undefined [v]
  | .ok _ => pure ()

/-- Runs a job (§9.5). -/
def runJob (call : CallFn) : Job → M Unit
  | .promiseReaction reaction argument => promiseReactionJob call reaction argument
  | .promiseResolveThenable promise thenable thenCallback =>
    promiseResolveThenableJob call promise thenable thenCallback

/-- The Promise constructor (§27.2.3.1), constructing with new.target. -/
def constructPromise (call : CallFn) (args : List Value) (newTarget : Loc) : M Value := do
  let executor := arg args 0
  unless ← isCallable executor do throwError .type "Promise resolver is not a function"
  let proto ← getPrototypeFromConstructor call newTarget (← intrinsics).promisePrototype
  let promise ← allocObj { kind := .promise .pending [] [] false, proto := some proto }
  let (resolve, reject) ← createResolvingFunctions promise
  match ← catchThrow (callValue call executor .undefined [resolve, reject]) with
  | .error v => let _ ← callValue call reject .undefined [v]
  | .ok _ => pure ()
  pure (.object promise)

/-- The `this` value of a Promise.prototype method that requires a promise. -/
def thisPromise (this : Value) (method : String) : M Loc := do
  let .object l := this | throwError .type s!"Method Promise.prototype.{method} called on incompatible receiver"
  unless (← getObj l).kind matches .promise .. do
    throwError .type s!"Method Promise.prototype.{method} called on incompatible receiver"
  pure l

/-- Promise.prototype.then (§27.2.5.4). -/
def «then» (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let promise ← thisPromise this "then"
  let c ← speciesConstructor call promise (.object (← intrinsics).promise)
  let resultCapability ← newPromiseCapability call c
  performPromiseThen promise (arg args 0) (arg args 1) (some resultCapability)

/-- Promise.prototype.catch (§27.2.5.1). -/
def «catch» (call : CallFn) (this : Value) (args : List Value) : M Value :=
  invoke call this "then" [.undefined, arg args 0]

/-- Promise.prototype.finally (§27.2.5.3), with the closures `thenFinally` and `catchFinally`. -/
def «finally» (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let .object promise := this | throwError .type "Method Promise.prototype.finally called on a non-object"
  let c ← speciesConstructor call promise (.object (← intrinsics).promise)
  let onFinally := arg args 0
  let (thenFinally, catchFinally) ← if ← isCallable onFinally then
      pure (← createClosure (.thenFinally onFinally c) 1, ← createClosure (.catchFinally onFinally c) 1)
    else pure (onFinally, onFinally)
  invoke call this "then" [thenFinally, catchFinally]

/-- The closures thenFinallyClosure and catchFinallyClosure of Promise.prototype.finally
(§27.2.5.3, steps 6.a and 6.c): the value is passed on, or the reason thrown, once the promise
of onFinally's result settles. -/
def finallyClosure (call : CallFn) (onFinally c : Value) (passOn : BuiltinClosure) : M Value := do
  let result ← callValue call onFinally .undefined []
  let p ← promiseResolve call c result
  invoke call p "then" [← createClosure passOn 0]

/-- The steps of IfAbruptRejectPromise (§27.2.1.1.1) for an abrupt completion. -/
def rejectCapability (call : CallFn) (capability : PromiseCapability) (v : Value) : M Value := do
  let _ ← callValue call capability.reject .undefined [v]
  pure capability.promise

/-- GetPromiseResolve (§27.2.4.1.1). -/
def getPromiseResolve (call : CallFn) (promiseConstructor : Value) : M Value := do
  let promiseResolve ← getV call promiseConstructor (.ofString "resolve")
  unless ← isCallable promiseResolve do throwError .type "Promise resolve is not a function"
  pure promiseResolve

/-- An abrupt completion of PerformPromiseAll, PerformPromiseAllSettled, PerformPromiseAny or
PerformPromiseRace: its value and whether the iterator is done. -/
abbrev PerformResult := Except (Value × Bool) Value

/-- IteratorStepValue (§7.4.10) in a Perform operation: an abrupt completion leaves the iterator
done. -/
def stepValue (call : CallFn) (r : IteratorRecord) : ExceptT (Value × Bool) M (Option Value) := do
  match ← catchThrow (iteratorStepValue call r) with
  | .ok v => pure v
  | .error v => throw (v, true)

/-- A step of a Perform operation other than IteratorStepValue. -/
def notDone (x : M α) : ExceptT (Value × Bool) M α := do
  match ← catchThrow x with
  | .ok v => pure v
  | .error v => throw (v, false)

/-- Steps 1 to 9 of Promise.all, Promise.allSettled, Promise.any and Promise.race (§27.2.4.1,
§27.2.4.2, §27.2.4.3, §27.2.4.5): the capability, GetPromiseResolve, GetIterator and the Perform
operation; an abrupt completion of the Perform operation closes the iterator unless it is done,
and rejects the capability (IfAbruptRejectPromise). -/
def combinator (call : CallFn) (c iterable : Value)
    (perform : IteratorRecord → PromiseCapability → Value → ExceptT (Value × Bool) M Value) :
    M Value := do
  let capability ← newPromiseCapability call c
  match ← catchThrow (getPromiseResolve call c) with
  | .error v => rejectCapability call capability v
  | .ok promiseResolve =>
  match ← catchThrow (getIterator call iterable) with
  | .error v => rejectCapability call capability v
  | .ok r =>
  match ← (perform r capability promiseResolve).run with
  | .ok v => pure v
  | .error (v, done) =>
    let v ← if done then pure v else do
      match ← catchThrow (iteratorCloseThrow call r v : M Unit) with
      | .error v => pure v
      | .ok () => pure v
    rejectCapability call capability v

/-- A step of a Perform operation after the iterator is done. -/
def afterDone (x : M α) : ExceptT (Value × Bool) M α := do
  match ← catchThrow x with
  | .ok v => pure v
  | .error v => throw (v, true)

/-- The loop of a Perform operation: `element` for each value of the iterator with its index,
then `finish`. The fuel bounds the iterator's steps. -/
def performLoop (fuel : Nat) (call : CallFn) (r : IteratorRecord) (finish : M Value)
    (element : Nat → Value → M Unit) : ExceptT (Value × Bool) M Value := do
  for index in [0:fuel] do
    let some next ← stepValue call r | return ← afterDone finish
    notDone (element index next)
  ExceptT.lift (throw .outOfFuel)

/-- CreateArrayFromList (§7.3.17) of the fields of a Record holding a List. -/
def recordArray (l : Loc) : M Value := do
  pure (.object (← allocArray (← recordFields l).toList))

/-- Appends `undefined` to a Record holding a List. -/
def appendUndefined (l : Loc) : M Unit := do
  setRecordFields l ((← recordFields l).push .undefined)

/-- Promise.all (§27.2.4.1) with PerformPromiseAll (§27.2.4.1.2). -/
def all (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value :=
  combinator call this (arg args 0) fun r capability promiseResolve => do
    let values ← newRecord #[]
    let remaining ← newRecord #[.number (.ofNat 1)]
    performLoop fuel call r
      (do
        if ← decrementCount remaining then
          let _ ← callValue call capability.resolve .undefined [← recordArray values]
        pure capability.promise)
      fun index next => do
        appendUndefined values
        let nextPromise ← callValue call promiseResolve this [next]
        let onFulfilled ← createClosure (.allResolveElement false index values capability remaining) 1
        incrementCount remaining
        let _ ← invoke call nextPromise "then" [onFulfilled, capability.reject]

/-- Promise.allSettled (§27.2.4.2) with PerformPromiseAllSettled (§27.2.4.2.1). -/
def allSettled (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value :=
  combinator call this (arg args 0) fun r capability promiseResolve => do
    let values ← newRecord #[]
    let remaining ← newRecord #[.number (.ofNat 1)]
    performLoop fuel call r
      (do
        if ← decrementCount remaining then
          let _ ← callValue call capability.resolve .undefined [← recordArray values]
        pure capability.promise)
      fun index next => do
        appendUndefined values
        let nextPromise ← callValue call promiseResolve this [next]
        let alreadyCalled ← newRecord #[.bool false]
        let onFulfilled ← createClosure (.allSettledElement true alreadyCalled index values capability remaining) 1
        let onRejected ← createClosure (.allSettledElement false alreadyCalled index values capability remaining) 1
        incrementCount remaining
        let _ ← invoke call nextPromise "then" [onFulfilled, onRejected]

/-- Promise.any (§27.2.4.3) with PerformPromiseAny (§27.2.4.3.1). -/
def any (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value :=
  combinator call this (arg args 0) fun r capability promiseResolve => do
    let errors ← newRecord #[]
    let remaining ← newRecord #[.number (.ofNat 1)]
    performLoop fuel call r
      (do
        if ← decrementCount remaining then
          throw (.throw (← Error.newAggregateError (← recordFields errors).toList))
        pure capability.promise)
      fun index next => do
        appendUndefined errors
        let nextPromise ← callValue call promiseResolve this [next]
        let onRejected ← createClosure (.anyRejectElement false index errors capability remaining) 1
        incrementCount remaining
        let _ ← invoke call nextPromise "then" [capability.resolve, onRejected]

/-- Promise.race (§27.2.4.5) with PerformPromiseRace (§27.2.4.5.1). -/
def race (fuel : Nat) (call : CallFn) (this : Value) (args : List Value) : M Value :=
  combinator call this (arg args 0) fun r capability promiseResolve =>
    performLoop fuel call r (pure capability.promise) fun _ next => do
      let nextPromise ← callValue call promiseResolve this [next]
      let _ ← invoke call nextPromise "then" [capability.resolve, capability.reject]

/-- Promise.reject (§27.2.4.6). -/
def reject (call : CallFn) (this : Value) (args : List Value) : M Value := do
  let capability ← newPromiseCapability call this
  let _ ← callValue call capability.reject .undefined [arg args 0]
  pure capability.promise

/-- Promise.resolve (§27.2.4.7). -/
def resolve (call : CallFn) (this : Value) (args : List Value) : M Value := do
  unless this matches .object _ do throwError .type "PromiseResolve called on non-object"
  promiseResolve call this (arg args 0)

/-- Promise.try (§27.2.4.8). -/
def «try» (call : CallFn) (this : Value) (args : List Value) : M Value := do
  unless this matches .object _ do throwError .type "Promise.try called on non-object"
  let capability ← newPromiseCapability call this
  match ← catchThrow (callValue call (arg args 0) .undefined (args.drop 1)) with
  | .error v => let _ ← callValue call capability.reject .undefined [v]
  | .ok v => let _ ← callValue call capability.resolve .undefined [v]
  pure capability.promise

/-- Promise.withResolvers (§27.2.4.9). -/
def withResolvers (call : CallFn) (this : Value) (_ : List Value) : M Value := do
  let capability ← newPromiseCapability call this
  let obj ← allocOrdinary
  createDataPropertyOrThrow call obj (ofString "promise") capability.promise
  createDataPropertyOrThrow call obj (ofString "resolve") capability.resolve
  createDataPropertyOrThrow call obj (ofString "reject") capability.reject
  pure (.object obj)

/-- Calls a built-in function object created from an abstract closure of this module. -/
def callClosure (call : CallFn) (self : Loc) (c : BuiltinClosure) (args : List Value) : M Value := do
  let x := arg args 0
  match c with
  | .promiseResolve promise alreadyResolved => resolveFunction call promise alreadyResolved x
  | .promiseReject promise alreadyResolved => rejectFunction promise alreadyResolved x
  | .capabilitiesExecutor record => capabilitiesExecutor record x (arg args 1)
  | .allResolveElement alreadyCalled index values capability remaining =>
    -- Promise.all Resolve Element Functions (§27.2.4.1.3).
    if alreadyCalled then return .undefined
    modifyObj self fun o =>
      { o with kind := .builtinClosure (.allResolveElement true index values capability remaining) }
    recordSet values index x
    if ← decrementCount remaining then
      return ← callValue call capability.resolve .undefined [← recordArray values]
    pure .undefined
  | .allSettledElement fulfilled alreadyCalled index values capability remaining =>
    -- Promise.allSettled Resolve Element Functions (§27.2.4.2.2) and Reject Element Functions
    -- (§27.2.4.2.3).
    if (← recordGet alreadyCalled 0) == .bool true then return .undefined
    recordSet alreadyCalled 0 (.bool true)
    let obj ← allocOrdinary
    createDataPropertyOrThrow call obj (ofString "status")
      (.string (ofString (if fulfilled then "fulfilled" else "rejected")))
    createDataPropertyOrThrow call obj (ofString (if fulfilled then "value" else "reason")) x
    recordSet values index (.object obj)
    if ← decrementCount remaining then
      return ← callValue call capability.resolve .undefined [← recordArray values]
    pure .undefined
  | .anyRejectElement alreadyCalled index errors capability remaining =>
    -- Promise.any Reject Element Functions (§27.2.4.3.2).
    if alreadyCalled then return .undefined
    modifyObj self fun o =>
      { o with kind := .builtinClosure (.anyRejectElement true index errors capability remaining) }
    recordSet errors index x
    if ← decrementCount remaining then
      let error ← Error.newAggregateError (← recordFields errors).toList
      return ← callValue call capability.reject .undefined [error]
    pure .undefined
  | .thenFinally onFinally c => finallyClosure call onFinally c (.valueThunk x)
  | .catchFinally onFinally c => finallyClosure call onFinally c (.thrower x)
  | .valueThunk v => pure v
  | .thrower reason => throw (.throw reason)
  | .construct | .isConstructor | .generatorResume _ | .awaitResume .. | .asyncModuleFulfilled _
  | .asyncModuleRejected _ =>
    unsupported "an interpreter operation called as a promise closure"

def builtins : List Builtin := [
  { name := "Promise",
    call := fun _ _ _ _ => throwError .type "Promise constructor cannot be invoked without 'new'",
    construct := some fun _ => constructPromise },
  { name := "Promise.prototype.then", call := fun _ => «then» },
  { name := "Promise.prototype.catch", call := fun _ => «catch» },
  { name := "Promise.prototype.finally", call := fun _ => «finally» },
  { name := "Promise.all", call := all },
  { name := "Promise.allSettled", call := allSettled },
  { name := "Promise.any", call := any },
  { name := "Promise.race", call := race },
  { name := "Promise.reject", call := fun _ => reject },
  { name := "Promise.resolve", call := fun _ => resolve },
  { name := "Promise.try", call := fun _ => «try» },
  { name := "Promise.withResolvers", call := fun _ => withResolvers },
  { name := "get Promise[@@species]", call := fun _ _ this _ => pure this }]

/-- Installs the Promise constructor (§27.2.4) and Promise.prototype (§27.2.5) on the intrinsics
the realm allocates. -/
def install (global : EnvLoc) : M Unit := do
  let i ← intrinsics
  let ctor := i.promise
  let proto := i.promisePrototype
  modifyObj ctor fun o => { o with props := [
    (.string lengthKey, .data (.number (.ofNat 1)) (writable := false) (enumerable := false)),
    (.ofString "name", .data (.string (ofString "Promise")) (writable := false) (enumerable := false))] }
  defineConstant ctor "prototype" (.object proto)
  for (key, length) in [("all", 1), ("allSettled", 1), ("any", 1), ("race", 1), ("reject", 1),
      ("resolve", 1), ("try", 1), ("withResolvers", 0)] do
    defineMethod ctor key ("Promise." ++ key) length
  defineGetter ctor (.ofWellKnown .species) "[Symbol.species]" "get Promise[@@species]"
  defineBuiltinProperty proto "constructor" (.object ctor)
  defineMethod proto "then" "Promise.prototype.then" 2
  defineMethod proto "catch" "Promise.prototype.catch" 1
  defineMethod proto "finally" "Promise.prototype.finally" 1
  defineToStringTag proto "Promise"
  Object.declareGlobal global "Promise" (.object ctor)

end JS.Builtins.Promise
