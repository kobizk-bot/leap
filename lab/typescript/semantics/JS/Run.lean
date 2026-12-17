import JS.Realm

/-!
# Running modules

Evaluating a program and calling one of its entry module's exports, the host's event loop that
runs the jobs and timers afterwards (`JS.Host`), and a serialization of the result and the output
trace that a JavaScript engine can produce too, for differential testing.
-/

namespace JS

open JSString (ofString)

/-- The outcome of running a program: a value, a thrown exception, a promise that never settles,
or no result. -/
inductive Outcome where
  | value (v : Value)
  | exception (v : Value)
  | pending
  | outOfFuel
  | unsupported (what : String)
  | limit (what : String)

/-- Runs the jobs of the job queue in order until it is empty (§9.5): the agent's jobs run to
completion one at a time, oldest first. Each job runs with the fuel of a call, and the number of
jobs is bounded by the fuel. -/
def runJobs (fuel : Nat) : M Unit := do
  for _ in [0:fuel] do
    match (← get).jobs with
    | [] => return
    | job :: rest =>
      modify fun s => { s with jobs := rest }
      Builtins.Promise.runJob (callFunction fuel) job
  throw .outOfFuel

/-- The timer that runs next: the earliest due, and the first created among those. -/
def nextTimer (timers : List Timer) : Option Timer :=
  timers.foldl (fun best t => match best with
    | some b => if t.due < b.due then some t else some b
    | none => some t) none

/-- Runs a timer's callback at its due time (`JS.Host`), with the handle as `this`. -/
def runTimer (fuel : Nat) (t : Timer) : M Unit := do
  modify fun s => { s with host := { s.host with
    timers := s.host.timers.filter (·.id != t.id), now := max s.host.now t.due } }
  let _ ← callValue (callFunction fuel) t.callback (.object t.handle) t.args

/-- The host's event loop (`JS.Host`): the job queue is drained, then the timers run in order,
each followed by draining the job queue, until no timer is left. -/
def runEventLoop (fuel : Nat) : M Unit := do
  runJobs fuel
  for _ in [0:fuel] do
    let some t := nextTimer (← get).host.timers | return
    runTimer fuel t
    runJobs fuel
  throw .outOfFuel

/-- The state of a promise. -/
def promiseState (p : Value) : M (Option PromiseState) := do
  let .object l := p | return none
  match (← getObj l).kind with
  | .promise state .. => pure (some state)
  | _ => pure none

/-- Runs the event loop one job or timer at a time until the promise settles, and tells whether
it does. The promise of a program's evaluation must settle with an empty job queue: Node then
calls the export before any other job, which the run does too; otherwise the run is
unsupported. -/
def runUntilSettled (fuel : Nat) (p : Value) : M Bool := do
  for _ in [0:fuel] do
    if !((← promiseState p) matches some .pending) then
      unless (← get).jobs.isEmpty do unsupported "jobs pending when an asynchronous module settles"
      return true
    match (← get).jobs with
    | job :: rest =>
      modify fun s => { s with jobs := rest }
      Builtins.Promise.runJob (callFunction fuel) job
    | [] =>
      let some t := nextTimer (← get).host.timers | return false
      runTimer fuel t
  throw .outOfFuel

/-- The observable result of a run whose value is `result`, after the event loop: the value, or
for a promise its fulfillment value or rejection reason, or `pending`; a JavaScript exception
from the event loop is the outcome. -/
def finishRun (fuel : Nat) (result : M Value) : M Outcome := do
  let r ← Builtins.Promise.catchThrow result
  runEventLoop fuel
  match r with
  | .error v => pure (.exception v)
  | .ok v =>
    match ← promiseState v with
    | some (.fulfilled x) => pure (.value x)
    | some (.rejected x) => pure (.exception x)
    | some .pending => pure .pending
    | none => pure (.value v)

def runOutcome (prog : M Outcome) : Outcome × State :=
  match (prog.run initialState).run with
  | (.ok o, s) => (o, s)
  | (.error (.throw v), s) => (.exception v, s)
  | (.error .outOfFuel, s) => (.outOfFuel, s)
  | (.error (.unsupported what), s) => (.unsupported what, s)
  | (.error (.limit what), s) => (.limit what, s)

/-- Evaluates a program without calling an export, then runs the event loop: the outcome is the
settlement of the promise of its evaluation, `undefined` when it completes. -/
def runModule (fuel : Nat) (p : Program) : Outcome × State :=
  runOutcome (finishRun fuel (evalProgram fuel p))

/-- Evaluates the program, calls the export `entry` of its entry module with the arguments and
runs the event loop; a promise the export returns is awaited. The program's evaluation settles
before the call, as Node imports the entry module (`runUntilSettled`). -/
def runExport (fuel : Nat) (p : Program) (entry : String) (args : List Value) : Outcome × State :=
  runOutcome do
    let r ← Builtins.Promise.catchThrow do
      let promise ← evalProgram fuel p
      if !(← runUntilSettled fuel promise) then return false
      if let some (.rejected x) ← promiseState promise then throw (.throw x)
      pure true
    match r with
    | .ok false => pure .pending
    | .error v => finishRun fuel (throw (.throw v))
    | .ok true =>
      finishRun fuel do
        let .resolved b ← resolveExport 0 entry | unsupported s!"no export {entry}"
        callFunction fuel (← namespaceValue b) .undefined args

def hexDigits (n : Nat) (width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- The serialization of a string: its code units in hexadecimal, so that lone surrogates are
exact. -/
def serializeString (s : JSString) : String :=
  "\"" ++ String.join (s.units.map fun c => hexDigits c.toNat 4) ++ "\""

/-- A serialization of a value that a JavaScript engine can compute too:
`u` undefined, `null`, `true`, `false`, `n:` and the 16 hexadecimal digits of a Number's bits
(NaN as `n:nan`), strings as their code units in hexadecimal, symbols as `symbol:` and the
serialization of their description, arrays as `[e,…]` with holes
empty, functions as `function`, error objects as `error:` and the serialization of their
`name` (messages of the errors the engine throws are implementation-defined), other objects as
`{key:value,…}` over their own enumerable String-keyed properties in [[OwnPropertyKeys]] order, an accessor
property's value as `accessor`, a module namespace object's uninitialized export as `uninitialized`. Nesting deeper than `depth` is `…`. -/
partial def serialize (s : State) (depth : Nat) (v : Value) : String :=
  match v with
  | .undefined => "u"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .number n => if n.isNaN then "n:nan" else "n:" ++ hexDigits n.bits.toNat 16
  | .string str => serializeString str
  | .symbol sym =>
    "symbol:" ++ match s.symbols[sym]? with
      | some (some d) => serializeString d
      | _ => "u"
  | .object l =>
    if depth = 0 then "…" else
    match s.obj? l with
    | none => "dangling"
    | some o =>
      match o.kind with
      | .array length _ =>
        let elems := (List.range length).map fun i => match o.ownProperty? (.ofNat i) with
          | none => ""
          | some (.data v ..) => serialize s (depth - 1) v
          | some (.accessor ..) => "accessor"
        "[" ++ ",".intercalate elems ++ "]"
      | .closure _ | .builtin _ | .builtinClosure _ => "function"
      | .moduleNamespace _ exports =>
        let fields := exports.map fun (k, b) => serializeString k ++ ":" ++
          match ((namespaceValue b).run.run s).1 with
          | .ok v => serialize s (depth - 1) v
          | .error _ => "uninitialized"
        "{" ++ ",".intercalate fields ++ "}"
      | .error =>
        "error:" ++ (match ((findProperty? l (ofString "name")).run.run s).1 with
          | .ok (some (.data v ..)) => serialize s (depth - 1) v
          | .ok (some (.accessor ..)) => "accessor"
          | _ => "u")
      | _ =>
        let keys := ((enumerationKeys l).run.run s).1
        match keys with
        | .ok keys =>
          let keys := stringKeys keys
          let fields := keys.filterMap fun k => match o.ownProperty? (.string k) with
            | some (.data v _ true _) => some (serializeString k ++ ":" ++ serialize s (depth - 1) v)
            | some (.accessor _ _ true _) => some (serializeString k ++ ":accessor")
            | _ => none
          "{" ++ ",".intercalate fields ++ "}"
        | .error _ => "dangling"

def Outcome.serialize (s : State) : Outcome → String
  | .value v => JS.serialize s 8 v
  | .exception v => "throw:" ++ JS.serialize s 8 v
  | .pending => "pending"
  | .outOfFuel => "out-of-fuel"
  | .unsupported what => "unsupported:" ++ what
  | .limit what => "limit:" ++ what

/-- The serialization of a run: the lines of the output trace as `log:` and the serialization of
each line, then the outcome. A run without a result is its outcome only. -/
def Outcome.serializeRun (s : State) : Outcome → String
  | .outOfFuel => "out-of-fuel"
  | .unsupported what => "unsupported:" ++ what
  | .limit what => "limit:" ++ what
  | o => String.join (s.host.output.toList.map fun line => "log:" ++ serializeString line ++ "\n") ++ o.serialize s

end JS
