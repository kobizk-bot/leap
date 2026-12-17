import JS.Builtins.Object

/-!
# The host

ECMA-262 leaves the global object's host-defined properties, the job queue's scheduling and the
host's own tasks to the host (§9.5, §19). The host of the subset is a record of specifications
(`hostGlobals`), modelled the way Lean models `@[extern]` functions: each global gets a Lean
model of what the Node host does, separate from the specification's built-ins.

- `console.log(...args)` appends one line to the output trace (`HostState.output`): the
  arguments formatted as Node's `util.format` formats them, for the values whose `util.inspect`
  output is deterministic and is modelled here (`inspect`). Anything else is unsupported.
- `setTimeout(callback, delay, ...args)` adds a timer due `delay` milliseconds after the current
  time and returns its handle; `clearTimeout(handle)` removes the timer.

The run of a module (`JS.Run`) is the host's event loop: it drains the job queue, then runs the
due timers in the order of their due time, then of their creation, each followed by draining the
job queue. Time passes only between timers: a timer created while code runs at time `t` is due
at `t + delay`. Node computes due times from the real time instead, so the order of timers due at
the same time that were created at different times can differ in Node; the model orders them by
creation. A callback runs with the handle as its `this` value; an exception it throws ends the
run, as an uncaught exception ends the Node process.
-/

namespace JS.Host

open JSString (ofString)

/-- The output of `util.inspect`, a line or several lines. -/
abbrev Text := JSString

/-- The strings joined with the separator. -/
def join (sep : JSString) : List JSString → JSString
  | [] => ⟨[]⟩
  | s :: rest => rest.foldl (fun acc t => acc ++ sep ++ t) s

/-- Whether `key` is an identifier Node prints unquoted (`keyStrRegExp`). -/
def isPlainKey (key : JSString) : Bool :=
  let isAlpha (c : UInt16) := (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A) || c == 0x5F
  match key.units with
  | [] => false
  | c :: cs => isAlpha c && cs.all fun d => isAlpha d || (0x30 ≤ d && d ≤ 0x39)

/-- `strEscape` of `util.inspect` for strings that need no escape sequences: the quotes are
single, or double if the string contains a single quote, or backticks if it contains both. A
string with a code unit that `util.inspect` escapes is unsupported. -/
def quote (s : JSString) : M Text := do
  let has (c : Char) := s.units.contains c.toNat.toUInt16
  let escaped (c : UInt16) := c < 0x20 || (0x7F ≤ c && c ≤ 0x9F) || c == 0x5C || (0xD800 ≤ c && c ≤ 0xDFFF)
  if s.units.any escaped then unsupported "console.log of a string with escape sequences"
  let q ← if !has '\'' then pure "'"
    else if !has '"' then pure "\""
    else if !has '`' && !(s.toString.splitOn "${").length > 1 then pure "`"
    else unsupported "console.log of a string with all quote characters"
  pure (ofString q ++ s ++ ofString q)

/-- `formatPrimitive` of `util.inspect` (strings quoted). -/
def formatPrimitive : Value → M Text
  | .undefined => pure (ofString "undefined")
  | .null => pure (ofString "null")
  | .bool b => pure (ofString (if b then "true" else "false"))
  | .number n => pure (if n.isZero && n.isNegative then ofString "-0" else n.toJSString)
  | .string s => quote s
  | .symbol sym => symbolDescriptiveString sym
  | .object _ => unsupported "formatting an object as a primitive"

/-- `reduceToSingleString` of `util.inspect` with `compact: 3` and `breakLength: 80`, for an
object at the given nesting level (`indentationLvl` is twice the level): the entries on one line
if they fit, else one per line. With the default depth of 2, the `compact` condition on the
nesting below always holds. -/
def reduceToSingleString (level : Nat) (opening closing : String) (output : List Text) : Text :=
  let n := output.length
  let start := n + 2 * level + opening.length + 10
  let fits := n + start + n ≤ 80 && n + start + (output.map (·.length)).sum ≤ 80
  let joined := join (ofString ", ") output
  if fits && !joined.units.contains 0x0A then
    ofString opening ++ ofString " " ++ joined ++ ofString " " ++ ofString closing
  else
    let indentation := ofString ("\n" ++ String.ofList (List.replicate (2 * level) ' '))
    ofString opening ++ indentation ++ ofString "  " ++
      join (ofString "," ++ indentation ++ ofString "  ") output ++
      indentation ++ ofString closing

/-- Whether an intrinsic prototype is as the realm creates it as far as `util.inspect` looks at
it: its `constructor` is the global constructor of the name, and its Symbol-keyed properties
are among the given ones (so that it has no @@toStringTag and no `util.inspect.custom`). -/
def unchangedPrototype (proto : Loc) (ctor : String) (symbols : List WellKnownSymbol) : M Bool := do
  let o ← getObj proto
  let symbolsOk := o.props.all fun
    | (.symbol sym, _) => symbols.any (·.id == sym)
    | _ => true
  let global ← getEnv (← get).globalEnv
  let ctorOk := match o.ownProperty? (.ofString "constructor"), global.vars.lookup ctor with
    | some (.data v ..), some { value := some g, .. } => v == g
    | _, _ => false
  pure (symbolsOk && ctorOk)

/-- `formatValue` of `util.inspect` with the default options (depth 2), for primitives, Arrays
without holes, extra properties or more than six elements, and ordinary objects without
Symbol-keyed properties, each with its intrinsic prototype unchanged; accessor properties are
`[Getter]`, `[Setter]` or `[Getter/Setter]`. `seen` are the objects being formatted around the
value, a cycle being unsupported. -/
partial def formatValue (level : Nat) (seen : List Loc) : Value → M Text
  | .object l => do
    if seen.contains l then unsupported "console.log of a circular structure"
    let o ← getObj l
    let i ← intrinsics
    match o.kind with
    | .array length _ =>
      unless o.proto == some i.arrayPrototype && (← unchangedPrototype i.arrayPrototype "Array" [.iterator, .unscopables]) do
        unsupported "console.log of an array whose prototype is not the unchanged %Array.prototype%"
      if o.props.any fun (k, p) => k.isArrayIndex?.isNone && p.enumerable then
        unsupported "console.log of an array with enumerable non-index properties"
      if length == 0 then return ofString "[]"
      if level > 2 then return ofString "[Array]"
      if length > 6 then unsupported "console.log of an array with more than six elements"
      let mut output := []
      for k in [0:length] do
        match o.ownProperty? (.ofNat k) with
        | some p => output := output ++ [← formatProperty (level + 1) (l :: seen) p]
        | none => unsupported "console.log of an array with holes"
      pure (reduceToSingleString level "[" "]" output)
    | .ordinary =>
      unless o.proto == some i.objectPrototype && (← unchangedPrototype i.objectPrototype "Object" []) do
        unsupported "console.log of an object whose prototype is not the unchanged %Object.prototype%"
      if o.props.any fun (k, p) => k matches .symbol _ && p.enumerable then
        unsupported "console.log of an object with enumerable Symbol-keyed properties"
      if let some (.data (.object f) ..) := o.ownProperty? (.ofString "constructor") then
        if ← isCallable (.object f) then unsupported "console.log of an object with an own constructor"
      let keys := stringKeys (← enumerationKeys l)
      if keys.isEmpty then return ofString "{}"
      if level > 2 then return ofString "[Object]"
      let mut output := []
      for k in keys do
        let some p := o.ownProperty? (.string k) | unsupported "a key without a property"
        let name ← if k == ofString "__proto__" then pure (ofString "['__proto__']")
          else if isPlainKey k then pure k else quote k
        output := output ++ [name ++ ofString ": " ++ (← formatProperty (level + 1) (l :: seen) p)]
      pure (reduceToSingleString level "{" "}" output)
    | _ => unsupported "console.log of an object other than an array or an ordinary object"
  | v => formatPrimitive v
where
  /-- `formatProperty` of `util.inspect`: the value, or the accessor's kind. -/
  formatProperty (level : Nat) (seen : List Loc) : Property → M Text
    | .data v .. => formatValue level seen v
    | .accessor g s .. => pure (ofString <| match g, s with
      | .undefined, .undefined => "undefined"
      | .undefined, _ => "[Setter]"
      | _, .undefined => "[Getter]"
      | _, _ => "[Getter/Setter]")

/-- `util.formatWithOptions` without format specifiers: the arguments separated by spaces, strings
as they are and other values inspected. A first argument with `%` followed by other arguments is
a format string, which is unsupported. -/
def format (args : List Value) : M Text := do
  if let .string first :: _ :: _ := args then
    if first.units.contains 0x25 then unsupported "console.log with a format string"
  let parts ← args.mapM fun
    | .string s => pure s
    | v => formatValue 0 [] v
  pure (join (ofString " ") parts)

/-- `console.log(...args)`: appends the formatted arguments to the output trace. -/
def consoleLog (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let line ← format args
  modify fun s => { s with host := { s.host with output := s.host.output.push line } }
  pure .undefined

/-- The own and inherited properties of Node's `Timeout` objects, which the handle of a timer
does not model. -/
def timeoutKeys : List PropertyKey :=
  ["_idleTimeout", "_idlePrev", "_idleNext", "_idleStart", "_onTimeout", "_timerArgs", "_repeat",
   "_destroyed", "constructor", "refresh", "unref", "ref", "hasRef", "close"].map PropertyKey.ofString ++
  [.ofWellKnown .toPrimitive]

/-- `setTimeout(callback, delay, ...args)`: a callback that is not callable is a TypeError; the
delay is ToNumber of `delay`, and 1 unless it is at least 1 and at most 2³¹ − 1; a delay that is
not an integer is unsupported. -/
def setTimeout (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let callback := arg args 0
  unless ← isCallable callback do throwError .type "The \"callback\" argument must be of type function"
  let after ← toNumber call (arg args 1)
  let delay ← match after.toRat? with
    | some r =>
      if r < 1 || r > 2147483647 then pure 1
      else if r.den == 1 then pure r.num.toNat
      else unsupported "a fractional timer delay"
    | none => pure 1
  let s ← get
  let handle ← allocObj { kind := .timer s.host.nextTimer, proto := some s.intrinsics.objectPrototype,
                          unmodelled := timeoutKeys }
  let timer : Timer :=
    { id := s.host.nextTimer, due := s.host.now + delay, handle := handle, callback := callback, args := args.drop 2 }
  modify fun s => { s with host := { s.host with timers := s.host.timers ++ [timer], nextTimer := s.host.nextTimer + 1 } }
  pure (.object handle)

/-- `clearTimeout(handle)`: removes the handle's timer; undefined and null do nothing. -/
def clearTimeout (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  match arg args 0 with
  | .undefined | .null => pure .undefined
  | .object l =>
    let .timer id := (← getObj l).kind | unsupported "clearTimeout of an object that is not a timer"
    modify fun s => { s with host := { s.host with timers := s.host.timers.filter (·.id != id) } }
    pure .undefined
  | _ => unsupported "clearTimeout of a primitive"

def builtins : List Builtin := [
  { name := "console.log", call := fun _ => consoleLog },
  { name := "setTimeout", call := fun _ => setTimeout },
  { name := "clearTimeout", call := fun _ => clearTimeout }]

/-- A host-defined global binding: its name and how the host installs its value. -/
structure HostGlobal where
  name : String
  install : EnvLoc → M Unit

/-- The `console` namespace object with its `log` method; Node's other console methods are not
modelled. -/
def console : HostGlobal where
  name := "console"
  install global := do
    let o ← allocOrdinary
    defineMethod o "log" "console.log" 0
    let others := ["assert", "clear", "count", "countReset", "debug", "dir", "dirxml", "error",
      "group", "groupCollapsed", "groupEnd", "info", "table", "time", "timeEnd", "timeLog",
      "trace", "warn", "profile", "profileEnd", "timeStamp", "context", "createTask"]
    modifyObj o fun obj => { obj with unmodelled := others.map PropertyKey.ofString }
    Builtins.Object.declareGlobal global "console" (.object o)

/-- A global function of the host. -/
def function (name : String) (length : Nat) : HostGlobal where
  name := name
  install global := do
    Builtins.Object.declareGlobal global name (.object (← makeBuiltinFunction name name length))

/-- The host-defined globals of the subset. -/
def hostGlobals : List HostGlobal :=
  [console, function "setTimeout" 2, function "clearTimeout" 1]

def install (global : EnvLoc) : M Unit := do
  for g in hostGlobals do g.install global

end JS.Host
