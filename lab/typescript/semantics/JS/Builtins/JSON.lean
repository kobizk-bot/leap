import JS.Builtins.Number

namespace JS.Builtins.JSON
open JSString (ofString)

/-- QuoteJSONString (§25.5.2.3), including well-formed escaping of unpaired surrogates. -/
def quote (s : JSString) : JSString := Id.run do
  let mut out : List UInt16 := [34]
  let units := s.units.toArray
  for i in [0:units.size] do
    let c := units[i]!
    let n := c.toNat
    let escaped := match n with
      | 34 => some "\\\"" | 92 => some "\\\\" | 8 => some "\\b" | 9 => some "\\t"
      | 10 => some "\\n" | 12 => some "\\f" | 13 => some "\\r" | _ => none
    if let some text := escaped then out := out ++ (ofString text).units
    else
      let loneHigh := n ≥ 55296 && n ≤ 56319 &&
        !(units[i+1]?.any (fun d => d.toNat ≥ 56320 && d.toNat ≤ 57343))
      let loneLow := n ≥ 56320 && n ≤ 57343 &&
        !(i > 0 && units[i-1]?.any (fun d => d.toNat ≥ 55296 && d.toNat ≤ 56319))
      if n < 32 || loneHigh || loneLow then
        let hex := (List.range 4).map fun j =>
          let d := (n / 16^(3-j)) % 16
          UInt16.ofNat (if d < 10 then 48+d else 87+d)
        out := out ++ [92,117] ++ hex
      else out := out ++ [c]
  return ⟨out ++ [34]⟩

/-- LengthOfArrayLike (§7.3.18). -/
def arrayLength (call : CallFn) (l : Loc) : M Nat := do
  let len ← getProp call l lengthKey
  let n := (← toNumber call len).toIntegerOrInfinity
  return (String.clamp n 0 9007199254740991).toNat

/-- EnumerableOwnProperties' key selection (§7.3.23). -/
def enumerableKeys (l : Loc) : M (List JSString) := do
  let mut keys := []
  for key in stringKeys (← enumerationKeys l) do
    if (← getOwnProperty? l key).any (·.enumerable) then keys := keys ++ [key]
  return keys

structure StringifyState where
  replacer : Value
  propertyList : Option (List JSString)
  gap : JSString

/-- Join string fragments without converting their UTF-16 code units. -/
def join (parts : List JSString) (sep : JSString) : JSString :=
  ⟨(parts.map (·.units)).intersperse sep.units |>.flatten⟩

/-- SerializeJSONProperty, SerializeJSONObject and SerializeJSONArray (§25.5.2.2, §25.5.2.5–6). Fuel bounds recursive callbacks that continually introduce fresh objects. -/
def serialize : Nat → CallFn → StringifyState → List Loc → JSString → Loc → JSString → M (Option JSString)
  | 0, _, _, _, _, _, _ => throw .outOfFuel
  | fuel+1, call, cfg, stack, indent, holder, key => do
    let mut value ← getProp call holder key
    if let .object l := value then
      let method ← getProp call l (ofString "toJSON")
      if ← isCallable method then value ← call method value [.string key]
    if ← isCallable cfg.replacer then value ← call cfg.replacer (.object holder) [.string key, value]
    if let .object l := value then
      match (← getObj l).kind with
      | .stringWrapper _ => value := .string (← toJSString call value)
      | _ =>
        if l = (← intrinsics).numberPrototype then value := .number (← toNumber call value)
        else if l = (← intrinsics).booleanPrototype then value := .bool false
    match value with
    | .null => return some (ofString "null")
    | .bool b => return some (ofString (if b then "true" else "false"))
    | .string s => return some (quote s)
    | .number n => return some (if n.isFinite then n.toJSString else ofString "null")
    | .undefined | .symbol _ => return none
    | .object l =>
      if ← isCallable value then return none
      if stack.contains l then throwError .type "Converting circular structure to JSON"
      let nestedIndent := indent ++ cfg.gap
      let isArray := match (← getObj l).kind with | .array .. => true | _ => false
      let keys ← if isArray then pure ((List.range (← arrayLength call l)).map JSString.ofNat)
        else match cfg.propertyList with
          | some keys => pure keys
          | none => enumerableKeys l
      let mut parts : List JSString := []
      for k in keys do
        let result ← serialize fuel call cfg (l :: stack) nestedIndent l k
        if isArray then parts := parts ++ [result.getD (ofString "null")]
        else if let some str := result then
          parts := parts ++ [quote k ++ ofString (if cfg.gap.length = 0 then ":" else ": ") ++ str]
      let left := ofString (if isArray then "[" else "{")
      let right := ofString (if isArray then "]" else "}")
      if parts.isEmpty then return some (left ++ right)
      if cfg.gap.length = 0 then return some (left ++ join parts (ofString ",") ++ right)
      return some (left ++ ofString "\n" ++ nestedIndent ++
        join parts (ofString ",\n" ++ nestedIndent) ++ ofString "\n" ++ indent ++ right)

/-- JSON.stringify (§25.5.2), including replacer array key deduplication and gap normalization. -/
def stringify (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let replacer := arg args 1
  let mut propertyList : Option (List JSString) := none
  if let .object l := replacer then
    unless ← isCallable replacer do
      if let .array .. := (← getObj l).kind then
        let len ← arrayLength call l
        let mut keys : List JSString := []
        for i in [0:len] do
          let v ← getProp call l (JSString.ofNat i)
          let mut eligible := match v with | .number _ | .string _ => true | _ => false
          if let .object p := v then
            eligible := (match (← getObj p).kind with | .stringWrapper _ => true | _ => false) ||
              p == (← intrinsics).numberPrototype
          if eligible then
            let key ← toJSString call v
            unless keys.contains key do keys := keys ++ [key]
        propertyList := some keys
  let mut space := arg args 2
  if let .object l := space then
    match (← getObj l).kind with
    | .stringWrapper _ => space := .string (← toJSString call space)
    | _ => if l = (← intrinsics).numberPrototype then space := .number (← toNumber call space)
  let gap := match space with
    | .number n => ofString (_root_.String.ofList (List.replicate (String.clamp n.toIntegerOrInfinity 0 10).toNat ' '))
    | .string s => JSString.mk (s.units.take 10)
    | _ => ofString ""
  let holder ← allocOrdinary
  createDataPropertyOrThrow call holder (ofString "") (arg args 0)
  let result ← serialize 10000 call { replacer, propertyList, gap } [] (ofString "") holder (ofString "")
  return result.map Value.string |>.getD .undefined

def jsonSpace (c : UInt16) : Bool := [9,10,13,32].contains c.toNat

def syntaxError : M α := throwError .syntax "Invalid JSON text"

def hexDigit (c : UInt16) : Option Nat :=
  let n := Global.digit c
  if n < 16 then some n else none

/-- JSONString (§25.5.1): JSON escapes allow any UTF-16 code unit. -/
def parseString (input : List UInt16) : M (JSString × List UInt16) := do
  unless input.head? == some 34 do syntaxError
  let mut rest := input.drop 1
  let mut out : List UInt16 := []
  for _ in [0:input.length] do
    let some c := rest.head? | syntaxError
    rest := rest.drop 1
    if c == 34 then return (⟨out⟩, rest)
    if c.toNat < 32 then syntaxError
    if c == 92 then
      let some esc := rest.head? | syntaxError
      rest := rest.drop 1
      let decoded ← match esc.toNat with
        | 34 => pure 34 | 92 => pure 92 | 47 => pure 47 | 98 => pure 8
        | 102 => pure 12 | 110 => pure 10 | 114 => pure 13 | 116 => pure 9
        | 117 => do
          if rest.length < 4 then syntaxError
          let mut n := 0
          for h in rest.take 4 do
            let some d := hexDigit h | syntaxError
            n := 16*n + d
          rest := rest.drop 4
          pure n
        | _ => syntaxError
      out := out ++ [UInt16.ofNat decoded]
    else out := out ++ [c]
  syntaxError

/-- JSONNumber (§25.5.1), accepting only the complete JSON numeric grammar. -/
def parseNumber (input : List UInt16) : M (Value × List UInt16) := do
  let mut rest := input
  if rest.head? == some 45 then rest := rest.drop 1
  if rest.head? == some 48 then rest := rest.drop 1
  else
    let some first := rest.head? | syntaxError
    unless first.toNat ≥ 49 && first.toNat ≤ 57 do syntaxError
    rest := rest.dropWhile (fun c => c.toNat ≥ 48 && c.toNat ≤ 57)
  if rest.head? == some 46 then
    rest := rest.drop 1
    let digits := rest.takeWhile (fun c => c.toNat ≥ 48 && c.toNat ≤ 57)
    if digits.isEmpty then syntaxError
    rest := rest.drop digits.length
  if rest.head? == some 101 || rest.head? == some 69 then
    rest := rest.drop 1
    if rest.head? == some 43 || rest.head? == some 45 then rest := rest.drop 1
    let digits := rest.takeWhile (fun c => c.toNat ≥ 48 && c.toNat ≤ 57)
    if digits.isEmpty then syntaxError
    rest := rest.drop digits.length
  return (.number (JS.Number.stringToNumber ⟨input.take (input.length - rest.length)⟩), rest)

/-- ParseJSON (§25.5.1.1), producing fresh ordinary objects and arrays. -/
def parseValue : Nat → CallFn → List UInt16 → M (Value × List UInt16)
  | 0, _, _ => throw .outOfFuel
  | fuel+1, call, input => do
    let input := input.dropWhile jsonSpace
    let some first := input.head? | syntaxError
    let mut rest := input
    let mut value := Value.undefined
    if first == 34 then
      let (s, tail) ← parseString input
      value := .string s
      rest := tail
    else if first == 91 || first == 123 then
      let array := first == 91
      let close : UInt16 := if array then 93 else 125
      let l ← if array then allocArray [] else allocOrdinary
      value := .object l
      rest := (input.drop 1).dropWhile jsonSpace
      if rest.head? == some close then rest := rest.drop 1
      else
        let mut closed := false
        for index in [0:input.length] do
          let key ← if array then pure (JSString.ofNat index) else do
            let (key, tail) ← parseString rest
            rest := tail.dropWhile jsonSpace
            unless rest.head? == some 58 do syntaxError
            rest := rest.drop 1
            pure key
          let (node, tail) ← parseValue fuel call rest
          createDataPropertyOrThrow call l key node
          rest := tail.dropWhile jsonSpace
          if rest.head? == some close then
            rest := rest.drop 1
            closed := true
            break
          unless rest.head? == some 44 do syntaxError
          rest := (rest.drop 1).dropWhile jsonSpace
        unless closed do syntaxError
    else
      let mut literal := false
      for (text, v) in [("null",Value.null), ("true",Value.bool true), ("false",Value.bool false)] do
        let units := (ofString text).units
        if input.take units.length == units then
          value := v
          rest := input.drop units.length
          literal := true
          break
      unless literal do
        let (v, tail) ← parseNumber input
        value := v
        rest := tail
    return (value, rest)

/-- Delete a configurable own data property (§10.1.10). -/
def deleteProperty (l : Loc) (key : JSString) : M Unit := do
  if let some p ← getOwnProperty? l key then
    if p.configurable then
      let o ← getObj l
      setObj l { o with props := o.props.filter (·.1 != key) }

/-- InternalizeJSONProperty (§25.5.1.2), visiting children before calling the two-argument reviver. -/
def internalize : Nat → CallFn → Value → Loc → JSString → M Value
  | 0, _, _, _, _ => throw .outOfFuel
  | fuel+1, call, reviver, holder, key => do
    let value ← getProp call holder key
    if let .object l := value then
      let array := match (← getObj l).kind with | .array .. => true | _ => false
      let keys ← if array then pure ((List.range (← arrayLength call l)).map JSString.ofNat)
        else enumerableKeys l
      for k in keys do
        let result ← internalize fuel call reviver l k
        if result == .undefined then deleteProperty l k
        else
          let _ ← createDataProperty call l k result
          pure ()
    call reviver (.object holder) [.string key, value]

/-- JSON.parse (§25.5.1), including the optional callable reviver. -/
def parse (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let text ← toJSString call (arg args 0)
  let (node, rest) ← parseValue (text.length + 1) call text.units
  unless (rest.dropWhile jsonSpace).isEmpty do syntaxError
  let reviver := arg args 1
  unless ← isCallable reviver do return node
  let holder ← allocOrdinary
  createDataPropertyOrThrow call holder (ofString "") node
  internalize 10000 call reviver holder (ofString "")

def builtins : List Builtin := [
  { name := "JSON.stringify", call := fun _ => stringify }, { name := "JSON.parse", call := fun _ => parse }]

/-- JSON object properties (§25.5). -/
def install (global : EnvLoc) : M Unit := do
  let obj ← allocOrdinary
  Global.bindGlobal global "JSON" (.object obj)
  defineMethod obj "parse" "JSON.parse" 2
  defineMethod obj "stringify" "JSON.stringify" 3
  defineToStringTag obj "JSON"
end JS.Builtins.JSON
