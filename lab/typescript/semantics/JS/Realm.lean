import JS.Interp

/-!
# The realm

The initial state: the intrinsic objects (§6.1.7.4), the global environment with the value
properties of the global object (§19.1), and the built-ins.
-/

namespace JS

open JSString (ofString)

/-- The String-keyed properties ECMA-262 (and, for `Error`, V8 as the host) gives the intrinsic
prototypes. Those the realm does not model are marked unmodelled. -/
def prototypeProperties : List (String × List String) := [
  ("Object.prototype", ["constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
    "toLocaleString", "toString", "valueOf", "__proto__", "__defineGetter__", "__defineSetter__",
    "__lookupGetter__", "__lookupSetter__"]),
  ("Function.prototype", ["apply", "bind", "call", "constructor", "length", "name", "toString",
    "caller", "arguments"]),
  ("Array.prototype", ["at", "concat", "constructor", "copyWithin", "entries", "every", "fill",
    "filter", "find", "findIndex", "findLast", "findLastIndex", "flat", "flatMap", "forEach",
    "includes", "indexOf", "join", "keys", "lastIndexOf", "map", "pop", "push", "reduce",
    "reduceRight", "reverse", "shift", "slice", "some", "sort", "splice", "toLocaleString",
    "toReversed", "toSorted", "toSpliced", "toString", "unshift", "values", "with"]),
  ("String.prototype", ["at", "charAt", "charCodeAt", "codePointAt", "concat", "constructor",
    "endsWith", "includes", "indexOf", "isWellFormed", "lastIndexOf", "localeCompare", "match",
    "matchAll", "normalize", "padEnd", "padStart", "repeat", "replace", "replaceAll", "search",
    "slice", "split", "startsWith", "substring", "toLocaleLowerCase", "toLocaleUpperCase",
    "toLowerCase", "toString", "toUpperCase", "toWellFormed", "trim", "trimEnd", "trimStart",
    "valueOf", "substr", "anchor", "big", "blink", "bold", "fixed", "fontcolor", "fontsize",
    "italics", "link", "small", "strike", "sub", "sup", "trimLeft", "trimRight"]),
  ("Number.prototype", ["constructor", "toExponential", "toFixed", "toLocaleString",
    "toPrecision", "toString", "valueOf"]),
  ("Boolean.prototype", ["constructor", "toString", "valueOf"]),
  ("Error.prototype", ["constructor", "message", "name", "toString"]),
  ("TypeError.prototype", ["constructor", "message", "name"]),
  ("RangeError.prototype", ["constructor", "message", "name"]),
  ("ReferenceError.prototype", ["constructor", "message", "name"]),
  ("SyntaxError.prototype", ["constructor", "message", "name"]),
  ("Symbol.prototype", ["constructor", "description", "toString", "valueOf"]),
  ("Iterator.prototype", ["constructor", "drop", "every", "filter", "find", "flatMap", "forEach",
    "map", "reduce", "some", "take", "toArray"]),
  ("Map.prototype", ["clear", "constructor", "delete", "entries", "forEach", "get", "has", "keys",
    "set", "size", "values"]),
  ("Set.prototype", ["add", "clear", "constructor", "delete", "difference", "entries", "forEach",
    "has", "intersection", "isDisjointFrom", "isSubsetOf", "isSupersetOf", "keys", "size",
    "symmetricDifference", "union", "values"]),
  ("AggregateError.prototype", ["constructor", "message", "name"]),
  ("Promise.prototype", ["catch", "constructor", "finally", "then"]),
  ("GeneratorFunction.prototype", ["constructor", "prototype"]),
  ("Generator.prototype", ["constructor", "next", "return", "throw"]),
  ("AsyncFunction.prototype", ["constructor"]),
  ("RegExp.prototype", ["compile", "constructor", "dotAll", "exec", "flags", "global", "hasIndices",
    "ignoreCase", "multiline", "source", "sticky", "test", "toString", "unicode", "unicodeSets"])]

/-- The String-keyed properties of the global constructors and namespace objects in ECMA-262
and, for `Error` and `RegExp`, in V8. -/
def globalObjectProperties : List (String × List String) := [
  ("Object", ["assign", "create", "defineProperties", "defineProperty", "entries", "freeze",
    "fromEntries", "getOwnPropertyDescriptor", "getOwnPropertyDescriptors", "getOwnPropertyNames",
    "getOwnPropertySymbols", "getPrototypeOf", "groupBy", "hasOwn", "is", "isExtensible",
    "isFrozen", "isSealed", "keys", "preventExtensions", "prototype", "seal", "setPrototypeOf",
    "values", "length", "name"]),
  ("Array", ["from", "fromAsync", "isArray", "of", "prototype", "length", "name"]),
  ("String", ["fromCharCode", "fromCodePoint", "raw", "prototype", "length", "name"]),
  ("Number", ["EPSILON", "MAX_SAFE_INTEGER", "MAX_VALUE", "MIN_SAFE_INTEGER", "MIN_VALUE", "NaN",
    "NEGATIVE_INFINITY", "POSITIVE_INFINITY", "isFinite", "isInteger", "isNaN", "isSafeInteger",
    "parseFloat", "parseInt", "prototype", "length", "name"]),
  ("Boolean", ["prototype", "length", "name"]),
  ("Function", ["prototype", "length", "name"]),
  ("Error", ["prototype", "length", "name", "captureStackTrace", "stackTraceLimit",
    "prepareStackTrace", "isError"]),
  ("Math", ["E", "LN10", "LN2", "LOG10E", "LOG2E", "PI", "SQRT1_2", "SQRT2", "abs", "acos",
    "acosh", "asin", "asinh", "atan", "atanh", "atan2", "cbrt", "ceil", "clz32", "cos", "cosh",
    "exp", "expm1", "floor", "fround", "f16round", "hypot", "imul", "log", "log1p", "log10",
    "log2", "max", "min", "pow", "random", "round", "sign", "sin", "sinh", "sqrt", "sumPrecise",
    "tan", "tanh", "trunc"]),
  ("JSON", ["parse", "stringify", "rawJSON", "isRawJSON"]),
  ("Symbol", ["asyncIterator", "for", "hasInstance", "isConcatSpreadable", "iterator", "keyFor",
    "match", "matchAll", "prototype", "replace", "search", "species", "split", "toPrimitive",
    "toStringTag", "unscopables", "length", "name"]),
  ("Map", ["groupBy", "prototype", "length", "name"]),
  ("Set", ["prototype", "length", "name"]),
  ("AggregateError", ["prototype", "length", "name"]),
  ("Promise", ["all", "allSettled", "any", "prototype", "race", "reject", "resolve", "try",
    "withResolvers", "length", "name"]),
  ("RegExp", ["escape", "prototype", "length", "name", "input", "$_", "lastMatch", "$&",
    "lastParen", "$+", "leftContext", "$`", "rightContext", "$'", "$1", "$2", "$3", "$4", "$5",
    "$6", "$7", "$8", "$9"])]

/-- Marks the listed properties an object does not have as unmodelled. -/
def markUnmodelled (l : Loc) (keys : List String) : M Unit := do
  let o ← getObj l
  let missing := (keys.map PropertyKey.ofString).filter fun k => (o.ownProperty? k).isNone
  setObj l { o with unmodelled := o.unmodelled ++ missing }

/-- Marks the properties of the intrinsics and global objects that the realm does not model. -/
def markRealmUnmodelled : M Unit := do
  let i ← intrinsics
  let prototypes := [("Object.prototype", i.objectPrototype), ("Function.prototype", i.functionPrototype),
    ("Array.prototype", i.arrayPrototype), ("String.prototype", i.stringPrototype),
    ("Number.prototype", i.numberPrototype), ("Boolean.prototype", i.booleanPrototype),
    ("Error.prototype", i.errorPrototype), ("TypeError.prototype", i.typeErrorPrototype),
    ("RangeError.prototype", i.rangeErrorPrototype),
    ("ReferenceError.prototype", i.referenceErrorPrototype),
    ("SyntaxError.prototype", i.syntaxErrorPrototype), ("Symbol.prototype", i.symbolPrototype),
    ("Iterator.prototype", i.iteratorPrototype), ("Map.prototype", i.mapPrototype),
    ("Set.prototype", i.setPrototype), ("AggregateError.prototype", i.aggregateErrorPrototype),
    ("Promise.prototype", i.promisePrototype),
    ("GeneratorFunction.prototype", i.generatorFunctionPrototype),
    ("Generator.prototype", i.generatorPrototype),
    ("AsyncFunction.prototype", i.asyncFunctionPrototype), ("RegExp.prototype", i.regExpPrototype)]
  for (name, l) in prototypes do
    markUnmodelled l ((prototypeProperties.lookup name).getD [])
  let global ← getEnv (← get).globalEnv
  for (name, keys) in globalObjectProperties do
    if let some { value := some (.object l), .. } := global.vars.lookup name then
      markUnmodelled l keys

/-- Creates the intrinsics and the global environment (InitializeHostDefinedRealm, §9.6). The
global environment is declarative: global bindings are not properties of a global object.
%ThrowTypeError% is non-extensible with the restricted `length` and `name` attributes of §10.2.4.1. -/
def setupRealm : M Unit := do
  -- The well-known symbols (§6.1.5.1), with the identities `WellKnownSymbol.id` gives them.
  for sym in WellKnownSymbol.all do
    let _ ← allocSymbol (some (ofString ("Symbol." ++ sym.name)))
  let objectPrototype ← allocObj { kind := .ordinary, proto := none }
  let functionPrototype ← allocObj { kind := .builtin "Function.prototype", proto := some objectPrototype }
  let arrayPrototype ← allocObj { kind := .array 0 true, proto := some objectPrototype }
  let stringPrototype ← allocObj { kind := .stringWrapper ⟨[]⟩, proto := some objectPrototype }
  let numberPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let booleanPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let errorPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let nativeError : M Loc := allocObj { kind := .ordinary, proto := some errorPrototype }
  let typeErrorPrototype ← nativeError
  let rangeErrorPrototype ← nativeError
  let referenceErrorPrototype ← nativeError
  let syntaxErrorPrototype ← nativeError
  let throwTypeError ← allocObj {
    kind := .builtin "%ThrowTypeError%", proto := some functionPrototype,
    extensible := false, props := [
      (lengthKey, .data (.number (.ofNat 0)) false false false),
      (ofString "name", .data (.string (ofString "")) false false false)] }
  let symbolPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let iteratorPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let iteratorKindPrototype : M Loc := allocObj { kind := .ordinary, proto := some iteratorPrototype }
  let arrayIteratorPrototype ← iteratorKindPrototype
  let stringIteratorPrototype ← iteratorKindPrototype
  let mapIteratorPrototype ← iteratorKindPrototype
  let setIteratorPrototype ← iteratorKindPrototype
  let mapPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let setPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let generatorFunctionPrototype ← allocObj { kind := .ordinary, proto := some functionPrototype }
  let generatorPrototype ← allocObj { kind := .ordinary, proto := some iteratorPrototype }
  let asyncFunctionPrototype ← allocObj { kind := .ordinary, proto := some functionPrototype }
  let promise ← allocObj { kind := .builtin "Promise", proto := some functionPrototype }
  let promisePrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let aggregateErrorPrototype ← allocObj { kind := .ordinary, proto := some errorPrototype }
  let construct ← allocObj { kind := .builtinClosure .construct, proto := some functionPrototype }
  let isConstructor ← allocObj { kind := .builtinClosure .isConstructor, proto := some functionPrototype }
  let arrayValues ← allocObj {
    kind := .builtin "Array.prototype.values", proto := some functionPrototype, props := [
      (.string lengthKey, .data (.number (.ofNat 0)) false false true),
      (.ofString "name", .data (.string (ofString "values")) false false true)] }
  let regExp ← allocObj { kind := .builtin "RegExp", proto := some functionPrototype }
  let regExpPrototype ← allocObj { kind := .ordinary, proto := some objectPrototype }
  let regExpStringIteratorPrototype ← iteratorKindPrototype
  modify fun s => { s with
    intrinsics := ⟨objectPrototype, functionPrototype, arrayPrototype, stringPrototype,
      numberPrototype, booleanPrototype, errorPrototype, typeErrorPrototype, rangeErrorPrototype,
      referenceErrorPrototype, syntaxErrorPrototype, throwTypeError, symbolPrototype,
      iteratorPrototype, arrayIteratorPrototype, stringIteratorPrototype, mapPrototype,
      setPrototype, mapIteratorPrototype, setIteratorPrototype, arrayValues,
      generatorFunctionPrototype, generatorPrototype, asyncFunctionPrototype, promise,
      promisePrototype, aggregateErrorPrototype, construct, isConstructor, regExp, regExpPrototype,
      regExpStringIteratorPrototype⟩ }
  for (l, name) in [(errorPrototype, "Error"), (typeErrorPrototype, "TypeError"),
      (rangeErrorPrototype, "RangeError"), (referenceErrorPrototype, "ReferenceError"),
      (syntaxErrorPrototype, "SyntaxError"), (aggregateErrorPrototype, "AggregateError")] do
    defineBuiltinProperty l "name" (.string (ofString name))
    defineBuiltinProperty l "message" (.string (ofString ""))
  let global ← allocEnv { outer := none }
  modify fun s => { s with globalEnv := global }
  -- The value properties of the global object (§19.1).
  declare global "undefined" false (some .undefined)
  declare global "NaN" false (some (.number .nan))
  declare global "Infinity" false (some (.number .posInf))
  installBuiltins global
  markRealmUnmodelled

/-- The state in which modules are evaluated. -/
def initialState : State :=
  match (setupRealm.run default).run with
  | (.ok (), s) => s
  | (.error _, s) => s

end JS
