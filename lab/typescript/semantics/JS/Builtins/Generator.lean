import JS.Builtins.Iterator
import JS.Builtins.Global

/-!
# Generator and async function objects

%GeneratorFunction% (§27.3), %GeneratorFunction.prototype% (§27.3.3), %GeneratorPrototype%
(§27.5.1), %AsyncFunction% (§27.7.1) and %AsyncFunction.prototype% (§27.7.3). The methods of
%GeneratorPrototype% resume a generator's evaluation, so the interpreter implements them
(`BuiltinClosure.generatorResume`).
-/

namespace JS.Builtins.Generator

open JSString (ofString)

/-- GeneratorFunction (§27.3.1.1) and AsyncFunction (§27.7.1.1) create functions from source
text with CreateDynamicFunction (§20.2.1.1.1). -/
def dynamicFunction (_ : CallFn) (_ : Value) (_ : List Value) : M Value :=
  unsupported "dynamic function source text"

def builtins : List Builtin :=
  [{ name := "GeneratorFunction", call := fun _ => dynamicFunction,
     construct := some fun _ call args _ => dynamicFunction call .undefined args },
   { name := "AsyncFunction", call := fun _ => dynamicFunction,
     construct := some fun _ call args _ => dynamicFunction call .undefined args }]

/-- A built-in method of %GeneratorPrototype%: a function object of the closure with the name
and `length` 1. -/
def defineResumeMethod (proto : Loc) (name : String) (type : ResumeType) : M Unit := do
  let props : List (PropertyKey × Property) := [
    (.string lengthKey, .data (.number (.ofNat 1)) (writable := false) (enumerable := false)),
    (.ofString "name", .data (.string (ofString name)) (writable := false) (enumerable := false))]
  let fproto := (← intrinsics).functionPrototype
  let f ← allocObj { kind := .builtinClosure (.generatorResume type), proto := some fproto, props }
  defineBuiltinProperty proto name (.object f)

/-- Installs the generator and async function intrinsics, which are not global bindings. -/
def install (global : EnvLoc) : M Unit := do
  let i ← intrinsics
  let some { value := some (.object function), .. } := (← getEnv global).vars.lookup "Function"
    | unsupported "a realm without the Function constructor"
  let readOnly (v : Value) : Property := .data v (writable := false) (enumerable := false)
  for (name, fproto, prototype) in [("GeneratorFunction", i.generatorFunctionPrototype, some i.generatorPrototype),
      ("AsyncFunction", i.asyncFunctionPrototype, none)] do
    let ctor ← makeBuiltinFunction name name 1
    modifyObj ctor fun o => { o with proto := some function }
    defineConstant ctor "prototype" (.object fproto)
    defineOwnBuiltin fproto (.ofString "constructor") (readOnly (.object ctor))
    if let some p := prototype then
      defineOwnBuiltin fproto (.ofString "prototype") (readOnly (.object p))
    defineToStringTag fproto name
  defineOwnBuiltin i.generatorPrototype (.ofString "constructor")
    (readOnly (.object i.generatorFunctionPrototype))
  defineResumeMethod i.generatorPrototype "next" .normal
  defineResumeMethod i.generatorPrototype "return" .ret
  defineResumeMethod i.generatorPrototype "throw" .throw
  defineToStringTag i.generatorPrototype "Generator"

end JS.Builtins.Generator
