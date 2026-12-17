import JS.Builtins.Registry
import JS.Builtins.Object
import JS.Builtins.Function
import JS.Builtins.Array
import JS.Builtins.Error
import JS.Builtins.String
import JS.Builtins.Number
import JS.Builtins.Boolean
import JS.Builtins.Math
import JS.Builtins.JSON
import JS.Builtins.Global
import JS.Builtins.Iterator
import JS.Builtins.Symbol
import JS.Builtins.Map
import JS.Builtins.Set
import JS.Builtins.Promise
import JS.Builtins.Generator
import JS.Builtins.RegExp
import JS.Host

/-!
# The built-in functions of the realm

Every built-in function object's behavior, by name, and the installation of the built-in
properties into the realm's intrinsic and global objects. Each module under `JS/Builtins/`
contributes its built-ins and their installation, and `JS.Host` the host-defined globals.
-/

namespace JS

def builtins : List Builtin :=
  Builtins.Object.builtins ++
  Builtins.Function.builtins ++
  Builtins.Array.builtins ++
  Builtins.Error.builtins ++
  Builtins.String.builtins ++
  Builtins.Number.builtins ++
  Builtins.Boolean.builtins ++
  Builtins.Math.builtins ++
  Builtins.JSON.builtins ++
  Builtins.Global.builtins ++
  Builtins.Iterator.builtins ++
  Builtins.Symbol.builtins ++
  Builtins.Map.builtins ++
  Builtins.Set.builtins ++
  Builtins.Promise.builtins ++
  Builtins.Generator.builtins ++
  Builtins.RegExp.builtins ++
  Host.builtins

def findBuiltin (name : String) : Option Builtin := builtins.find? (·.name = name)

/-- Installs the built-in methods and global objects, once the intrinsics exist; `global`
receives the global bindings. -/
def installBuiltins (global : EnvLoc) : M Unit := do
  Builtins.Object.install global
  Builtins.Function.install global
  Builtins.Array.install global
  Builtins.Error.install global
  Builtins.String.install global
  Builtins.Number.install global
  Builtins.Boolean.install global
  Builtins.Math.install global
  Builtins.JSON.install global
  Builtins.Global.install global
  Builtins.Iterator.install global
  Builtins.Symbol.install global
  Builtins.Map.install global
  Builtins.Set.install global
  Builtins.Promise.install global
  Builtins.Generator.install global
  Builtins.RegExp.install global
  Host.install global

end JS
