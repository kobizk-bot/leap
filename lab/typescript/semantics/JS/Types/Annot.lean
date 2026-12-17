import JS.Types.Ty
import Std.Data.HashMap

/-!
# Type annotations

TypeScript's annotations are erased from the syntax, so a typed module pairs the syntax with the
declared types the frontend reads from TypeScript, keyed by the position of the annotated node in
the module's JSON encoding: the indices from `$.body` through constructor arguments, list
elements and pair components (`Option` adds none). `$.body[0].args[1].args[3][0]` is the path
`[0, 1, 3, 0]`. Paths are unambiguous, and both sides compute them from the same encoding.

Annotated nodes:

- a function (`Function.mk`): its type;
- a name a pattern binds (`Pattern.ident`), in a declaration, a parameter, a `for-of` head or a
  `catch` clause: its declared type;
- an array or object literal: its type;
- a call of a generic function (`Expr.call`): its type arguments, in `typeArgs`;
- an expression under type assertions (`as`, `<T>` and the non-null `!`), which the syntax erases:
  the asserted types, innermost first, in `casts`.

`positions` gives every syntax node's source line and column, and `requestPositions` those of the
module's requests, for messages.

A typed program is the module graph of an entry module: its typed modules, the entry first, each
with the index of the module each of its requests resolves to.
-/

namespace JS.Types

abbrev Path := List Nat

structure TypedModule where
  file : String
  module : Module
  resolved : List (String × Nat)
  types : List (Path × Ty)
  typeArgs : List (Path × List Ty)
  casts : List (Path × List Ty)
  positions : List (Path × Nat × Nat)
  requestPositions : List (Nat × Nat)

structure TypedProgram where
  modules : List TypedModule

/-- The program of a typed program's modules. -/
def TypedProgram.program (tp : TypedProgram) : Program :=
  ⟨tp.modules.map fun tm => ⟨tm.file, tm.module, tm.resolved⟩⟩

/-- A type error at a syntax node. -/
structure TypeError where
  path : Path
  message : String
  deriving Inhabited

/-- The annotations the checker reads, as association lists so that the kernel evaluates the
checker. -/
structure Annotations where
  types : List (Path × Ty)
  typeArgs : List (Path × List Ty)
  casts : List (Path × List Ty)

def TypedModule.annotations (tm : TypedModule) : Annotations :=
  ⟨tm.types, tm.typeArgs, tm.casts⟩

/-- Where a type error of a program is: at a syntax node of a module's body, or at one of its
requests. -/
inductive ErrorSite where
  | node (path : Path)
  | request (i : Nat)

/-- A type error in the module `module` of a program. -/
structure ProgramError where
  module : Nat
  site : ErrorSite
  message : String

/-- An error as `file:line:column: message`, at the nearest node with a position. -/
def TypedModule.format (tm : TypedModule) (e : TypeError) : String :=
  let positions : Std.HashMap Path (Nat × Nat) := Std.HashMap.ofList tm.positions
  let rec find : List Nat → Nat → Nat × Nat
    | p, 0 => (positions[p]?).getD (1, 1)
    | p, k + 1 => match positions[p]? with
      | some pos => pos
      | none => find p.dropLast k
  let (line, col) := find e.path e.path.length
  s!"{tm.file}:{line}:{col}: {e.message}"

/-- A program's error as `file:line:column: message`. -/
def TypedProgram.format (tp : TypedProgram) (e : ProgramError) : String :=
  match tp.modules[e.module]?, e.site with
  | some tm, .node path => tm.format ⟨path, e.message⟩
  | some tm, .request i =>
    let (line, col) := (tm.requestPositions[i]?).getD (1, 1)
    s!"{tm.file}:{line}:{col}: {e.message}"
  | none, _ => e.message

end JS.Types
