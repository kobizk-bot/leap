import JS.Json
import JS.Types.Annot

/-! JSON decoding for typed programs, in the constructor encoding of `JS.Json`:
`{"modules": [TypedModule, ...]}`, the entry first, where a typed module is
`{"file": String, "module": Module, "resolved": [[String, Nat], ...], "types": [[Path, Ty], ...],
"typeArgs": [[Path, [Ty]], ...], "casts": [[Path, [Ty]], ...], "positions": [[Path, [line, column]], ...],
"requestPositions": [[line, column], ...]}` and a `Path` is an array of natural numbers. -/

namespace JS.Types.Decode

open Lean JS.Decode

def nat : Decoder Nat := fun p j => j.getNat?.mapError (fun _ => s!"{p}: expected natural number")

def path : Decoder Path := list nat

def lit : Decoder Lit := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "bool" => do arity p tag args 1; pure (.bool (← bool s!"{p}.args[0]" args[0]!))
  | "num" => do arity p tag args 1; pure (.num (← number s!"{p}.args[0]" args[0]!))
  | "str" => do arity p tag args 1; pure (.str (← jsString s!"{p}.args[0]" args[0]!))
  | _ => bad p s!"unknown Lit constructor {tag}"

def fieldMode : Decoder FieldMode := fun p j => do
  let (tag, args) ← node p j
  if tag != "mk" then bad p s!"unknown FieldMode constructor {tag}" else
  arity p tag args 2
  pure ⟨← bool s!"{p}.args[0]" args[0]!, ← bool s!"{p}.args[1]" args[1]!⟩

partial def ty : Decoder Ty := fun p j => do
  let (tag, args) ← node p j
  let a (i : Nat) := s!"{p}.args[{i}]"
  let leaf (t : Ty) : Except String Ty := do arity p tag args 0; pure t
  match tag with
  | "never" => leaf .never
  | "unknown" => leaf .unknown
  | "undefined" => leaf .undefined
  | "null" => leaf .null
  | "boolean" => leaf .boolean
  | "number" => leaf .number
  | "string" => leaf .string
  | "nat" => leaf .nat
  | "lit" => do arity p tag args 1; pure (.lit (← lit (a 0) args[0]!))
  | "union" => do arity p tag args 1; pure (.union (← list ty (a 0) args[0]!))
  | "array" => do arity p tag args 2; pure (.array (← ty (a 0) args[0]!) (← bool (a 1) args[1]!))
  | "tuple" => do arity p tag args 2; pure (.tuple (← list ty (a 0) args[0]!) (← bool (a 1) args[1]!))
  | "object" => do
    arity p tag args 1
    pure (.object (← list (pair string (pair fieldMode ty)) (a 0) args[0]!))
  | "fn" => do
    arity p tag args 5
    pure (.fn (← list string (a 0) args[0]!) (← ty (a 1) args[1]!) (← list ty (a 2) args[2]!)
      (← option ty (a 3) args[3]!) (← ty (a 4) args[4]!))
  | "var" => do arity p tag args 1; pure (.var (← string (a 0) args[0]!))
  | _ => bad p s!"unknown Ty constructor {tag}"

end Decode

def TypedModule.ofJson : JS.Decode.Decoder TypedModule := fun p j => do
  JS.Decode.fields p j ["file", "module", "resolved", "types", "typeArgs", "casts", "positions", "requestPositions"]
  let field := JS.Decode.field p j
  return {
    file := ← JS.Decode.string s!"{p}.file" (← field "file")
    module := ← Module.ofJson s!"{p}.module" (← field "module")
    resolved := ← JS.Decode.list (JS.Decode.pair JS.Decode.string Decode.nat) s!"{p}.resolved" (← field "resolved")
    types := ← JS.Decode.list (JS.Decode.pair Decode.path Decode.ty) s!"{p}.types" (← field "types")
    typeArgs := ← JS.Decode.list (JS.Decode.pair Decode.path (JS.Decode.list Decode.ty)) s!"{p}.typeArgs"
      (← field "typeArgs")
    casts := ← JS.Decode.list (JS.Decode.pair Decode.path (JS.Decode.list Decode.ty)) s!"{p}.casts"
      (← field "casts")
    positions := ← JS.Decode.list (JS.Decode.pair Decode.path (JS.Decode.pair Decode.nat Decode.nat))
      s!"{p}.positions" (← field "positions")
    requestPositions := ← JS.Decode.list (JS.Decode.pair Decode.nat Decode.nat) s!"{p}.requestPositions"
      (← field "requestPositions") }

def TypedProgram.ofJson (j : Lean.Json) : Except String TypedProgram := do
  JS.Decode.fields "$" j ["modules"]
  let modules ← JS.Decode.list TypedModule.ofJson "$.modules" (← JS.Decode.field "$" j "modules")
  if modules.isEmpty then JS.Decode.bad "$.modules" "expected an entry module"
  return ⟨modules⟩

end JS.Types
