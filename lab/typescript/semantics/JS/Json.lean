import Lean
import JS.Syntax
import JS.RegExp.Parser

/-! JSON decoding for the constructor encoding of `JS.Program` and `JS.Module`. Errors include the path from
`$` to the field or constructor argument that violates the syntax contract. A regular expression
literal with an early error (§13.2.7.2) is rejected here, as a parser rejects it. -/

namespace JS
namespace Decode

open Lean

abbrev Decoder (α : Type) := String → Json → Except String α

def bad (path message : String) : Except String α := .error s!"{path}: {message}"

def string : Decoder String := fun p j => j.getStr?.mapError (fun _ => s!"{p}: expected string")
def bool : Decoder Bool := fun p j => j.getBool?.mapError (fun _ => s!"{p}: expected boolean")
def list (d : Decoder α) : Decoder (List α) := fun p j => do
  let a ← j.getArr?.mapError (fun _ => s!"{p}: expected array")
  a.toList.zipIdx |>.mapM fun (v, i) => d s!"{p}[{i}]" v

def option (d : Decoder α) : Decoder (Option α) := fun p j =>
  if j == .null then pure none else some <$> d p j

def pair (a : Decoder α) (b : Decoder β) : Decoder (α × β) := fun p j => do
  let xs ← j.getArr?.mapError (fun _ => s!"{p}: expected pair")
  if xs.size != 2 then bad p "expected pair of length 2" else
    return (← a s!"{p}[0]" xs[0]!, ← b s!"{p}[1]" xs[1]!)

def fields (p : String) (j : Json) (expected : List String) : Except String Unit := do
  let obj ← j.getObj?.mapError (fun _ => s!"{p}: expected object")
  let keys := obj.toList.map Prod.fst
  if keys.length != expected.length || expected.any (fun k => !keys.contains k) then
    bad p s!"expected exactly fields {expected}"

def field (p : String) (j : Json) (key : String) : Except String Json :=
  j.getObjVal? key |>.mapError (fun _ => s!"{p}.{key}: missing field")

def node (p : String) (j : Json) : Except String (String × Array Json) := do
  fields p j ["tag", "args"]
  let tag ← string s!"{p}.tag" (← field p j "tag")
  let args ← (← field p j "args").getArr?.mapError (fun _ => s!"{p}.args: expected array")
  return (tag, args)

def arity (p tag : String) (args : Array Json) (n : Nat) : Except String Unit :=
  if args.size == n then pure () else bad p s!"{tag}: expected {n} arguments, got {args.size}"

def jsString : Decoder JSString := fun p j => do
  let units ← list (fun p j => do
    let n ← j.getNat?.mapError (fun _ => s!"{p}: expected UTF-16 code unit")
    if n > 65535 then bad p "code unit exceeds 65535" else pure (UInt16.ofNat n)) p j
  pure ⟨units⟩

def number : Decoder Number := fun p j => do
  let s ← string p j
  if s.length != 16 then bad p "expected 16 lowercase hexadecimal digits" else do
    let mut bits := 0
    for c in s.toList do
      let d := c.toNat
      if d >= 48 && d <= 57 then bits := bits * 16 + (d - 48)
      else if d >= 97 && d <= 102 then bits := bits * 16 + (d - 87)
      else return ← bad p "expected 16 lowercase hexadecimal digits"
    pure ⟨UInt64.ofNat bits⟩

mutual

partial def unaryOp : Decoder UnaryOp := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "neg" => do
    arity p tag args 0
    pure (.«neg»)
  | "plus" => do
    arity p tag args 0
    pure (.«plus»)
  | "not" => do
    arity p tag args 0
    pure (.«not»)
  | "bitNot" => do
    arity p tag args 0
    pure (.«bitNot»)
  | "typeof" => do
    arity p tag args 0
    pure (.«typeof»)
  | "void" => do
    arity p tag args 0
    pure (.«void»)
  | _ => bad p s!"unknown UnaryOp constructor {tag}"

partial def binaryOp : Decoder BinaryOp := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "add" => do
    arity p tag args 0
    pure (.«add»)
  | "sub" => do
    arity p tag args 0
    pure (.«sub»)
  | "mul" => do
    arity p tag args 0
    pure (.«mul»)
  | "div" => do
    arity p tag args 0
    pure (.«div»)
  | "rem" => do
    arity p tag args 0
    pure (.«rem»)
  | "exp" => do
    arity p tag args 0
    pure (.«exp»)
  | "lt" => do
    arity p tag args 0
    pure (.«lt»)
  | "gt" => do
    arity p tag args 0
    pure (.«gt»)
  | "le" => do
    arity p tag args 0
    pure (.«le»)
  | "ge" => do
    arity p tag args 0
    pure (.«ge»)
  | "strictEq" => do
    arity p tag args 0
    pure (.«strictEq»)
  | "strictNe" => do
    arity p tag args 0
    pure (.«strictNe»)
  | "looseEq" => do
    arity p tag args 0
    pure (.«looseEq»)
  | "looseNe" => do
    arity p tag args 0
    pure (.«looseNe»)
  | "bitAnd" => do
    arity p tag args 0
    pure (.«bitAnd»)
  | "bitOr" => do
    arity p tag args 0
    pure (.«bitOr»)
  | "bitXor" => do
    arity p tag args 0
    pure (.«bitXor»)
  | "shl" => do
    arity p tag args 0
    pure (.«shl»)
  | "sar" => do
    arity p tag args 0
    pure (.«sar»)
  | "shr" => do
    arity p tag args 0
    pure (.«shr»)
  | "instanceof" => do
    arity p tag args 0
    pure (.«instanceof»)
  | "in" => do
    arity p tag args 0
    pure (.«in»)
  | _ => bad p s!"unknown BinaryOp constructor {tag}"

partial def logicalOp : Decoder LogicalOp := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "and" => do
    arity p tag args 0
    pure (.«and»)
  | "or" => do
    arity p tag args 0
    pure (.«or»)
  | "nullish" => do
    arity p tag args 0
    pure (.«nullish»)
  | _ => bad p s!"unknown LogicalOp constructor {tag}"

partial def declKind : Decoder DeclKind := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "var" => do
    arity p tag args 0
    pure (.«var»)
  | "let" => do
    arity p tag args 0
    pure (.«let»)
  | "const" => do
    arity p tag args 0
    pure (.«const»)
  | _ => bad p s!"unknown DeclKind constructor {tag}"

partial def functionKind : Decoder FunctionKind := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "normal" => do
    arity p tag args 0
    pure (.«normal»)
  | "arrow" => do
    arity p tag args 0
    pure (.«arrow»)
  | "method" => do
    arity p tag args 0
    pure (.«method»)
  | "classConstructor" => do
    arity p tag args 0
    pure (.«classConstructor»)
  | "generator" => do
    arity p tag args 0
    pure (.«generator»)
  | "generatorMethod" => do
    arity p tag args 0
    pure (.«generatorMethod»)
  | "async" => do
    arity p tag args 0
    pure (.«async»)
  | "asyncArrow" => do
    arity p tag args 0
    pure (.«asyncArrow»)
  | "asyncMethod" => do
    arity p tag args 0
    pure (.«asyncMethod»)
  | _ => bad p s!"unknown FunctionKind constructor {tag}"

partial def methodKind : Decoder MethodKind := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "method" => do
    arity p tag args 0
    pure (.«method»)
  | "get" => do
    arity p tag args 0
    pure (.«get»)
  | "set" => do
    arity p tag args 0
    pure (.«set»)
  | _ => bad p s!"unknown MethodKind constructor {tag}"

partial def expr : Decoder Expr := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "num" => do
    arity p tag args 1
    pure (.«num» (← number s!"{p}.args[0]" args[0]!))
  | "str" => do
    arity p tag args 1
    pure (.«str» (← jsString s!"{p}.args[0]" args[0]!))
  | "bool" => do
    arity p tag args 1
    pure (.«bool» (← bool s!"{p}.args[0]" args[0]!))
  | "null" => do
    arity p tag args 0
    pure (.«null»)
  | "undefined" => do
    arity p tag args 0
    pure (.«undefined»)
  | "template" => do
    arity p tag args 2
    pure (.«template» (← (list jsString) s!"{p}.args[0]" args[0]!) (← (list expr) s!"{p}.args[1]" args[1]!))
  | "regexp" => do
    arity p tag args 2
    let pattern ← jsString s!"{p}.args[0]" args[0]!
    let flags ← jsString s!"{p}.args[1]" args[1]!
    if let some message := RegExp.literalSyntaxError pattern flags then
      bad p s!"invalid regular expression /{pattern.toString}/{flags.toString}: {message}"
    pure (.regexp pattern flags)
  | "ident" => do
    arity p tag args 1
    pure (.«ident» (← string s!"{p}.args[0]" args[0]!))
  | "this" => do
    arity p tag args 0
    pure (.«this»)
  | "array" => do
    arity p tag args 1
    pure (.«array» (← (list arrayElem) s!"{p}.args[0]" args[0]!))
  | "object" => do
    arity p tag args 1
    pure (.«object» (← (list propDef) s!"{p}.args[0]" args[0]!))
  | "function" => do
    arity p tag args 1
    pure (.«function» (← function s!"{p}.args[0]" args[0]!))
  | "unary" => do
    arity p tag args 2
    pure (.«unary» (← unaryOp s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!))
  | "binary" => do
    arity p tag args 3
    pure (.«binary» (← binaryOp s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!) (← expr s!"{p}.args[2]" args[2]!))
  | "logical" => do
    arity p tag args 3
    pure (.«logical» (← logicalOp s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!) (← expr s!"{p}.args[2]" args[2]!))
  | "cond" => do
    arity p tag args 3
    pure (.«cond» (← expr s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!) (← expr s!"{p}.args[2]" args[2]!))
  | "assign" => do
    arity p tag args 3
    pure (.«assign» (← (option binaryOp) s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!) (← expr s!"{p}.args[2]" args[2]!))
  | "update" => do
    arity p tag args 3
    pure (.«update» (← bool s!"{p}.args[0]" args[0]!) (← bool s!"{p}.args[1]" args[1]!) (← expr s!"{p}.args[2]" args[2]!))
  | "member" => do
    arity p tag args 2
    pure (.«member» (← expr s!"{p}.args[0]" args[0]!) (← string s!"{p}.args[1]" args[1]!))
  | "index" => do
    arity p tag args 2
    pure (.«index» (← expr s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!))
  | "call" => do
    arity p tag args 2
    pure (.«call» (← expr s!"{p}.args[0]" args[0]!) (← (list arrayElem) s!"{p}.args[1]" args[1]!))
  | "new" => do
    arity p tag args 2
    pure (.«new» (← expr s!"{p}.args[0]" args[0]!) (← (list arrayElem) s!"{p}.args[1]" args[1]!))
  | "seq" => do
    arity p tag args 2
    pure (.«seq» (← expr s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!))
  | "class" => do
    arity p tag args 2
    pure (.«class» (← (option string) s!"{p}.args[0]" args[0]!) (← «class» s!"{p}.args[1]" args[1]!))
  | "superMember" => do
    arity p tag args 1
    pure (.«superMember» (← string s!"{p}.args[0]" args[0]!))
  | "superIndex" => do
    arity p tag args 1
    pure (.«superIndex» (← expr s!"{p}.args[0]" args[0]!))
  | "superCall" => do
    arity p tag args 1
    pure (.«superCall» (← (list arrayElem) s!"{p}.args[0]" args[0]!))
  | "optionalChain" => do
    arity p tag args 2
    pure (.«optionalChain» (← expr s!"{p}.args[0]" args[0]!) (← (list chainLink) s!"{p}.args[1]" args[1]!))
  | "yield" => do
    arity p tag args 1
    pure (.«yield» (← (option expr) s!"{p}.args[0]" args[0]!))
  | "yieldStar" => do
    arity p tag args 1
    pure (.«yieldStar» (← expr s!"{p}.args[0]" args[0]!))
  | "await" => do
    arity p tag args 1
    pure (.«await» (← expr s!"{p}.args[0]" args[0]!))
  | _ => bad p s!"unknown Expr constructor {tag}"

partial def chainLink : Decoder ChainLink := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "member" => do
    arity p tag args 1
    pure (.«member» (← string s!"{p}.args[0]" args[0]!))
  | "index" => do
    arity p tag args 1
    pure (.«index» (← expr s!"{p}.args[0]" args[0]!))
  | "call" => do
    arity p tag args 1
    pure (.«call» (← (list arrayElem) s!"{p}.args[0]" args[0]!))
  | _ => bad p s!"unknown ChainLink constructor {tag}"

partial def arrayElem : Decoder ArrayElem := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "expr" => do
    arity p tag args 1
    pure (.«expr» (← expr s!"{p}.args[0]" args[0]!))
  | "spread" => do
    arity p tag args 1
    pure (.«spread» (← expr s!"{p}.args[0]" args[0]!))
  | "hole" => do
    arity p tag args 0
    pure (.«hole»)
  | _ => bad p s!"unknown ArrayElem constructor {tag}"

partial def propDef : Decoder PropDef := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "init" => do
    arity p tag args 2
    pure (.«init» (← propName s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!))
  | "spread" => do
    arity p tag args 1
    pure (.«spread» (← expr s!"{p}.args[0]" args[0]!))
  | "method" => do
    arity p tag args 3
    pure (.«method» (← methodKind s!"{p}.args[0]" args[0]!) (← propName s!"{p}.args[1]" args[1]!) (← function s!"{p}.args[2]" args[2]!))
  | _ => bad p s!"unknown PropDef constructor {tag}"

partial def «class» : Decoder Class := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "mk" => do
    arity p tag args 3
    pure (.«mk» (← (option expr) s!"{p}.args[0]" args[0]!) (← (option function) s!"{p}.args[1]" args[1]!) (← (list classElem) s!"{p}.args[2]" args[2]!))
  | _ => bad p s!"unknown Class constructor {tag}"

partial def classElem : Decoder ClassElem := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "method" => do
    arity p tag args 4
    pure (.«method» (← bool s!"{p}.args[0]" args[0]!) (← methodKind s!"{p}.args[1]" args[1]!) (← propName s!"{p}.args[2]" args[2]!) (← function s!"{p}.args[3]" args[3]!))
  | "field" => do
    arity p tag args 3
    pure (.«field» (← bool s!"{p}.args[0]" args[0]!) (← propName s!"{p}.args[1]" args[1]!) (← (option expr) s!"{p}.args[2]" args[2]!))
  | _ => bad p s!"unknown ClassElem constructor {tag}"

partial def propName : Decoder PropName := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "lit" => do
    arity p tag args 1
    pure (.«lit» (← jsString s!"{p}.args[0]" args[0]!))
  | "computed" => do
    arity p tag args 1
    pure (.«computed» (← expr s!"{p}.args[0]" args[0]!))
  | _ => bad p s!"unknown PropName constructor {tag}"

partial def pattern : Decoder Pattern := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "ident" => do
    arity p tag args 1
    pure (.«ident» (← string s!"{p}.args[0]" args[0]!))
  | "array" => do
    arity p tag args 2
    pure (.«array» (← (list (option pattern)) s!"{p}.args[0]" args[0]!) (← (option pattern) s!"{p}.args[1]" args[1]!))
  | "object" => do
    arity p tag args 2
    pure (.«object» (← (list (pair propName pattern)) s!"{p}.args[0]" args[0]!) (← (option string) s!"{p}.args[1]" args[1]!))
  | "default" => do
    arity p tag args 2
    pure (.«default» (← pattern s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!))
  | _ => bad p s!"unknown Pattern constructor {tag}"

partial def function : Decoder Function := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "mk" => do
    arity p tag args 5
    pure (.«mk» (← (option string) s!"{p}.args[0]" args[0]!) (← (list pattern) s!"{p}.args[1]" args[1]!) (← (option pattern) s!"{p}.args[2]" args[2]!) (← (list stmt) s!"{p}.args[3]" args[3]!) (← functionKind s!"{p}.args[4]" args[4]!))
  | _ => bad p s!"unknown Function constructor {tag}"

partial def stmt : Decoder Stmt := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "expr" => do
    arity p tag args 1
    pure (.«expr» (← expr s!"{p}.args[0]" args[0]!))
  | "decl" => do
    arity p tag args 2
    pure (.«decl» (← declKind s!"{p}.args[0]" args[0]!) (← (list (pair pattern (option expr))) s!"{p}.args[1]" args[1]!))
  | "funDecl" => do
    arity p tag args 2
    pure (.«funDecl» (← string s!"{p}.args[0]" args[0]!) (← function s!"{p}.args[1]" args[1]!))
  | "classDecl" => do
    arity p tag args 2
    pure (.«classDecl» (← string s!"{p}.args[0]" args[0]!) (← «class» s!"{p}.args[1]" args[1]!))
  | "block" => do
    arity p tag args 1
    pure (.«block» (← (list stmt) s!"{p}.args[0]" args[0]!))
  | "empty" => do
    arity p tag args 0
    pure (.«empty»)
  | "if" => do
    arity p tag args 3
    pure (.«if» (← expr s!"{p}.args[0]" args[0]!) (← stmt s!"{p}.args[1]" args[1]!) (← (option stmt) s!"{p}.args[2]" args[2]!))
  | "while" => do
    arity p tag args 2
    pure (.«while» (← expr s!"{p}.args[0]" args[0]!) (← stmt s!"{p}.args[1]" args[1]!))
  | "doWhile" => do
    arity p tag args 2
    pure (.«doWhile» (← stmt s!"{p}.args[0]" args[0]!) (← expr s!"{p}.args[1]" args[1]!))
  | "for" => do
    arity p tag args 4
    pure (.«for» (← (option forInit) s!"{p}.args[0]" args[0]!) (← (option expr) s!"{p}.args[1]" args[1]!) (← (option expr) s!"{p}.args[2]" args[2]!) (← stmt s!"{p}.args[3]" args[3]!))
  | "forOf" => do
    arity p tag args 4
    pure (.«forOf» (← (option declKind) s!"{p}.args[0]" args[0]!) (← pattern s!"{p}.args[1]" args[1]!) (← expr s!"{p}.args[2]" args[2]!) (← stmt s!"{p}.args[3]" args[3]!))
  | "return" => do
    arity p tag args 1
    pure (.«return» (← (option expr) s!"{p}.args[0]" args[0]!))
  | "break" => do
    arity p tag args 1
    pure (.«break» (← (option string) s!"{p}.args[0]" args[0]!))
  | "continue" => do
    arity p tag args 1
    pure (.«continue» (← (option string) s!"{p}.args[0]" args[0]!))
  | "throw" => do
    arity p tag args 1
    pure (.«throw» (← expr s!"{p}.args[0]" args[0]!))
  | "try" => do
    arity p tag args 3
    pure (.«try» (← (list stmt) s!"{p}.args[0]" args[0]!) (← (option (pair (option pattern) (list stmt))) s!"{p}.args[1]" args[1]!) (← (option (list stmt)) s!"{p}.args[2]" args[2]!))
  | "labeled" => do
    arity p tag args 2
    pure (.«labeled» (← string s!"{p}.args[0]" args[0]!) (← stmt s!"{p}.args[1]" args[1]!))
  | "switch" => do
    arity p tag args 2
    pure (.«switch» (← expr s!"{p}.args[0]" args[0]!) (← (list (pair (option expr) (list stmt))) s!"{p}.args[1]" args[1]!))
  | _ => bad p s!"unknown Stmt constructor {tag}"

partial def forInit : Decoder ForInit := fun p j => do
  let (tag, args) ← node p j
  match tag with
  | "decl" => do
    arity p tag args 2
    pure (.«decl» (← declKind s!"{p}.args[0]" args[0]!) (← (list (pair pattern (option expr))) s!"{p}.args[1]" args[1]!))
  | "expr" => do
    arity p tag args 1
    pure (.«expr» (← expr s!"{p}.args[0]" args[0]!))
  | _ => bad p s!"unknown ForInit constructor {tag}"

end

end Decode

def ImportName.ofJson : Decode.Decoder ImportName := fun p j => do
  let (tag, args) ← Decode.node p j
  match tag with
  | "name" => do
    Decode.arity p tag args 1
    pure (.name (← Decode.string s!"{p}.args[0]" args[0]!))
  | "namespaceObject" => do
    Decode.arity p tag args 0
    pure .namespaceObject
  | _ => Decode.bad p s!"unknown ImportName constructor {tag}"

def ImportEntry.ofJson : Decode.Decoder ImportEntry := fun p j => do
  Decode.fields p j ["moduleRequest", "importName", "localName"]
  return ⟨← Decode.string s!"{p}.moduleRequest" (← Decode.field p j "moduleRequest"),
    ← ImportName.ofJson s!"{p}.importName" (← Decode.field p j "importName"),
    ← Decode.string s!"{p}.localName" (← Decode.field p j "localName")⟩

def IndirectExport.ofJson : Decode.Decoder IndirectExport := fun p j => do
  Decode.fields p j ["exportName", "moduleRequest", "importName"]
  return ⟨← Decode.string s!"{p}.exportName" (← Decode.field p j "exportName"),
    ← Decode.string s!"{p}.moduleRequest" (← Decode.field p j "moduleRequest"),
    ← ImportName.ofJson s!"{p}.importName" (← Decode.field p j "importName")⟩

/-- A module at the JSON path `p`. -/
def Module.ofJson : Decode.Decoder Module := fun p j => do
  Decode.fields p j ["body", "requests", "imports", "exports", "indirectExports", "starExports"]
  return ⟨← Decode.list Decode.stmt s!"{p}.body" (← Decode.field p j "body"),
    ← Decode.list Decode.string s!"{p}.requests" (← Decode.field p j "requests"),
    ← Decode.list ImportEntry.ofJson s!"{p}.imports" (← Decode.field p j "imports"),
    ← Decode.list (Decode.pair Decode.string Decode.string) s!"{p}.exports" (← Decode.field p j "exports"),
    ← Decode.list IndirectExport.ofJson s!"{p}.indirectExports" (← Decode.field p j "indirectExports"),
    ← Decode.list Decode.string s!"{p}.starExports" (← Decode.field p j "starExports")⟩

def ProgramModule.ofJson : Decode.Decoder ProgramModule := fun p j => do
  Decode.fields p j ["file", "module", "resolved"]
  return ⟨← Decode.string s!"{p}.file" (← Decode.field p j "file"),
    ← Module.ofJson s!"{p}.module" (← Decode.field p j "module"),
    ← Decode.list (Decode.pair Decode.string (fun p j => j.getNat?.mapError fun _ => s!"{p}: expected natural number"))
        s!"{p}.resolved" (← Decode.field p j "resolved")⟩

/-- A program; every request of every module resolves to one of its modules. -/
def Program.ofJson (j : Lean.Json) : Except String Program := do
  Decode.fields "$" j ["modules"]
  let modules ← Decode.list ProgramModule.ofJson "$.modules" (← Decode.field "$" j "modules")
  if modules.isEmpty then Decode.bad "$.modules" "expected an entry module"
  for (pm, i) in modules.zipIdx do
    for request in pm.module.requests do
      match pm.resolved.lookup request with
      | some n => if n ≥ modules.length then Decode.bad s!"$.modules[{i}].resolved" s!"no module {n}"
      | none => Decode.bad s!"$.modules[{i}].resolved" s!"the request {request} is not resolved"
  return ⟨modules⟩

end JS
