import Lean

/-!
`leap-views LIST`: lean-rt's typed views (`leap/lean-rt/src/views.rs`) of the types `LIST` names, one per line as
`NAME [as MARKER] [hosted]`: the Rust marker type `MARKER` (by default the name's components after `Lean`, joined)
names the type, and `hosted` marks a type whose values may be host handles. Each constructor's layout is the one
stock's compiler stored for it (`Lean.Compiler.LCNF.getCtorLayout`): object fields, `USize` fields and scalars at their
offsets, irrelevant fields dropped. A type with computed fields is laid out as its implementation (`T._impl`), a
structure with one relevant field as that field (`hasTrivialImpureStructure?`). A type's parameters become the marker's
type parameters `T0`, `T1`, …, which fields of a parameter's type have.

`leap-views calls VIEWS CALLS`: lean-rt's stubs of the Lean functions the host calls (`leap/lean-rt/src/calls.rs`),
which `CALLS` names, one per line as `NAME [as STUB]` (by default the last component, in snake case). A stub takes the
parameters of the function's IR declaration, each borrowed, owned or a scalar as the IR passes it, at the marker of its
LCNF type (the views `VIEWS` names, the containers, else `Any`), and gives its result likewise.

`leap-views overrides VIEWS OVERRIDES`: lean-rt's signatures of the Lean functions the host replaces
(`leap/lean-rt/src/overrides.rs`), which `OVERRIDES` names as `NAME [as SIGNATURE]`: each one's parameters and result,
typed as a call stub's, which a primitive replacing it takes and gives.
-/

open Lean Meta Compiler.LCNF

structure VEntry where
  name : Name
  marker : String
  hosted : Bool

def rustKeywords : List String :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in",
   "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
   "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box",
   "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen"]

/-- Methods every handle has (`Ref<'a, T>`), which a field accessor must not shadow. -/
def handleMethods : List String :=
  ["raw", "to_owned", "erase", "erase_any", "cast", "same", "is_scalar", "unbox", "index", "tag", "obj_tag", "is_external",
   "is_shared", "addr", "obj_field", "usize_field", "scalar_at", "hosted_tag", "hosted_field", "hosted_scalar", "view",
   "this", "clone", "new", "id"]

/-- Monadic and frame result wrappers that must not be type-erased or passed as Lean call arguments. -/
def nonErasable : List Name :=
  [`EST.Out, `EStateM.Result, `Leap.Out]

/-- Builders of untyped `Obj` and of the containers that a generated builder must not shadow. -/
def objConstructors : List String :=
  ["ctor", "ctor_of", "scalar", "array", "list", "from_raw", "none", "some", "num", "str"]

def isIdent (s : String) : Bool :=
  !s.isEmpty && !(s.front.isDigit) && s.all fun c => c.isAlphanum || c == '_'

def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper then
      unless out.isEmpty || out.back == '_' do out := out.push '_'
      out := out.push c.toLower
    else
      out := out.push c
  return out

def camel (s : String) : String :=
  String.join <| (s.splitOn "_").map String.capitalize

/-- An accessor's or builder parameter's name for field `n` (field `i` of its constructor). -/
def fieldName (n : Name) (i : Nat) : String :=
  let s := match n with
    | .str .anonymous s => snake ((s.replace "?" "").replace "!" "" |>.replace "'" "_prime")
    | _ => ""
  if !isIdent s then s!"field{i}"
  else if rustKeywords.contains s || handleMethods.contains s then s ++ "_"
  else s

/-- The default Rust marker of type `n`: its components after `Lean`, joined. -/
def defaultMarker (n : Name) : String :=
  let cs := n.components.map toString
  let cs := if cs.head? == some "Lean" && cs.length > 1 then cs.tail! else cs
  String.join (cs.map String.capitalize)

/-- What the generator knows of each viewed type: its marker and its type parameters (the indices of its parameters
that are types or type families; instance and value parameters are not part of the marker). -/
abbrev Known := NameMap (String × Array Nat)

/-- The indices of `iv`'s parameters that are types or type families. -/
def typeParams (iv : InductiveVal) : MetaM (Array Nat) :=
  forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    let mut out := #[]
    for h : i in [0:xs.size] do
      let ty ← inferType xs[i]
      if ← forallTelescopeReducing ty fun _ b => return b.isSort then out := out.push i
    return out

/-- The names `T0`, `T1`, … of the type parameters `tps` among the parameters `xs`. -/
def paramNames (xs : Array Expr) (tps : Array Nat) : Std.HashMap FVarId String := Id.run do
  let mut m := {}
  for h : k in [0:tps.size] do
    m := m.insert xs[tps[k]]!.fvarId! s!"T{k}"
  return m

/-- The Rust marker of a value of type `ty`: a viewed type's (applied to its arguments' markers), a container's of its
elements', `Ti` for the viewed type's own parameter `i` (`params`), or `Any`. A structure of one relevant field is that
field, and a definition that is not a viewed type (an abbreviation such as `LMVarId` or `NameMap`) is unfolded. -/
partial def tyMarker (known : Known) (params : Std.HashMap FVarId String) (ty : Expr) : MetaM String := do
  let ty := (← instantiateMVars ty).consumeMData.headBeta
  match ty.getAppFn with
  | .fvar f => return params.getD f "Any"
  | .lam .. =>
    -- A type family's argument (`β` in `Impl α β`): its value when it does not depend on the index.
    lambdaTelescope ty fun xs b => do
      if xs.any (b.containsFVar ·.fvarId!) then return "Any" else tyMarker known params b
  | .const n _ =>
    let args := ty.getAppArgs
    if let some (m, tps) := known.find? n then
      if tps.isEmpty then return m
      if tps.any (· ≥ args.size) then return "Any"
      let ps ← tps.mapM fun i => tyMarker known params args[i]!
      return s!"{m}<{", ".intercalate ps.toList}>"
    if n == ``ST.Ref && args.size == 2 then return s!"StRef<{← tyMarker known params args[1]!}>"
    match n, args with
    | ``Array, #[a] => return s!"Array<{← tyMarker known params a}>"
    | ``List, #[a] => return s!"List<{← tyMarker known params a}>"
    | ``Option, #[a] => return s!"Opt<{← tyMarker known params a}>"
    | ``Prod, #[a, b] => return s!"Prod<{← tyMarker known params a}, {← tyMarker known params b}>"
    | ``Nat, _ => return "Nat"
    | ``String, _ => return "Str"
    | ``ByteArray, _ => return "crate::containers::ByteArray"
    | _, _ =>
      if let some t ← hasTrivialImpureStructure? n then
        let .ctorInfo ci ← getConstInfo t.ctorName | return "Any"
        if args.size < t.numParams then return "Any"
        let fieldsTy ← Meta.instantiateForall ci.type args[:t.numParams]
        return ← forallTelescopeReducing fieldsTy fun xs _ => do
          tyMarker known params (← xs[t.fieldIdx]!.fvarId!.getType)
      match ← unfoldDefinition? ty with
      | some ty' => tyMarker known params ty'
      | none => return "Any"
  | _ => return "Any"

def scalarType (sz : Nat) (leanTy : Expr) : String :=
  match sz, leanTy.consumeMData.getAppFn.constName? with
  | 1, some ``Bool => "bool"
  | 1, _ => "u8"
  | 2, _ => "u16"
  | 4, some ``Float32 => "f32"
  | 4, _ => "u32"
  | 8, some ``Float => "f64"
  | _, _ => "u64"

/-- One relevant field of a constructor: its accessor name, Lean type, and place. -/
inductive VField where
  | obj (name : String) (lean : String) (marker : String) (i : Nat)
  | usize (name : String) (lean : String) (i : Nat)
  | scalar (name : String) (lean : String) (rust : String) (off : Nat)

structure VCtor where
  name : Name
  /-- The constructor the runtime builds: `name` or its implementation. -/
  runtime : Name
  variant : String
  /-- The name of the constructor's view and mutator structs after the type's: the variant's, unless that is the view
  enum's or the mutator enum's (`View`, `Mut`). -/
  strukt : String
  layout : CtorLayout
  fields : Array VField

def ctorOf (known : Known) (tps : Array Nat) (ctor : Name) : MetaM VCtor := do
  let env ← getEnv
  let runtime := if env.contains (ctor ++ `_impl) then ctor ++ `_impl else ctor
  let layout ← getCtorLayout runtime
  let .ctorInfo info ← getConstInfo runtime | throwError "{runtime} is not a constructor"
  let .ctorInfo source ← getConstInfo ctor | throwError "{ctor} is not a constructor"
  -- An implementation's constructor takes the computed fields first, then the constructor's own.
  let computed := info.numFields - source.numFields
  forallTelescopeReducing info.type fun xs _ => do
    let params := paramNames xs tps
    let own ← (List.range source.numFields).mapM fun j =>
      return fieldName (← xs[info.numParams + computed + j]!.fvarId!.getDecl).userName j
    let mut fields := #[]
    for j in [0:info.numFields] do
      let x := xs[info.numParams + j]!
      let decl ← x.fvarId!.getDecl
      let name := if j < computed then
          let n := fieldName decl.userName j
          if own.contains n then n ++ "_computed" else n
        else own[j - computed]!
      let lean := (toString (← ppExpr decl.type)).replace "\n" " "
      match layout.fieldInfo[j]! with
      | .object i _ => fields := fields.push (.obj name lean (← tyMarker known params decl.type) i)
      | .usize i => fields := fields.push (.usize name lean i)
      | .scalar sz off _ => fields := fields.push (.scalar name lean (scalarType sz decl.type) off)
      | .erased | .void => pure ()
      | .spilled _ _ _ => throwError "spilled field {name} in {ctor} is not supported by leap-views"
    let variant := match ctor with
      | .str _ s => camel (snake s)
      | _ => "Ctor"
    let strukt := if variant == "View" || variant == "Mut" then variant ++ "Ctor" else variant
    return { name := ctor, runtime, variant, strukt, layout, fields }

def docField : VField → String
  | .obj n l _ _ | .usize n l _ | .scalar n l _ _ => s!"    /// `{n} : {l}`\n"

/-- The accessors of `c`'s fields on `self`, a `Ref<'a, _>` of a value it built (`this` the expression for it). -/
def accessors (c : VCtor) (hosted : Bool) (this : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let (cidx, size, n) := (info.cidx, info.size, info.size + info.usize)
  let mut out := ""
  for f in c.fields do
    out := out ++ docField f ++ "    #[inline(always)]\n"
    out := out ++ match f, hosted with
      | .obj name _ m i, false =>
        s!"    pub fn {name}(self) -> Ref<'a, {m}> \{ unsafe \{ {this}.obj_field({cidx}, {size}, {i}) } }\n"
      | .obj name _ m i, true =>
        s!"    pub fn {name}<H: Host>(self, rt: &mut Rt<H>) -> R<Ref<'a, {m}>> \{ unsafe \{ {this}.hosted_field(rt, {cidx}, {size}, {i}) } }\n"
      | .usize name _ i, _ =>
        s!"    pub fn {name}(self) -> usize \{ {this}.usize_field({cidx}, {size}, {i}) }\n"
      | .scalar name _ t off, false =>
        s!"    pub fn {name}(self) -> {t} \{ {this}.scalar_at({cidx}, {size}, {n}, {off}) }\n"
      | .scalar name _ t off, true =>
        s!"    pub fn {name}<H: Host>(self, rt: &mut Rt<H>) -> R<{t}> \{ {this}.hosted_scalar(rt, {cidx}, {size}, {n}, {off}) }\n"
  return out

/-- A builder of `c`'s values from their relevant fields, named `fnName`. -/
def builder (c : VCtor) (fnName : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let params := c.fields.toList.map fun
    | .obj name _ t _ => s!"{name}: Obj<{t}>"
    | .usize name _ _ => s!"{name}: usize"
    | .scalar name _ t _ => s!"{name}: {t}"
  let mut out := s!"    /// `{c.name}`\n    pub fn {fnName}({", ".intercalate params}) -> Self \{\n"
  if info.size == 0 && info.usize == 0 && info.ssize == 0 then
    return out ++ s!"        unsafe \{ Obj::scalar({info.cidx}).cast() }\n    }\n"
  let objs := c.fields.toList.filterMap fun | .obj name .. => some s!"{name}.erase_any()" | _ => none
  out := out ++ s!"        let mut o = Obj::ctor::<{objs.length}>({info.cidx}, [{", ".intercalate objs}], {8 * info.usize + info.ssize});\n"
  for f in c.fields do
    match f with
    | .usize name _ i => out := out ++ s!"        o.set_usize_field({i}, {name});\n"
    | .scalar name _ _ off => out := out ++ s!"        o.set_scalar_field({info.size + info.usize}, {off}, {name});\n"
    | .obj .. => pure ()
  return out ++ "        unsafe { o.cast() }\n    }\n"

/-- A builder's name: `base` for a constructor the runtime builds itself, `base_impl` for the implementation of a
constructor with computed fields (`T.c._impl`), whose builder takes the computed fields' values first. -/
def builderName (c : VCtor) (base : String) : String :=
  let base := if objConstructors.contains base then base ++ "_" else base
  if c.runtime == c.name then base
  else if base.back == '_' then String.join (base.toList.dropLast.map toString) ++ "_impl"
  else base ++ "_impl"

/-- `s` without the `_` that escapes a keyword or a handle method. -/
def unescape (s : String) : String :=
  if s.back == '_' then String.join (s.toList.dropLast.map toString) else s

/-- An owned, exclusive constructor of `c` as `ty` (`TypeMut` of marker type `mt`, its parameters `tps`): its object
fields taken and replaced, its scalars set, in place. -/
def mutator (c : VCtor) (ty : String) (mt : String) (tps : String) : String := Id.run do
  let info := c.layout.ctorInfo
  let n := info.size + info.usize
  let mut out := s!"/// A `{c.name}`, owned and exclusive: its fields are replaced, updated and set in place.\npub struct {ty}(Obj<{mt}>);\n\n"
  let generics := if tps.isEmpty then "" else s!"<{tps}>"
  out := out ++ s!"impl{generics} {ty} \{\n    /// The value, borrowed.\n    #[inline(always)]\n    pub fn get(&self) -> Ref<'_, {mt}> \{ self.0.borrow() }\n    #[inline(always)]\n    pub fn into_obj(self) -> Obj<{mt}> \{ self.0 }\n"
  for f in c.fields do
    out := out ++ match f with
      | .obj name l m i =>
        s!"    /// `{name} : {l}`, replaced by `v`: the old value.\n    #[inline(always)]\n    pub fn replace_{unescape name}(&mut self, v: Obj<{m}>) -> Obj<{m}> \{ unsafe \{ self.0.replace_field({i}, v.erase_any()).cast() } }\n" ++
        s!"    /// `{name} : {l}`, given to `f`, which gives the new value.\n    #[inline(always)]\n    pub fn update_{unescape name}(&mut self, f: impl FnOnce(Obj<{m}>) -> Obj<{m}>) \{ unsafe \{ self.0.update_field({i}, |old| f(old.cast()).erase_any()) } }\n" ++
        s!"    /// `{name} : {l}`, given to `f`, which gives the new value or an error, which drops the whole value.\n    #[inline(always)]\n    pub fn try_update_{unescape name}<E>(mut self, f: impl FnOnce(Obj<{m}>) -> Result<Obj<{m}>, E>) -> Result<Self, E> \{ unsafe \{ self.0.try_update_field({i}, |old| f(old.cast()).map(Obj::erase_any))?; } Ok(self) }\n" ++
        s!"    #[inline(always)]\n    pub fn set_{unescape name}(&mut self, v: Obj<{m}>) \{ self.0.set_field({i}, v.erase_any()) }\n"
      | .usize name _ i =>
        s!"    #[inline(always)]\n    pub fn set_{unescape name}(&mut self, v: usize) \{ self.0.set_usize_at({i}, v) }\n"
      | .scalar name _ t off =>
        s!"    #[inline(always)]\n    pub fn set_{unescape name}(&mut self, v: {t}) \{ self.0.set_scalar_at({n}, {off}, v) }\n"
  return out ++ "}\n\n"

/-- `Clone` and `Copy` for a view type that holds a `Ref` (deriving them would require them of the parameters). -/
def copyImpls (ty : String) (generics : String) : String :=
  s!"impl<{generics}> Clone for {ty} \{\n    #[inline(always)]\n    fn clone(&self) -> Self \{ *self }\n}\n\nimpl<{generics}> Copy for {ty} \{}\n\n"

/-- `Shape` for the type `mt` (its parameters `ts`, named `name`) of constructors `ctors`: an object built by one of
them, the constructor's own fields of a size the layout gives, each object field queued for its own type's check; for
a `hosted` type also a host object, whose views read it through the host. -/
def shapeImpl (name : Name) (mt : String) (ts : List String) (ctors : Array VCtor) (hosted : Bool) : String := Id.run do
  let generics := if ts.isEmpty then "" else s!"<{", ".intercalate (ts.map (· ++ ": Shape"))}>"
  let mut arms := ""
  for c in ctors do
    let i := c.layout.ctorInfo
    if i.size == 0 && i.usize == 0 && i.ssize == 0 then
      arms := arms ++ s!"            Ctor::Scalar({i.cidx}) => Ok(()),\n"
    else
      let pushes := String.join <| c.fields.toList.filterMap fun
        | .obj _ _ m j => some s!" todo.push::<{m}>(o, {j});"
        | _ => none
      arms := arms ++ s!"            Ctor::Heap \{ tag: {i.cidx}, objs: {i.size}, size } if size >= {8 + 8 * (i.size + i.usize) + i.ssize} => \{{pushes} Ok(()) }\n"
  if hosted then
    arms := arms ++ "            Ctor::Other(crate::obj::EXTERNAL) => Ok(()),\n"
  let todoParam := if ctors.any (·.fields.any fun | .obj .. => true | _ => false) then "todo" else "_todo"
  return s!"impl{generics} Shape for {mt} \{\n    #[inline]\n    fn shape<'a>(o: Ref<'a>, {todoParam}: &mut Shapes<'a>) -> Result<(), String> \{\n        match Ctor::of(o) \{\n{arms}            c => Err(crate::verified::bad_shape(\"a {name}\", c)),\n        }\n    }\n}\n\n"

def emitType (known : Known) (e : VEntry) : MetaM (String × Array VCtor) := do
  let m := e.marker
  let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
  let typeIdx := (known.find? e.name).get!.2
  let ts := (List.range typeIdx.size).map (s!"T{·}")
  -- The marker applied to its parameters, and the parameters after a lifetime.
  let mt := if ts.isEmpty then m else s!"{m}<{", ".intercalate ts}>"
  let tps := String.join (ts.map (", " ++ ·))
  let tparams := if ts.isEmpty then "" else s!"<{", ".intercalate ts}>"
  if let some t ← hasTrivialImpureStructure? e.name then
    let .ctorInfo ci ← getConstInfo t.ctorName | unreachable!
    let target ← forallTelescopeReducing ci.type fun xs _ => do
      let params := paramNames xs typeIdx
      tyMarker known params (← xs[t.numParams + t.fieldIdx]!.fvarId!.getType)
    return (s!"/// `{e.name}`, represented as its one relevant field.\npub type {mt} = {target};\n\n", #[])
  let ctors ← iv.ctors.toArray.mapM (ctorOf known typeIdx)
  let mut out := if ts.isEmpty then s!"/// `{e.name}`\npub enum {m} \{}\n\n"
    else s!"/// `{e.name}`\npub struct {mt}(PhantomData<fn() -> ({String.join (ts.map (· ++ ", "))})>);\n\n"
  out := out ++ shapeImpl e.name mt ts ctors e.hosted
  unless nonErasable.contains e.name do
    let eGenerics := if ts.isEmpty then "" else s!"<{", ".intercalate (ts.map (· ++ ": Erasable"))}>"
    out := out ++ s!"impl{eGenerics} Erasable for {mt} \{}\n\n"
  if h : ctors.size = 1 then
    let c := ctors[0]
    out := out ++ s!"impl<'a{tps}> Ref<'a, {mt}> \{\n{accessors c e.hosted "self"}}\n\n"
    out := out ++ s!"impl{tparams} Obj<{mt}> \{\n{builder c (builderName c "new")}}\n\n"
    -- A constructor with computed fields keeps them only as its builder computes them: no field changes in place.
    -- Single-constructor hosted types keep `into_mut` because `unshared_obj` checks `is_ctor` before mutating.
    unless c.fields.isEmpty || c.runtime != c.name do
      let ty := s!"{m}Mut{tparams}"
      out := out ++ mutator c ty mt (String.intercalate ", " ts)
      out := out ++ s!"impl{tparams} Obj<{mt}> \{\n    /// The value, exclusive: itself when it is, else a copy sharing its fields.\n    pub fn into_mut(self) -> {ty} \{ {m}Mut(self.unshared_obj()) }\n}\n\n"
    return (out, ctors)
  let viewTy := s!"{m}View"
  let enumeration := ctors.all (·.fields.isEmpty)
  -- An enumeration's view holds no value.
  let vt := if enumeration then viewTy else s!"{viewTy}<'a{tps}>"
  if enumeration then
    out := out ++ s!"/// A `{e.name}` by its constructor.\n#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub enum {vt} \{\n"
  else
    out := out ++ s!"/// A `{e.name}` by its constructor.\npub enum {vt} \{\n"
  for c in ctors do
    if c.fields.isEmpty then out := out ++ s!"    {c.variant},\n"
    else out := out ++ s!"    {c.variant}({m}{c.strukt}<'a{tps}>),\n"
  out := out ++ "}\n\n"
  unless enumeration do out := out ++ copyImpls vt s!"'a{tps}"
  for c in ctors do
    unless c.fields.isEmpty do
      let st := s!"{m}{c.strukt}<'a{tps}>"
      out := out ++ s!"/// A `{c.name}`.\npub struct {st}(Ref<'a, {mt}>);\n\n" ++ copyImpls st s!"'a{tps}"
      out := out ++ s!"impl<'a{tps}> {st} \{\n    #[inline(always)]\n    pub fn this(self) -> Ref<'a, {mt}> \{ self.0 }\n"
      out := out ++ accessors c e.hosted "self.0" ++ "}\n\n"
  let arms := ctors.toList.map fun c =>
    if c.fields.isEmpty then s!"            {c.layout.ctorInfo.cidx} => {viewTy}::{c.variant},\n"
    else s!"            {c.layout.ctorInfo.cidx} => {viewTy}::{c.variant}({m}{c.strukt}(self)),\n"
  let arms := String.join arms
  out := out ++ s!"impl<'a{tps}> Ref<'a, {mt}> \{\n    /// The value by its constructor.\n    #[inline(always)]\n"
  if e.hosted then
    out := out ++ s!"    pub fn view<H: Host>(self, rt: &mut Rt<H>) -> R<{vt}> \{\n        Ok(match self.hosted_tag(rt)? \{\n{arms}            t => return trap(format!(\"a {e.name} of constructor index \{t}\")),\n        })\n    }\n}\n\n"
  else
    out := out ++ s!"    pub fn view(self) -> {vt} \{\n        match self.obj_tag() \{\n{arms}            t => unreachable!(\"a {e.name} of constructor index \{t}\"),\n        }\n    }\n}\n\n"
  out := out ++ s!"impl{tparams} Obj<{mt}> \{\n"
  for c in ctors do
    let n := match c.name with | .str _ s => fieldName (.str .anonymous s) 0 | _ => "ctor"
    out := out ++ builder c (builderName c n)
  out := out ++ "}\n\n"
  -- Multi-constructor hosted types keep `into_mut` because `obj_tag` rejects externals and `unshared_obj` checks `is_ctor`.
  unless enumeration || ctors.any (fun c => c.runtime != c.name) do
    let tl := String.intercalate ", " ts
    out := out ++ s!"/// A `{e.name}`, owned and exclusive, by its constructor.\npub enum {m}Mut{tparams} \{\n"
    for c in ctors do
      if c.fields.isEmpty then out := out ++ s!"    {c.variant},\n"
      else out := out ++ s!"    {c.variant}({m}{c.strukt}Mut{tparams}),\n"
    out := out ++ "}\n\n"
    for c in ctors do
      unless c.fields.isEmpty do out := out ++ mutator c s!"{m}{c.strukt}Mut{tparams}" mt tl
    let arms := String.join <| ctors.toList.map fun c =>
      if c.fields.isEmpty then s!"            {c.layout.ctorInfo.cidx} => \{ drop(self); {m}Mut::{c.variant} }\n"
      else s!"            {c.layout.ctorInfo.cidx} => {m}Mut::{c.variant}({m}{c.strukt}Mut(self.unshared_obj())),\n"
    out := out ++ s!"impl{tparams} Obj<{mt}> \{\n    /// The value by its constructor, exclusive: itself when it is, else a copy sharing its fields.\n    pub fn into_mut(self) -> {m}Mut{tparams} \{\n        match self.borrow().obj_tag() \{\n{arms}            t => unreachable!(\"a {e.name} of constructor index \{t}\"),\n        }\n    }\n}\n\n"
  return (out, ctors)

def run (entries : Array VEntry) : MetaM String := do
  let mut known : Known := {}
  let mut seen : Std.HashMap String Name := {}
  for e in entries do
    if let some other := seen[e.marker]? then throwError "{e.name} and {other} have the same marker {e.marker}"
    seen := seen.insert e.marker e.name
    let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
    known := known.insert e.name (e.marker, ← typeParams iv)
  let mut body := ""
  let mut layouts := ""
  for e in entries do
    let (out, ctors) ← emitType known e
    body := body ++ out
    for c in ctors do
      let i := c.layout.ctorInfo
      layouts := layouts ++ s!"    Layout \{ name: \"{c.runtime}\", cidx: {i.cidx}, size: {i.size}, usize: {i.usize}, ssize: {i.ssize} },\n"
  let header := "//! Generated by `lake exe leap-views ../lean-rt/src/views.list` in `leap/lean-meta` (`Views.lean`); the test\n//! `views_are_current` checks that it is current. Typed views of the Lean types `views.list` names, at the layouts\n//! stock's compiler gives them.\n#![allow(clippy::all, unused_mut, unused_imports)]\nuse crate::interp::{trap, Host, R, Rt};\nuse crate::obj::{Any, Erasable, Obj, Ref};\nuse crate::view::{Array, Layout, List, Nat, Opt, Prod, StRef, Str};\nuse crate::verified::{Ctor, Shape, Shapes};\nuse std::marker::PhantomData;\n\n"
  return header ++ body ++ s!"/// The constructors these views read, as every compiled use must build them.\npub const LAYOUTS: &[Layout] = &[\n{layouts}];\n"

def parseEntry (l : String) : Option VEntry :=
  match (l.splitOn " ").filter (!·.isEmpty) with
  | [n] => some { name := n.toName, marker := defaultMarker n.toName, hosted := false }
  | [n, "hosted"] => some { name := n.toName, marker := defaultMarker n.toName, hosted := true }
  | [n, "as", m] => some { name := n.toName, marker := m, hosted := false }
  | [n, "as", m, "hosted"] => some { name := n.toName, marker := m, hosted := true }
  | _ => none

/-- A function the host calls (a line of the calls list): its name and its stub's Rust name. -/
structure CEntry where
  name : Name
  rust : String

/-- The name whose text is `s`, a numeric component (a private name's) as a number. -/
def nameOfText (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => match c.toNat? with | some k => .num n k | none => .str n c) .anonymous

def parseCall (l : String) : Option CEntry :=
  match (l.splitOn " ").filter (!·.isEmpty) with
  | [n] => match nameOfText n with
    | .str _ s => some { name := nameOfText n, rust := snake ((s.replace "?" "").replace "!" "") }
    | _ => none
  | [n, "as", r] => some { name := nameOfText n, rust := r }
  | _ => none

/-- The Rust type of a value the IR passes as `ty`, of erased LCNF type `lean`: a handle (borrowed when `borrow`) of
the type's marker, or the scalar. -/
def callType (known : Known) (ty : IR.IRType) (borrow : Bool) (lean : Expr) : MetaM String := do
  let marker := do
    if lean.hasLooseBVars then return "Any" else tyMarker known {} lean
  match ty with
  | .object | .tobject | .tagged | .struct .. | .union .. =>
    let m ← marker
    return if borrow then s!"Ref<'_, {m}>" else s!"Obj<{m}>"
  -- The world token (`void`) is irrelevant as an erased value is: a boxed zero.
  | .erased | .void => return "Erased"
  | .uint8 => return if lean.isConstOf ``Bool then "bool" else "u8"
  | .uint16 => return "u16"
  | .uint32 => return "u32"
  | .uint64 => return "u64"
  | .usize => return "usize"
  | .float => return "f64"
  | .float32 => return "f32"

/-- `s` on one line: each run of whitespace a single space. -/
def oneLine (s : String) : String :=
  (s.foldl (fun (out, space) c => if c.isWhitespace then (out, true)
    else ((if space && !out.isEmpty then out.push ' ' else out).push c, false)) ("", false)).1

/-- `n` arrows of `ty` dropped: the result type of a function of `n` parameters. -/
def dropArrows : Nat → Expr → Expr
  | n + 1, .forallE _ _ b _ => dropArrows n b
  | _, ty => ty

/-- `name` if it is a constant, else the nearest of its prefixes that is one. -/
def sourceOf (env : Environment) : Name → Option Name
  | .anonymous => none
  | n@(.str p _) | n@(.num p _) => if env.contains n then some n else sourceOf env p

/-- Of a reduced-arity form `w._redArg` that the IR declaration of `w` applies: `w`, and for each of its parameters the
position of `w`'s parameter it receives (`none` for an irrelevant argument). -/
partial def redArgOf (env : Environment) (name : Name) : Option (Name × Array (Option Nat)) := do
  let .str w "_redArg" := name | none
  let .fdecl (xs := xs) (body := b) .. ← IR.findEnvDecl env w | none
  let ys ← reduced b
  return (w, ys.map fun | .var x => xs.findIdx? (·.x == x) | .erased => none)
where
  reduced : IR.FnBody → Option (Array IR.Arg)
    | .vdecl _ _ (.fap c ys) b => if c == name then some ys else reduced b
    | .jdecl _ _ v b => reduced v <|> reduced b
    | .case _ _ _ alts => alts.findSome? (reduced ·.body)
    | b => if b.isTerminal then none else reduced b.body

/-- The parameters (name and Rust type) and result type of `name`'s IR declaration, each at its LCNF type's marker,
and the doc line naming its Lean type. -/
def declTypes (known : Known) (name : Name) : MetaM (Array (String × String) × String × String) := do
  let env ← getEnv
  let some ir := IR.findEnvDecl env name | throwError "{name} has no IR declaration"
  -- A boxed variant (`f._boxed`) has no LCNF declaration: it takes its function's parameters, boxed.
  let boxed := name.isStr && name.getString! == "_boxed" && (getDeclCore? env monoExt name.getPrefix).isSome
  let some mono := getDeclCore? env monoExt (if boxed then name.getPrefix else name) | throwError "{name} has no LCNF declaration"
  let (ps, ret) := (ir.params, ir.resultType)
  unless mono.params.size == ps.size do
    throwError "{name}: {mono.params.size} LCNF parameters, {ps.size} in its IR"
  -- A compiler variant (`f._redArg`, `f._override`, a specialization `f._at_.g.spec_0`) has no constant: the doc
  -- shows the type of the function it comes from, the nearest prefix of its name that is a constant (the components
  -- of a specialization after `_at_` name none).
  let some source := sourceOf env name | throwError "{name} comes from no constant"
  -- The parameters' Lean types, the monads unfolded, when they are the IR's: where the LCNF type erases a parameter's
  -- (an `ST.Ref` is an opaque pointer there), its Lean type gives the marker.
  let typed := source == name || (boxed && source == name.getPrefix)
  -- A reduced-arity form's parameters are those of its wrapper's that it receives.
  let leanTys : Array String ← if typed then
      forallTelescopeReducing (← getConstInfo source).type fun xs _ => do
        if xs.size != ps.size then return #[]
        (List.range xs.size).toArray.mapM fun j => do callType known ps[j]!.ty ps[j]!.borrow (← xs[j]!.fvarId!.getType)
    else match redArgOf env name with
      | some (w, at_) =>
        if !env.contains w || at_.size != ps.size then pure #[] else
        forallTelescopeReducing (← getConstInfo w).type fun xs _ => do
          let some wir := IR.findEnvDecl env w | return #[]
          if xs.size != wir.params.size then return #[]
          (List.range ps.size).toArray.mapM fun j => do
            let some k := at_[j]! | return ""
            callType known ps[j]!.ty ps[j]!.borrow (← xs[k]!.fvarId!.getType)
      -- Another variant's (a specialization's) parameters at their base-phase LCNF types, which keep what the mono
      -- phase erases.
      | none => match getDeclCore? env baseExt name with
        | some base =>
          if base.params.size != ps.size then pure #[] else
          (List.range ps.size).toArray.mapM fun j => do
            try callType known ps[j]!.ty ps[j]!.borrow base.params[j]!.type catch _ => pure ""
        | none => pure #[]
  let mut args := #[]
  let mut names : Std.HashSet String := {}
  for h : j in [0:ps.size] do
    let p := mono.params[j]!
    let n := fieldName p.binderName j
    let n := if names.contains n || n == "rt" then s!"{n}{j}" else n
    names := names.insert n
    let t ← callType known ps[j].ty ps[j].borrow p.type
    let lean := leanTys[j]?.filter fun l => l.startsWith "Obj<" || l.startsWith "Ref<"
    let t := if t == "Obj<Any>" || t == "Ref<'_, Any>" then lean.getD t else t
    args := args.push (n, t)
  let result ← callType known ret false (dropArrows ps.size mono.type)
  -- A result the LCNF type erases (an `ST.Ref`, an opaque pointer there, as an `IO.Ref` constant is): its Lean type
  -- gives the marker.
  let result ← if result == "Obj<Any>" && source == name then
      forallBoundedTelescope (← getConstInfo name).type ps.size fun xs r => do
        if xs.size != ps.size then return result
        let t ← callType known ret false r
        return if t.startsWith "Obj<StRef<" then t else result
    else pure result
  let lean := oneLine (toString (← ppExpr (← getConstInfo source).type))
  let doc := if source == name then s!"`{name} : {lean}`" else s!"`{name}`, of `{source} : {lean}`"
  return (args, result, doc)

/-- The stub of `e` (index `i` in the runtime's table): a function taking the declaration's parameters as the IR passes
them, at their LCNF types' markers, and giving its result likewise; and the row of its signature. -/
def emitCall (known : Known) (i : Nat) (e : CEntry) : MetaM (String × String) := do
  let (args, result, doc) ← declTypes known e.name
  let params := String.join (args.toList.map fun (n, t) => s!", {n}: {t}")
  let tuple := String.join (args.toList.map fun (n, _) => s!"{n}, ")
  let stub := s!"/// {doc}\n#[inline(always)]\npub fn {e.rust}<H: Host>(rt: &mut Rt<H>{params}) -> R<{result}> \{\n    rt.call_stub({i}, ({tuple}))\n}\n\n"
  let passes := ", ".intercalate (args.toList.map fun (_, t) => s!"<{t.replace "'_" "'static"} as Param>::PASS")
  let row := s!"    (\"{e.name}\", Sig \{ params: &[{passes}], result: <{result.replace "'_" "'static"} as Param>::PASS }),\n"
  return (stub, row)

/-- The signature of `e`, a function the host replaces: its parameters' and result's types, and how it reads them
from a call's arguments. -/
def emitSig (known : Known) (e : CEntry) : MetaM String := do
  let (args, result, doc) ← declTypes known e.name
  let ty := camel e.rust
  let params := String.join (args.toList.map fun (_, t) => s!"{t.replace "'_" "'a"}, ")
  let gets := String.join ((List.range args.size).map fun i => s!"args.get({i}), ")
  let passes := ", ".intercalate (args.toList.map fun (_, t) => s!"<{t.replace "'_" "'static"} as Param>::PASS")
  -- Each object parameter's marker, for reading a closure's held argument at its declared type.
  let marker (t : String) : Option String :=
    let inner (n : Nat) := String.ofList ((t.toList.drop n).dropLast)
    if t.startsWith "Obj<" then some (inner 4)
    else if t.startsWith "Ref<'_, " then some (inner 8) else none
  let params_at := String.join ((List.range args.size).filterMap fun j =>
    (marker args[j]!.2).map fun m => s!"impl ParamAt<{j}> for {ty} \{ type T = {m}; }\n")
  return s!"/// {doc}\npub enum {ty} \{}\n\n{params_at}impl Signature for {ty} \{\n    const NAME: &'static str = \"{e.name}\";\n    const SIG: &'static Sig = &Sig \{ params: &[{passes}], result: <{result} as Give>::PASS };\n    type Params<'a> = ({params});\n    type Result = {result};\n    #[inline(always)]\n    fn unpack(args: PrimArgs<'_>) -> Self::Params<'_> \{ ({gets}) }\n}\n\n"

def runCalls (views : Array VEntry) (calls : Array CEntry) : MetaM String := do
  let mut known : Known := {}
  for e in views do
    let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
    known := known.insert e.name (e.marker, ← typeParams iv)
  let mut seen : Std.HashMap String Name := {}
  let mut stubs := ""
  let mut rows := ""
  for h : i in [0:calls.size] do
    let e := calls[i]
    if let some other := seen[e.rust]? then throwError "{e.name} and {other} have the same stub name {e.rust}"
    seen := seen.insert e.rust e.name
    let (stub, row) ← emitCall known i e
    stubs := stubs ++ stub
    rows := rows ++ row
  let header := "//! Generated by `lake exe leap-views calls ../lean-rt/src/views.list ../lean-rt/src/calls.list` in `leap/lean-meta`\n//! (`Views.lean`); the test `views_are_current` checks that it is current. The Lean functions the host calls, which\n//! `calls.list` names: each a function taking the declaration's parameters as its IR passes them, at the typed views\n//! of their Lean types, which [`Rt::resolve_calls`] checks against the loaded declaration.\n#![allow(clippy::all, unused_imports)]\nuse crate::interp::{Host, R, Rt};\nuse crate::obj::{Any, Obj, Ref};\nuse crate::typed::{Erased, Param, Sig};\nuse crate::view::{Array, List, Nat, Opt, Prod, StRef, Str};\nuse crate::views::*;\n\n"
  return header ++ stubs ++ s!"/// Each function's name and signature, by its index.\npub const CALLS: &[(&str, Sig)] = &[\n{rows}];\n"

def runOverrides (views : Array VEntry) (overrides : Array CEntry) : MetaM String := do
  let mut known : Known := {}
  for e in views do
    let .inductInfo iv ← getConstInfo e.name | throwError "{e.name} is not an inductive type"
    known := known.insert e.name (e.marker, ← typeParams iv)
  let mut seen : Std.HashMap String Name := {}
  let mut out := ""
  for e in overrides do
    if let some other := seen[camel e.rust]? then throwError "{e.name} and {other} have the same signature name {camel e.rust}"
    seen := seen.insert (camel e.rust) e.name
    out := out ++ (← emitSig known e)
  let header := "//! Generated by `lake exe leap-views overrides ../lean-rt/src/views.list ../lean-rt/src/overrides.list` in\n//! `leap/lean-meta` (`Views.lean`); the test `views_are_current` checks that it is current. The signatures of the Lean\n//! functions the host replaces, which `overrides.list` names, from their declarations: what a primitive replacing one\n//! takes and gives (`prim! { fn name(rt) for overrides::F => (…) -> … }`, registered by `Rt::over_sig`).\n#![allow(clippy::all, unused_imports)]\nuse crate::obj::{Any, Obj, Ref};\nuse crate::typed::{Erased, Give, Param, ParamAt, PrimArgs, Sig, Signature};\nuse crate::view::{Array, List, Nat, Opt, Prod, StRef, Str};\nuse crate::views::*;\n\n"
  return header ++ out

def readList {α} (list : String) (parse : String → Option α) (form : String) : IO (Array α) := do
  let mut out := #[]
  for l in ← IO.FS.lines list do
    if (l.splitOn " ").all (·.isEmpty) then continue
    let some e := parse l | throw <| IO.userError s!"{list}: not `{form}`: {l}"
    out := out.push e
  return out

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let ctx : Core.Context := { fileName := "<views>", fileMap := default, maxHeartbeats := 0 }
  match args with
  | [list] =>
    let entries ← readList list parseEntry "NAME [as MARKER] [hosted]"
    let env ← importModules #[{ module := `Lean }, { module := `LeapMeta }] {}
    let (out, _) ← (run entries).run' {} |>.toIO ctx { env }
    IO.print out
  | ["calls", views, calls] =>
    let entries ← readList views parseEntry "NAME [as MARKER] [hosted]"
    let calls ← readList calls parseCall "NAME [as STUB]"
    let env ← importModules #[{ module := `Lean }, { module := `LeapMeta }] {}
    let (out, _) ← (runCalls entries calls).run' {} |>.toIO ctx { env }
    IO.print out
  | ["overrides", views, overrides] =>
    let entries ← readList views parseEntry "NAME [as MARKER] [hosted]"
    let overrides ← readList overrides parseCall "NAME [as SIGNATURE]"
    let env ← importModules #[{ module := `Lean }, { module := `LeapMeta }] {}
    let (out, _) ← (runOverrides entries overrides).run' {} |>.toIO ctx { env }
    IO.print out
  | _ => throw <| IO.userError "usage: leap-views LIST | leap-views calls VIEWS CALLS | leap-views overrides VIEWS OVERRIDES"
