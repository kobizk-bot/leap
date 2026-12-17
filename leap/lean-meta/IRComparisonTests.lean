import LeapMeta

open Lean IR

private def exampleDecl (swap : Bool) (dependency := false) (check := true) : IR.Decl := Id.run do
  let params : Array Param := #[⟨⟨1⟩, false, .tobject⟩, ⟨⟨2⟩, false, .tobject⟩]
  let a : Arg := .var ⟨3⟩
  let b : Arg := .var ⟨4⟩
  let p : Param := ⟨⟨5⟩, false, .usize⟩
  let q : Param := ⟨⟨6⟩, false, .usize⟩
  let mut joinParams := if swap then #[q, p] else #[p, q]
  let mut jumpArgs := if swap then #[b, a] else #[a, b]
  let mut callArgs := #[.var p.x, .var q.x]
  if dependency then
    joinParams := joinParams.push ⟨⟨9⟩, false, .usize⟩
    jumpArgs := jumpArgs.push (.var ⟨8⟩)
    callArgs := callArgs.push (.var ⟨9⟩)
  let result := FnBody.vdecl ⟨10⟩ .usize (.fap `combine callArgs) (.ret (.var ⟨10⟩))
  let castA (k : FnBody) := FnBody.vdecl ⟨3⟩ .usize (.unbox ⟨1⟩) (.dec ⟨1⟩ 1 check false k)
  let castB (k : FnBody) := FnBody.vdecl ⟨4⟩ .usize (.unbox ⟨2⟩) (.dec ⟨2⟩ 1 true false k)
  let inspect (k : FnBody) :=
    if dependency then FnBody.vdecl ⟨8⟩ .usize (.fap `inspect #[a]) k else k
  let jump := FnBody.jmp ⟨7⟩ jumpArgs
  let body := if swap then castB (castA (inspect jump)) else castA (inspect (castB jump))
  return .fdecl `test params .usize (.jdecl ⟨7⟩ joinParams result body) { maxJp := 0, maxVar := 0 }

private def canonicalBody (d : IR.Decl) : FnBody :=
  match Leap.canonIRDecl d with
  | .fdecl _ _ _ b _ => b
  | .extern .. => panic! "expected a function body"

run_meta do
  unless canonicalBody (exampleDecl false) == canonicalBody (exampleDecl true) do
    throwError "permuting a jump and its independent casts changed canonical IR"
  if canonicalBody (exampleDecl false true) == canonicalBody (exampleDecl true true) then
    throwError "a cast moved across an operation depending on another cast"
  if canonicalBody (exampleDecl false) == canonicalBody (exampleDecl true false false) then
    throwError "a changed ownership check compared equal"

private def tiedDecl (swap : Bool) (onlyLast := false) : IR.Decl :=
  let params : Array Param := #[⟨⟨1⟩, false, .tobject⟩, ⟨⟨2⟩, false, .tobject⟩, ⟨⟨3⟩, false, .uint8⟩]
  let p : Param := ⟨⟨4⟩, false, .tobject⟩
  let q : Param := ⟨⟨5⟩, false, .tobject⟩
  let j : JoinPointId := ⟨6⟩
  let a : Arg := .var ⟨1⟩
  let b : Arg := .var ⟨2⟩
  let jump (swapped : Bool) : FnBody := .jmp j (if swapped then #[b, a] else #[a, b])
  let sameArgs := FnBody.inc ⟨1⟩ 1 true false (.dec ⟨2⟩ 1 true false (.jmp j #[a, a]))
  let body := FnBody.case `Bool ⟨3⟩ .uint8 #[
    .ctor ⟨`Bool.false, 0, 0, 0, 0⟩ sameArgs,
    .ctor ⟨`Bool.true, 1, 0, 0, 0⟩ (jump (swap && !onlyLast)),
    .default (jump swap)]
  let dest := FnBody.dec p.x 1 true false (.dec q.x 1 true false (.ret .erased))
  .fdecl `tied params .void (.jdecl j (if swap then #[q, p] else #[p, q]) dest body) { maxJp := 0, maxVar := 0 }

run_meta do
  unless canonicalBody (tiedDecl false) == canonicalBody (tiedDecl true) do
    throwError "the same permutation at every jump to tied parameters changed canonical IR"
  if canonicalBody (tiedDecl false) == canonicalBody (tiedDecl true true) then
    throwError "an inconsistent permutation at one jump compared equal"

private def closureDecls (swap : Bool) (updateBoth := true) : Array IR.Decl :=
  let p : Param := ⟨⟨1⟩, false, .tobject⟩
  let q : Param := ⟨⟨2⟩, false, .tobject⟩
  let tail : Param := ⟨⟨3⟩, false, .uint8⟩
  let leaf := `make._lam_0
  let boxed := `make._lam_0._boxed
  let result (e : IR.Expr) := FnBody.vdecl ⟨4⟩ .tobject e (.ret (.var ⟨4⟩))
  let entry (name : Name) (swapped : Bool) :=
    let args := if swapped then #[Arg.var q.x, .var p.x] else #[.var p.x, .var q.x]
    Decl.fdecl name #[p, q] .tobject (result (.pap boxed args)) { maxJp := 0, maxVar := 0 }
  #[
    .fdecl leaf (if swap then #[q, p, tail] else #[p, q, tail]) .tobject
      (result (.fap `combine #[.var p.x, .var q.x, .var tail.x])) { maxJp := 0, maxVar := 0 },
    .fdecl boxed #[p, q, tail] .tobject (result (.fap leaf #[.var p.x, .var q.x, .var tail.x])) { maxJp := 0, maxVar := 0 },
    entry `make swap,
    entry `alsoMake (swap && updateBoth)
  ]

run_meta do
  let allowed := #[`make._lam_0, `make._lam_0._boxed]
  let normalized decls allowed := (Leap.canonIRClosures decls allowed).map toString
  unless normalized (closureDecls false) allowed == normalized (closureDecls true) allowed do
    throwError "a consistently permuted capture prefix changed canonical IR"
  if normalized (closureDecls false) allowed == normalized (closureDecls true false) allowed then
    throwError "an inconsistent capture permutation at one closure creation compared equal"
  if normalized (closureDecls false) #[] == normalized (closureDecls true) #[] then
    throwError "a capture permutation on a closure with an external signature compared equal"

run_meta do
  let p : Param := ⟨⟨1⟩, false, .tobject⟩
  let q : Param := ⟨⟨2⟩, false, .tobject⟩
  let canon (b : FnBody) := canonicalBody (.fdecl `release #[p, q] .void b { maxJp := 0, maxVar := 0 })
  let dec (k : FnBody) := FnBody.dec p.x 1 true false k
  let del (k : FnBody) := FnBody.del q.x k
  let inc (k : FnBody) := FnBody.inc p.x 1 true false k
  let ret := FnBody.ret .erased
  unless canon (dec (del ret)) == canon (del (dec ret)) do
    throwError "reordering independent releases changed canonical IR"
  if canon (del (inc (dec ret))) == canon (inc (del (dec ret))) then
    throwError "a deletion crossed an increment"
  let checked (k : FnBody) := FnBody.dec p.x 1 false false k
  if canon (dec (checked (del ret))) == canon (checked (dec (del ret))) then
    throwError "the order of releases of the same variable was lost"

private def repeatedCastDecl (swap : Bool) (releaseEarly := false) : IR.Decl :=
  let a : Param := ⟨⟨1⟩, false, .tobject⟩
  let b : Param := ⟨⟨2⟩, false, .tobject⟩
  let p : Param := ⟨⟨3⟩, false, .usize⟩
  let q : Param := ⟨⟨4⟩, false, .usize⟩
  let r : Param := ⟨⟨5⟩, false, .usize⟩
  let j : JoinPointId := ⟨6⟩
  let readA (output : Nat) (k : FnBody) := FnBody.vdecl ⟨output⟩ .usize (.unbox a.x) k
  let readB (k : FnBody) := FnBody.vdecl ⟨8⟩ .usize (.unbox b.x) (.dec b.x 1 true false k)
  let releaseA (k : FnBody) := FnBody.dec a.x 1 true false k
  let jump := FnBody.jmp j (if swap then #[.var ⟨8⟩, .var ⟨7⟩, .var ⟨9⟩] else #[.var ⟨7⟩, .var ⟨8⟩, .var ⟨9⟩])
  let finalA := if releaseEarly then releaseA (readA 9 jump) else readA 9 (releaseA jump)
  let body := if swap then readB (readA 7 finalA) else readA 7 (readB finalA)
  let result := FnBody.vdecl ⟨10⟩ .usize (.fap `combine #[.var p.x, .var q.x, .var r.x]) (.ret (.var ⟨10⟩))
  .fdecl `repeatedCast #[a, b] .usize (.jdecl j (if swap then #[q, p, r] else #[p, q, r]) result body) { maxJp := 0, maxVar := 0 }

run_meta do
  unless canonicalBody (repeatedCastDecl false) == canonicalBody (repeatedCastDecl true) do
    throwError "permuting independent inputs of a repeated cast changed canonical IR"
  if canonicalBody (repeatedCastDecl false) == canonicalBody (repeatedCastDecl true true) then
    throwError "a release moved before the last cast of its input"

run_meta do
  let a : Param := ⟨⟨1⟩, false, .tobject⟩
  let b : Param := ⟨⟨2⟩, false, .tobject⟩
  let p : Param := ⟨⟨3⟩, false, .tobject⟩
  let q : Param := ⟨⟨4⟩, false, .tobject⟩
  let j : JoinPointId := ⟨5⟩
  let ret := FnBody.ret .erased
  let jump := FnBody.jmp j #[.var a.x, .var b.x]
  let canon (dest : FnBody) :=
    canonicalBody (.fdecl `joinReleases #[a, b] .void (.jdecl j #[p, q] dest jump) { maxJp := 0, maxVar := 0 })
  let original := canon (.del p.x (.del q.x ret))
  unless original == canon (.del q.x (.del p.x ret)) do
    throwError "reordering releases changed the jump's parameter order"
  if original == canon (.dec p.x 1 true false (.del q.x ret)) then
    throwError "a decrement and a deletion compared equal"
