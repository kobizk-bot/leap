import Lean.Elab.ParseImportsFast

open Lean in
#eval show IO Unit from do
  for input in ["", "prelude\nimport Init.Core", "import\tA", "import A.B /-! import C -/",
      "module\npublic meta import all A.«B.C».D\nimport «»\nmeta import α₂",
      "/- nested /- comment -/ -/\nimport A.B\npublic def foo := 0",
      "import A.«B.C».D\nimport A.«B.C».α\nimport A.«B.C».3", "import A.B\nimport A.",
      "import A\npublic import B", "import A.«β", "import 1", "import", "/-",
      "/-/-/ import A", "import A\n/-", "/- a -", "import A /-", "public\timport A",
      "import A\ndef x := 1", "import A\ndef x := 2", "import A\ndef y := 2", "import A.B", "import A.C",
      "module\npublic meta imporX A", "module\npublic meta import A",
      "module\nimport allFoo", "module\nprelude\npublic section"] do
    let s := ParseImports.main input (ParseImports.whitespace input {})
    for file in ["Sample.lean", "Other.lean"] do
      match s.error? with
      | none =>
        let h ← parseImports' input file
        unless h.imports == s.imports && h.isModule == s.isModule do
          throw <| IO.userError s!"unexpected imports for {input}"
      | some msg =>
        let pos := input.toFileMap.toPosition s.pos
        let expected := s!"{file}:{pos.line}:{pos.column}: {msg}"
        let error? ← try
          discard <| parseImports' input file
          pure none
        catch e => pure (some e.toString)
        unless error? == some expected do
          throw <| IO.userError s!"unexpected diagnostic for {input}"
