import Lake
open Lake DSL

package «ts-examples»

require «js-semantics» from "../semantics"

input_dir sortingSources where
  path := "sorting"
  text := true

input_dir generatedSources where
  path := "generated"
  text := true

input_dir theAlgorithmsSources where
  path := "thealgorithms"
  text := true

input_dir esToolkitSources where
  path := "estoolkit"
  text := true

input_file generator where
  path := "../parse/verify.ts"
  text := true

input_file parser where
  path := "../parse/ts2ast.ts"
  text := true

input_file serializer where
  path := "../parse/serialize.mjs"
  text := true

input_file contracts where
  path := "../parse/contracts.ts"
  text := true

input_file specDeclaration where
  path := "../parse/spec.d.ts"
  text := true

@[default_target]
lean_lib Sorting where
  extraDepTargets := #[`sortingSources, `generator, `parser, `serializer, `contracts, `specDeclaration]

@[default_target]
lean_lib Generated where
  extraDepTargets := #[`generatedSources, `generator, `parser, `serializer, `contracts, `specDeclaration]

@[default_target]
lean_lib TheAlgorithms where
  weakLeanArgs := #["-j1"]
  extraDepTargets := #[`theAlgorithmsSources, `generator, `parser, `serializer, `contracts, `specDeclaration]

@[default_target]
lean_lib EsToolkit where
  extraDepTargets := #[`esToolkitSources, `generator, `parser, `serializer, `contracts, `specDeclaration]

@[default_target]
lean_lib Display where
  weakLeanArgs := #["-j1"]

input_dir shallowSources where
  path := "thealgorithms/shallow"
  text := true

lean_lib TheAlgorithmsShallow where
  weakLeanArgs := #["-j1"]
  extraDepTargets := #[`shallowSources, `generator, `parser, `serializer, `contracts, `specDeclaration]
