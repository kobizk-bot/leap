import Lean
import CompPoly
open Lean Meta
run_meta do
  for name in ["LeapCongrDecFunctions.predicate", "LeapCongrDecFunctions.relation", "LeapCongrDecFunctions.proposition"] do
    let f ← mkConstWithFreshMVarLevels name.toName
    let info ← getFunInfo f
    let kinds ← getCongrSimpKinds f info
    let kinds := kinds.map fun k => Json.str <| match k with
      | .fixed => "fixed"
      | .fixedNoParam => "fixedNoParam"
      | .eq => "eq"
      | .cast => "cast"
      | .heq => "heq"
      | .subsingletonInst => "subsingletonInst"
    IO.println <| Json.compress <| Json.mkObj [
      ("congrKinds", toJson ((name ++ ".congr_simp").splitOn ".")), ("kinds", Json.arr kinds)]
