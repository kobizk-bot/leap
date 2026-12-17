import Lean
open Lean

/-- info: (true, leapX) -/
#guard_msgs in
#eval show IO Unit from do
  let ctx : Core.Context := { fileName := "<root>", fileMap := default }
  let env ← importModules #[{ module := `Aeneas }] {}
  let (_, s) ← (addDecl (.axiomDecl { name := `leapY, levelParams := [], type := mkConst `leapX, isUnsafe := false })).toIO ctx { env }
  let ty ← Prod.fst <$> (Meta.MetaM.run' (Meta.inferType (mkConst `leapY))).toIO ctx { env := s.env }
  IO.println (env.contains `leapX, ty)

/-- error: Unknown identifier `leapX` -/
#guard_msgs in
#check leapX
