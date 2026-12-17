import JS.Json

open JS

private def decode (text : String) : Except String JS.Module :=
  Lean.Json.parse text >>= JS.Module.ofJson "$"

private def decodeProgram (text : String) : Except String JS.Program :=
  Lean.Json.parse text >>= JS.Program.ofJson

private def fields (body : String) : String :=
  "{\"body\":" ++ body ++ ",\"requests\":[],\"imports\":[],\"exports\":[],\"indirectExports\":[],\"starExports\":[]}"

#guard (decode (fields "[]")).isOk
#guard (decode "{\"body\":[],\"exports\":[]}").isOk == false
#guard match decode (fields "[{\"tag\":\"empty\",\"args\":[null]}]") with
  | .error e => e == "$.body[0]: empty: expected 0 arguments, got 1"
  | _ => false
#guard match decode (fields "[{\"tag\":\"unknown\",\"args\":[]}]") with
  | .error e => e == "$.body[0]: unknown Stmt constructor unknown"
  | _ => false
#guard match decode "{\"body\":[],\"requests\":[\"./m.js\"],\"imports\":[{\"moduleRequest\":\"./m.js\",\"importName\":{\"tag\":\"namespaceObject\",\"args\":[]},\"localName\":\"ns\"}],\"exports\":[],\"indirectExports\":[{\"exportName\":\"y\",\"moduleRequest\":\"./m.js\",\"importName\":{\"tag\":\"name\",\"args\":[\"x\"]}}],\"starExports\":[\"./m.js\"]}" with
  | .ok m => m.imports == [⟨"./m.js", .namespaceObject, "ns"⟩] && m.indirectExports == [⟨"y", "./m.js", .name "x"⟩]
  | _ => false
#guard (decodeProgram ("{\"modules\":[{\"file\":\"a.js\",\"module\":" ++ fields "[]" ++ ",\"resolved\":[]}]}")).isOk
#guard (decodeProgram "{\"modules\":[]}").isOk == false
#guard match decodeProgram "{\"modules\":[{\"file\":\"a.js\",\"module\":{\"body\":[],\"requests\":[\"./b.js\"],\"imports\":[],\"exports\":[],\"indirectExports\":[],\"starExports\":[]},\"resolved\":[]}]}" with
  | .error e => e == "$.modules[0].resolved: the request ./b.js is not resolved"
  | _ => false
#guard match decodeProgram "{\"modules\":[{\"file\":\"a.js\",\"module\":{\"body\":[],\"requests\":[\"./b.js\"],\"imports\":[],\"exports\":[],\"indirectExports\":[],\"starExports\":[]},\"resolved\":[[\"./b.js\",1]]}]}" with
  | .error e => e == "$.modules[0].resolved: no module 1"
  | _ => false
#guard match Decode.jsString "$.literal" (.arr #[.num 65536]) with
  | .error e => e == "$.literal[0]: code unit exceeds 65535"
  | _ => false
#guard match Decode.number "$.literal" (.str "8000000000000000") with
  | .ok n => n.bits == 0x8000000000000000
  | _ => false
#guard (Decode.number "$" (.str "000000000000000A")).isOk == false
#guard (Decode.number "$" (.str "0")).isOk == false
#guard (Decode.pair Decode.string Decode.string "$" (.arr #[.str "x"])).isOk == false
#guard match Decode.expr "$" (.mkObj [("tag", .str "undefined"), ("args", .arr #[])]) with
  | .ok .undefined => true
  | _ => false
