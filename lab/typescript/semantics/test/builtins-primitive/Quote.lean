import JS.Builtins.JSON

open JS

/-- QuoteJSONString (§25.5.2.3) preserves surrogate pairs and line separators and escapes unpaired surrogates and controls. -/
def escapingChecks : List Bool := [
  Builtins.JSON.quote ⟨[0xd800, 0xdc00, 0xdfff, 0xd800]⟩ ==
    ⟨[34, 0xd800, 0xdc00, 92, 117, 100, 102, 102, 102, 92, 117, 100, 56, 48, 48, 34]⟩,
  Builtins.JSON.quote ⟨[34, 92, 8, 9, 10, 12, 13]⟩ ==
    JSString.ofString "\"\\\"\\\\\\b\\t\\n\\f\\r\"",
  Builtins.JSON.quote ⟨[0, 31]⟩ == JSString.ofString "\"\\u0000\\u001f\"",
  Builtins.JSON.quote ⟨[47, 0x2028, 0x2029]⟩ == ⟨[34, 47, 0x2028, 0x2029, 34]⟩]

#eval do
  unless escapingChecks.all id do throw (IO.userError "QuoteJSONString regression")
