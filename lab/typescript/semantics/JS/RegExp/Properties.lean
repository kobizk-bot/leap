import JS.RegExp.UnicodeProperties
import JS.RegExp.Pattern
import JS.RegExp.CharSet

/-!
# Unicode properties

The properties a UnicodePropertyValueExpression `\p{…}` names (§22.2.1.1, §22.2.2.9), by the
names and aliases of PropertyValueAliases.txt and PropertyAliases.txt, and their code points.
The binary properties of strings, which only the `v` flag admits, are not modelled.
-/

namespace JS.RegExp

/-- The names of a General_Category value or a Script value, or of a binary property, its
canonical name first. -/
def lookupName (names : List (List String)) (name : String) : Option String :=
  (names.find? (·.contains name)).bind (·.head?)

/-- The binary properties of strings (§22.2.1, table-binary-unicode-properties-of-strings). -/
def stringPropertyNames : List String :=
  ["Basic_Emoji", "Emoji_Keycap_Sequence", "RGI_Emoji_Modifier_Sequence", "RGI_Emoji_Flag_Sequence",
   "RGI_Emoji_Tag_Sequence", "RGI_Emoji_ZWJ_Sequence", "RGI_Emoji"]

/-- The property of `Name=Value`, if the name is a non-binary property's and the value one of its
values. -/
def namedProperty (name value : String) : Option UnicodeProperty :=
  if name == "General_Category" || name == "gc" then
    (lookupName Unicode.generalCategoryNames value).map .generalCategory
  else if name == "Script" || name == "sc" then
    (lookupName Unicode.scriptNames value).map (.script · false)
  else if name == "Script_Extensions" || name == "scx" then
    (lookupName Unicode.scriptNames value).map (.script · true)
  else none

/-- The property of a LoneUnicodePropertyNameOrValue: a General_Category value or a binary
property. -/
def loneProperty (name : String) : Option UnicodeProperty :=
  match lookupName Unicode.generalCategoryNames name with
  | some gc => some (.generalCategory gc)
  | none => (lookupName Unicode.binaryPropertyNames name).map .binary

def decodedTable (data : List (String × String)) : List (String × Intervals) :=
  data.map fun (name, d) => (name, (decodePairs d).toList)

def generalCategorySets : List (String × Intervals) := decodedTable Unicode.generalCategoryData

def scriptSets : List (String × Intervals) := decodedTable Unicode.scriptData

def binaryPropertySets : List (String × Intervals) := decodedTable Unicode.binaryPropertyData

def scriptExtensionsSets : List (Nat × Nat × List String) :=
  Unicode.scriptExtensionsData.map fun (r, names) =>
    match (decodePairs r).toList with
    | [(a, b)] => (a, b, names)
    | _ => (0, 0, [])

/-- The code points of a General_Category value by its short name; a value of one letter, or
`LC`, groups those of two letters. -/
def generalCategorySet (gc : String) : Intervals :=
  let members := if gc == "LC" then ["Lu", "Ll", "Lt"]
    else if gc.length == 1 then (generalCategorySets.map (·.1)).filter (·.startsWith gc)
    else [gc]
  Intervals.normalize (members.flatMap fun m => (generalCategorySets.lookup m).getD [])

/-- The code points whose Script is the value of the short name; those Scripts.txt does not list
are Unknown. -/
def scriptSet (sc : String) : Intervals :=
  if sc == "Zzzz" then
    Intervals.complement 0x10FFFF (Intervals.normalize (scriptSets.flatMap (·.2)))
  else
    let long := ((Unicode.scriptNames.find? (·.head? == some sc)).bind (·[1]?)).getD sc
    (scriptSets.lookup long).getD []

/-- The code points whose Script_Extensions contain the script of the short name: those
ScriptExtensions.txt lists with it, and those it does not list whose Script it is. -/
def scriptExtensionsSet (sc : String) : Intervals :=
  let listed := Intervals.normalize (scriptExtensionsSets.map fun (a, b, _) => (a, b))
  let withScript := scriptExtensionsSets.filterMap fun (a, b, names) =>
    if names.contains sc then some (a, b) else none
  Intervals.union (Intervals.diff (scriptSet sc) listed) withScript

/-- The code points of a property of single code points (CompileToCharSet of a
UnicodePropertyValueExpression, §22.2.2.9, before MaybeSimpleCaseFolding); a pattern with a
property of strings is never compiled. -/
def UnicodeProperty.set : UnicodeProperty → Intervals
  | .generalCategory gc => generalCategorySet gc
  | .script sc false => scriptSet sc
  | .script sc true => scriptExtensionsSet sc
  | .binary name => (binaryPropertySets.lookup name).getD []
  | .strings _ => []

end JS.RegExp
