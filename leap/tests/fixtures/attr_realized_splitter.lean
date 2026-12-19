/-! The `grind` attribute of a definition, applied once the definition compiles, realizes its equations and the
splitter of its overlapping match; the splitter compiles within that realization, and code that uses it compiles. -/

@[grind] def attrRealizedSplitterBeq : Nat → Nat → Bool
  | 0, 0 => true
  | _, _ => false

def attrRealizedSplitterUse := @attrRealizedSplitterBeq.match_1.splitter
