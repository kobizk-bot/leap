module

import CompPoly.Fields.Goldilocks.Fast

public section

/-! Imports the box module privately: an importer that needs this module's IR needs the box's IR, not its data. -/

def irOnlyUser : Nat := (IrOnlyBox.mk 1).val
