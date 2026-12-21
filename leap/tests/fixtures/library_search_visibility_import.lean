module

public section

namespace LibraryVisibility

axiom Hidden : Type

theorem needsHidden (_ : Hidden) (p : Prop) (h : p) : p := h

theorem visible (p : Prop) (h : p) : p := h

end LibraryVisibility
