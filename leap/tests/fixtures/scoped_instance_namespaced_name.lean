module
public section

class Arch (α : Type) : Prop where

/-- A scoped instance named `A.b` declared outside any namespace: `expandDeclNamespace?` puts it in namespace `A`. -/
scoped instance (priority := 100) Lin.toArch : Arch Nat := ⟨⟩

namespace Lin
example : Arch Nat := inferInstance
end Lin
