set_option trace.Meta.synthInstance.cache true

class Foo (α : Type) where

/-- trace: [Meta.synthInstance.cache] new: Foo α -/
#guard_msgs in
@[reducible] def f1 (α : Type) [Foo α] : Foo α := inferInstance

/-- trace: [Meta.synthInstance.cache] cached: Foo β -/
#guard_msgs in
@[reducible] def f2 (β : Type) [Foo β] : Foo β := inferInstance
