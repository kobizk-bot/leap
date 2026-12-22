-- No local section before the open: the anonymous namespace must come from imports.
open _root_ renaming Nat → MyNat, Nat.succ → nextNat, Inhabited → HasDefault

example : MyNat := nextNat 0
example {α : Type} [HasDefault α] : α := default
