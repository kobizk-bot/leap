class HasToken (α : Type) where
  token : α

class AcceptsToken (α : Type) [HasToken α] : Prop where
  valid : True

namespace Tokens
scoped instance : HasToken Nat := ⟨0⟩
end Tokens

open scoped Tokens in
variable [AcceptsToken Nat] in
example : Nat := HasToken.token
