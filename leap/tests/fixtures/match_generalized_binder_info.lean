import Mathlib.Data.Set.Prod

namespace MatchGeneralizedBinderInfo

variable {α β : Type*}

#guard_msgs in
theorem prod_subset_iff (s : Set α) (t : Set β) (P : Set (α × β)) :
    s ×ˢ t ⊆ P ↔ ∀ x ∈ s, ∀ y ∈ t, (x, y) ∈ P :=
  ⟨fun h _ hx _ hy => h (Set.mk_mem_prod hx hy), fun h ⟨_, _⟩ hp => h _ hp.1 _ hp.2⟩

end MatchGeneralizedBinderInfo
