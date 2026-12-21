import Lean.Parser.Command

-- Stock-vs-Leap parity for native transparency wrappers, `with_annotate_state`, and `end_local_scope`.

@[reducible] def wrapRed : Nat := 1
@[instance_reducible] def wrapInst : Nat := 2
@[implicit_reducible] def wrapImpl : Nat := 3
def wrapSemi : Nat := 4
@[irreducible] def wrapIrred : Nat := 5

example : wrapInst = 2 := by
  fail_if_success with_reducible rfl
  with_reducible_and_instances rfl

example : wrapImpl = 3 := by
  fail_if_success with_reducible_and_instances rfl
  with_implicit rfl

example : wrapIrred = 5 := by
  fail_if_success rfl
  with_unfolding_all rfl

example : wrapRed = 1 := by
  fail_if_success with_unfolding_none rfl
  -- Failing inner tactic restores transparency back to default.
  rfl

open scoped Lean.Parser.Tactic in
macro tk:"wrap_ann_rfl" : tactic => `(tactic| with_annotate_state $tk rfl)

example : wrapSemi = 4 := by
  wrap_ann_rfl

-- `end_local_scope` across nested scopes propagates only post-marker local attributes (`simp` & `instance`).
namespace WrapScope
  def marker : Nat := 7
  theorem preSimp : marker = 7 := rfl
  theorem postSimp : marker + 1 = 8 := rfl
  class WrapTag (n : Nat) where val : Nat
  @[instance_reducible] def instPre : WrapTag 1 := ⟨10⟩
  @[instance_reducible] def instPost : WrapTag 2 := ⟨20⟩
end WrapScope

open scoped Lean.Parser.Command.InternalSyntax in
macro "wrap_nested_in" pre:command ";;" post:command : command =>
  `(section
      $pre:command
      section
        end_local_scope 2
        $post:command
      end
    end)

wrap_nested_in
  attribute [local simp] WrapScope.preSimp
  ;;
  attribute [local simp] WrapScope.postSimp

example : WrapScope.marker + 1 = 8 := by simp

example : WrapScope.marker = 7 := by
  fail_if_success simp
  rfl

wrap_nested_in
  attribute [local instance] WrapScope.instPre
  ;;
  attribute [local instance] WrapScope.instPost

example : (inferInstance : WrapScope.WrapTag 2).val = 20 := rfl

-- `instPre` must not have escaped the scope.
/-- error: failed to synthesize instance of type class
  WrapScope.WrapTag 1

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : WrapScope.WrapTag 1 := inferInstance

-- Clearing an outer scope after an inner one already took entries (and hex depth numeral `0x2`)
-- must not leak the earlier entry outside the outer scope.
namespace WrapScope
  @[instance_reducible] def instMid : WrapTag 3 := ⟨30⟩
  @[instance_reducible] def instOut : WrapTag 4 := ⟨40⟩
end WrapScope

open scoped Lean.Parser.Command.InternalSyntax in
macro "wrap_stepped_in" mid:command ";;" out:command : command =>
  `(section
      section
        end_local_scope 1
        $mid:command
        end_local_scope 0x2
        $out:command
      end
    end)

wrap_stepped_in
  attribute [local instance] WrapScope.instMid
  ;;
  attribute [local instance] WrapScope.instOut

example : (inferInstance : WrapScope.WrapTag 4).val = 40 := rfl

/-- error: failed to synthesize instance of type class
  WrapScope.WrapTag 3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : WrapScope.WrapTag 3 := inferInstance
