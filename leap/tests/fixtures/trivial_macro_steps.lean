/-! `trivial` expands as Lean's macro of alternatives where its nodes show: each alternative's `Elab.step` trace node,
the `<;>` macro's expansion included. -/

/--
trace: [Elab.step] ✅️ expected type: Prop, term
    True
  [Elab.step.result] True
---
trace: [Elab.step] ✅️ expected type: True, term
    by trivial
  [Elab.step.result] ?_
---
trace: [Elab.step] ✅️ trivial
  [Elab.step] ✅️ trivial
    [Elab.step] ✅️ trivial
      [Elab.step] 💥️ (apply And.intro✝) <;> trivial
        [Elab.step] 💥️ focus
              apply And.intro✝
              with_annotate_state"<;>" skip
              all_goals trivial
          [Elab.step] 💥️ 
                apply And.intro✝
                with_annotate_state"<;>" skip
                all_goals trivial
            [Elab.step] 💥️ 
                  apply And.intro✝
                  with_annotate_state"<;>" skip
                  all_goals trivial
              [Elab.step] 💥️ apply And.intro✝
      [Elab.step] ✅️ apply True.intro✝
-/
#guard_msgs in
set_option pp.mvars false in
set_option trace.Elab.step true in
example : True := by
  trivial
