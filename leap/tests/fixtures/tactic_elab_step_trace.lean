/-! `evalTactic`'s `Elab.step` trace node for each tactic step, the sequences included, with its terms' steps inside. -/

/--
trace: [Elab.step] ✅️ expected type: Prop, term
    True
  [Elab.step.result] True
---
trace: [Elab.step] ✅️ expected type: True, term
    by
      skip
      exact True.intro
  [Elab.step.result] ?m.1
---
trace: [Elab.step] ✅️ 
      skip
      exact True.intro
  [Elab.step] ✅️ 
        skip
        exact True.intro
    [Elab.step] ✅️ skip
    [Elab.step] ✅️ exact True.intro
      [Elab.step] ✅️ expected type: True, term
          True.intro
        [Elab.step.result] True.intro
-/
#guard_msgs in
set_option trace.Elab.step true in
example : True := by
  skip
  exact True.intro
