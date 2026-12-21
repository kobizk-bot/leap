import Layered.Stateful.EngineNamesSlice0
import Layered.Stateful.EngineNamesSlice1
import Layered.Stateful.EngineNamesSlice2
import Layered.Stateful.EngineNamesSlice3
import Layered.Stateful.EngineNamesSlice4
import Layered.Stateful.EngineNamesSlice5
import Layered.Stateful.EngineNamesSlice6
import Layered.Stateful.EngineNamesSlice7
import Layered.Stateful.EngineNamesSlice8
import Layered.Stateful.EngineNamesSlice9
import Layered.Stateful.EngineNamesSlice10
import Layered.Stateful.EngineNamesSlice11
import Layered.Stateful.EngineNamesSlice12
import Layered.Stateful.EngineNamesSlice13
import Layered.Stateful.EngineNamesSlice14
import Layered.Stateful.EngineNamesSlice15

/-! Name-handle preservation for the evaluator's mutual fixpoint and its callers. -/

set_option autoImplicit false

open Lean Elab Meta Command Tactic
open Aeneas Aeneas.Std Result Kernel
open Layered.Stateful

elab "assemble_names_frames " frames:ident : tactic => do
  Layered.Check.EvaluatorFrame.assemble (← Layered.Check.EvaluatorFrame.evaluatorComponents) `names_step frames

namespace Layered.Stateful

-- Assemble the step proofs for the full evaluator block.
private theorem evaluator_keeps_names : CoreNamesFrames Proof.Core.functions := by
  apply Proof.Core.induct CoreNamesFrames CoreNamesFrames.admissible
  intro fs frames
  unfold CoreNamesFrames
  assemble_names_frames frames

elab "names_from_core " getter:ident : tactic => withMainContext do
  let component ← realizeGlobalConstNoOverloadWithInfo getter
  let components ← Layered.Check.EvaluatorFrame.evaluatorComponents
  let some index := components.idxOf? component | throwError "expected evaluator component"
  let proof := Layered.Check.EvaluatorFrame.frameProjection index components.size (mkConst ``evaluator_keeps_names)
  closeMainGoal `names_from_core proof

/-- Expose a component's frame under the evaluator function's extracted name. -/
elab "derive_core_names_frame " fn:ident : command => do
  let source := fn.getId
  let getter := mkIdent (`Proof.Core ++ source.replacePrefix `Kernel.nbe.Engine .anonymous)
  let equation := mkIdent (getter.getId ++ `eq_functions)
  let frame := mkIdent (source ++ `NamesFrame)
  let theoremName := mkIdent (source ++ `names_kept)
  liftTermElabM do
    let predicate ← coreNamesFrameType getter.getId (mkConst source)
    addDecl (.defnDecl {
      «name» := frame.getId
      levelParams := []
      type := mkSort .zero
      value := predicate
      hints := .regular 0
      safety := .safe })
  elabCommand (← `(command|
    theorem $theoremName:ident : $frame := by
      unfold $frame
      rw [← $equation]
      names_from_core $getter))

end Layered.Stateful

derive_core_names_frame Kernel.nbe.Engine.eval
derive_core_names_frame Kernel.nbe.Engine.infer
derive_core_names_frame Kernel.nbe.Engine.whnf
derive_core_names_frame Kernel.nbe.Engine.conv_types
derive_core_names_frame Kernel.nbe.Engine.conv
derive_core_names_frame Kernel.nbe.Engine.step
derive_core_names_frame Kernel.nbe.Engine.static_proof
derive_core_names_frame Kernel.nbe.Engine.infer_for_conv
helper_names_type Kernel.nbe.Engine.conv_entry_loop
theorem Kernel.nbe.Engine.conv_entry_loop.names_kept :
    Kernel.nbe.Engine.conv_entry_loop.NamesFrame := by
  unfold Kernel.nbe.Engine.conv_entry_loop.NamesFrame
  intro c
  partial_induct Kernel.nbe.Engine.conv_entry_loop
  intro loop ih self x y e ctx out call hphys hkey hself he
  obtain ⟨b, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases b with
  | true =>
    cases Result.ok_injective call
    exact ⟨trivial, hself⟩
  | false =>
    obtain ⟨⟨rSc, e1⟩, hsc, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨hrSc, he1⟩ := Kernel.nbe.Engine.same_closure.names_kept c self x y (rSc, e1) hsc hphys hkey hself
    cases rSc with
    | Err f =>
      cases Result.ok_injective call
      exact ⟨hrSc, he1⟩
    | Ok bSc =>
      cases bSc with
      | true =>
        cases Result.ok_injective call
        exact ⟨trivial, he1⟩
      | false =>
        obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        obtain ⟨b1, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        obtain ⟨s, hs, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        have hsK : KeepsNames.keeps c s := by
          clear call
          cases b1 with
          | false => cases Result.ok_injective hs; exact he1
          | true =>
            obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
            obtain ⟨b2, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
            cases b2 with
            | false => cases Result.ok_injective hs; exact he1
            | true =>
              obtain ⟨⟨r1, e2⟩, hst, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
              obtain ⟨hr1, he2⟩ := Kernel.nbe.Engine.step.names_kept c e1 x false (r1, e2) hst hphys hkey he1
              cases r1 with
              | Err f => cases Result.ok_injective hs; exact ⟨hr1, he2⟩
              | Ok opt =>
                cases opt with
                | none => cases Result.ok_injective hs; exact he2
                | some x2 => cases Result.ok_injective hs; exact ⟨he2, trivial, trivial, he, trivial⟩
        cases s with
        | inr s1 =>
          cases s1 with
          | inr p => cases Result.ok_injective call; exact hsK
          | inl t =>
            rcases t with ⟨e2, x2, y2, e', c'⟩
            exact ih e2 x2 y2 e' c' out call hphys hkey hsK.1 hsK.2.2.2.1
        | inl e2 =>
          obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨b2, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨s1, hs1, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          have hs1K : KeepsNames.keeps c s1 := by
            clear call
            cases b2 with
            | false => cases Result.ok_injective hs1; exact hsK
            | true =>
              obtain ⟨_, -, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
              obtain ⟨b3, -, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
              cases b3 with
              | false => cases Result.ok_injective hs1; exact hsK
              | true =>
                obtain ⟨⟨r1, e3⟩, hst, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
                obtain ⟨hr1, he3⟩ := Kernel.nbe.Engine.step.names_kept c e2 y false (r1, e3) hst hphys hkey hsK
                cases r1 with
                | Err f => cases Result.ok_injective hs1; exact ⟨hr1, he3⟩
                | Ok opt =>
                  cases opt with
                  | none => cases Result.ok_injective hs1; exact he3
                  | some y3 => cases Result.ok_injective hs1; exact ⟨he3, trivial, trivial, he, trivial⟩
          cases s1 with
          | inr s2 =>
            cases s2 with
            | inr p => cases Result.ok_injective call; exact hs1K
            | inl t =>
              rcases t with ⟨e3, x3, y3, e', c'⟩
              exact ih e3 x3 y3 e' c' out call hphys hkey hs1K.1 hs1K.2.2.2.1
          | inl e3 =>
            obtain ⟨⟨b3, e4⟩, hsoa, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            have he4 := (Kernel.nbe.Engine.same_opaque_atom.names_kept c e3 x y (b3, e4) hsoa hphys hkey hs1K).2
            cases b3 with
            | true => exact Kernel.nbe.Engine.conv.names_kept c e4 x y out call hphys hkey he4
            | false =>
              obtain ⟨⟨r1, e5⟩, hc1, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
              obtain ⟨hr1, he5⟩ := Kernel.nbe.Engine.check_proj_opaque.names_kept c e4 x (r1, e5) hc1 hphys hkey he4
              cases r1 with
              | Err f => cases Result.ok_injective call; exact ⟨hr1, he5⟩
              | Ok _ =>
                obtain ⟨⟨r2, e6⟩, hc2, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                obtain ⟨hr2, he6⟩ := Kernel.nbe.Engine.check_proj_opaque.names_kept c e5 y (r2, e6) hc2 hphys hkey he5
                cases r2 with
                | Err f => cases Result.ok_injective call; exact ⟨hr2, he6⟩
                | Ok _ =>
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  obtain ⟨cheap, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  cases cheap with
                  | true => exact Kernel.nbe.Engine.conv.names_kept c e6 x y out call hphys hkey he6
                  | false =>
                    obtain ⟨_, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                    obtain ⟨b5, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                    cases b5 with
                    | true => exact Kernel.nbe.Engine.conv.names_kept c e6 x y out call hphys hkey he6
                    | false =>
                      obtain ⟨⟨r3, e7⟩, hsp, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                      obtain ⟨hr3, he7⟩ := Kernel.nbe.Engine.static_proof.names_kept c e6 x (r3, e7) hsp hphys hkey he6
                      cases r3 with
                      | Err f => cases Result.ok_injective call; exact ⟨hr3, he7⟩
                      | Ok _ =>
                        obtain ⟨b6, -, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                        cases b6 with
                        | false => exact Kernel.nbe.Engine.conv.names_kept c e7 x y out call hphys hkey he7
                        | true =>
                          obtain ⟨⟨r4, e8⟩, hifc, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                          obtain ⟨hr4, he8⟩ := Kernel.nbe.Engine.infer_for_conv.names_kept c e7 x (r4, e8) hifc hphys hkey he7
                          cases r4 with
                          | Err f => cases Result.ok_injective call; exact ⟨hr4, he8⟩
                          | Ok _ => exact Kernel.nbe.Engine.conv.names_kept c e8 x y out call hphys hkey he8
derive_names_frame Kernel.nbe.Engine.conv_entry
derive_core_names_frame Kernel.nbe.Engine.apply
derive_core_names_frame Kernel.nbe.Engine.apply_spine
derive_core_names_frame Kernel.nbe.Engine.instantiate
derive_core_names_frame Kernel.nbe.Engine.sort_level
derive_core_names_frame Kernel.nbe.Engine.source_sort_level
