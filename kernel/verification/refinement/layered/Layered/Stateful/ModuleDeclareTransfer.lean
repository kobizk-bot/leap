import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.Synthetic
import LeapRefinement.Transfer.Twin.ParseInstallM4

/-! Packed table reads for declaration names and copy screening. -/

-- The copy-screening loop uses registered agreements for both map lookups and the arena index.
derive_transfer_source Layered.Stateful.DeclareTransfer.decls_contains_key_L000_7_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6
  with "0"

derive_transfer_source Layered.Stateful.DeclareTransfer.names_index_L000_5_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9
  with "0.0"

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Transfer

theorem Layered.Stateful.DeclareTransfer.screen_copy_names_src {s : parse.Input} {ns : Slice U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.screen_copy_names s ns).eval
      (Twin.Body.Kernel.parse.views.Input.screen_copy_names s ns).entry q = ok (out, rest)) :
    parse.views.Input.screen_copy_names s ns = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.screen_copy_names.eq_body] at run
  unfold parse.views.Input.screen_copy_names
  exact parse.views.Input.screen_copy_names_loop_src keys names legal run
