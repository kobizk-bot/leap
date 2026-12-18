module

public import LeapRefinement.Host.PageCacheReplies
public import LeapRefinement.Host.Concurrent

/-!
# Session-call `PagesRel` components for M6 (`SessionPagesABI`)

Exports the per-call argument predicate (`sessionArgsOK`), return predicate (`sessionRetOK`),
and coarse `Body.RelOK` preservation (`sessionEntry_relOK`) over `sessionABI` for direct reuse
by the M6 `PagesABI` instance in `Layered.Host.M6Refinement`. Session-surface exclusion of
page-cache creation remains separate via `Run.noSuperAlloc` and `Run.realized_noPagesGet` in
`SessionPages.lean`.
-/

@[expose] public section

namespace Leap.Host.SessionPagesABI

open Aeneas Aeneas.Std Result Kernel
open Leap.Statement Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.Host.PagesRel Leap.Host.PageCacheReplies

/-- Per-call argument validity for `sessionABI`: every input operand carries `InputOK P`. -/
def sessionArgsOK (P : PagesPred) : (c : Call) → SessionArgs c → Prop
  | .newInput _, _ => True
  | .mkStrName .., args => InputOK P args.val
  | .whnfUnder .., args => InputOK P args.val
  | .inferUnder .., args => InputOK P args.val
  | .defEqUnder .., args => InputOK P args.val
  | .commitCheckpoint .., args => InputOK P args.1
  | .rollbackCheckpoint .., args => InputOK P args.1
  | .mkNumName .., args => InputOK P args
  | .level .., args => InputOK P args
  | .node .., args => InputOK P args
  | .declare .., args => InputOK P args
  | .flush .., args => InputOK P args
  | .checkpoint .., args => InputOK P args
  | .releaseCheckingMemory .., args => InputOK P args
  | .inspect .., args => InputOK P args
  | .viewOp .., args => InputOK P args
  | .takeRelease .., args => InputOK P args

theorem sessionArgsOK_mono {P Q : PagesPred} (h : PagesPred.Le P Q)
    {c : Call} {args : SessionArgs c} (ha : sessionArgsOK P c args) :
    sessionArgsOK Q c args := by
  cases c with
  | newInput _ => trivial
  | _ => exact InputOK.mono h ha

/-- Per-call return validity for `sessionABI`: every returned `parse.Input` carries `InputOK P`. -/
def sessionRetOK (P : PagesPred) :
    (c : Call) → (args : SessionArgs c) → (sessionEntryCode c args).Output → Prop
  | .newInput _, _, inp => InputOK P inp
  | .inspect _ _, _, _ => True
  | .checkpoint _, _, p => InputOK P p.2
  | .mkStrName .., _, p => InputOK P p.2
  | .mkNumName .., _, p => InputOK P p.2
  | .level .., _, p => InputOK P p.2
  | .node .., _, p => InputOK P p.2
  | .declare .., _, p => InputOK P p.2
  | .flush .., _, p => InputOK P p.2
  | .commitCheckpoint .., _, p => InputOK P p.2
  | .rollbackCheckpoint .., _, p => InputOK P p.2
  | .whnfUnder .., _, p => InputOK P p.2
  | .inferUnder .., _, p => InputOK P p.2
  | .defEqUnder .., _, p => InputOK P p.2
  | .releaseCheckingMemory .., _, p => InputOK P p.2
  | .viewOp _ (.declarationName _), _, p => InputOK P p.2
  | .viewOp _ (.displayName _), _, p => InputOK P p.2
  | .takeRelease .., _, p => InputOK P p.2

private theorem takeLargeCheckingRelease_inputOK {P : PagesPred} {inp : parse.Input}
    (hi : InputOK P inp) {v : Bool × parse.Input}
    (hv : parse.Input.take_large_checking_release inp = ok v) :
    InputOK P v.2 := by
  unfold parse.Input.take_large_checking_release core.mem.take at hv
  simp only [bind_ok, core.default.DefaultBool.default] at hv
  cases Result.ok_injective hv
  exact hi

/-- Every session call's coarse body satisfies `Body.RelOK (A_coarse P) (R_coarse P) (sessionRetOK P c args)`. -/
theorem sessionEntry_relOK (P : PagesPred) (c : Call) (args : SessionArgs c)
    (ha : sessionArgsOK P c args) :
    Body.RelOK (A_coarse P) (R_coarse P) (sessionRetOK P c args) (coarseEntry c args).body := by
  cases c with
  | newInput threads =>
    exact Leap.Host.PagesRel.Body.Kernel.parse.Input.new P threads
  | mkStrName _ pfx s =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.str_name P args.val ha pfx (stringToStr s args.property))
  | mkNumName _ pfx k =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.num_name P args ha pfx k)
  | level _ u =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.level P args ha u)
  | node _ e =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.node P args ha e)
  | declare _ d =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.declaration.Input.declare P args ha d)
  | flush _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.flush P args ha)
  | checkpoint _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.transaction.Input.checkpoint P args ha)
  | commitCheckpoint _ _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.transaction.Input.commit_checkpoint P args.1 ha args.2)
  | rollbackCheckpoint _ _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.transaction.Input.rollback P args.1 ha args.2)
  | whnfUnder _ params e n =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.query.Input.whnf_under P args.val ha
        (listToVec params args.property) e n)
  | inferUnder _ params e n =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.query.Input.infer_under P args.val ha
        (listToVec params args.property) e n)
  | defEqUnder _ params a b n =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.query.Input.is_def_eq_under P args.val ha
        (listToVec params args.property) a b n)
  | releaseCheckingMemory _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.release_checking_memory P args ha)
  | inspect _ op =>
    cases op with
    | getDecl n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.get_decl P args ha n)
    | nameKey n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.name_key P args ha n)
    | nameText n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.name_text P args ha n)
    | nameCount =>
      exact Body.RelOK.lift (fun _ _ => trivial)
    | getLevel l =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.get_level P args ha l)
    | getNode e =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.get_node P args ha e)
    | termCounts =>
      exact Body.RelOK.lift (fun _ _ => trivial)
    | visibleConstant n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.visible_constant P args ha n)
    | declared n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.declared P args ha n)
    | repeated n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.repeated P args ha n)
    | viewGeneration =>
      dsimp only [coarseEntry, sessionRetOK]
      exact Body.RelOK.lift (fun _ _ => trivial)
  | viewOp _ op =>
    cases op with
    | declarationName n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.declaration_name P args ha n)
    | displayName n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.display_name P args ha n)
  | takeRelease _ =>
    exact Body.RelOK.lift (fun _ hv => takeLargeCheckingRelease_inputOK ha hv)

end Leap.Host.SessionPagesABI
