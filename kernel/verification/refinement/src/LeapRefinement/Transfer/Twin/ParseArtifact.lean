module

public import LeapRefinement.Transfer.Twin.ArtifactEncode
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Transfer.Twin.ParseViewNames
public import LeapRefinement.Transfer.Twin.LevelStoreWF
public import LeapRefinement.Transfer.Twin.BootstrapLoad
public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.ReadOnlyLoopReplay
public import LeapRefinement.Transfer.Twin.NestedKeyReplay
public import LeapRefinement.Host.Twin.Bodies.L000_0
public import LeapRefinement.Host.Twin.Bodies.L000_6
public import LeapRefinement.Host.Twin.Bodies.L007_4
public import LeapRefinement.Host.Twin.Bodies.L008_1
public import LeapRefinement.Host.Twin.Bodies.L008_2
public import LeapRefinement.Host.Twin.Bodies.L009_1
public import LeapRefinement.Host.Twin.Bodies.L010_0
public import LeapRefinement.Host.Twin.Bodies.L011_0
meta import LeapRefinement.Transfer.Derive

/-! Legal-reply source transfer for `parse.artifact` import resolution, manifest references,
inductive-link validation, universe checks, declaration block decoding, and arena table reading. -/

@[expose] public section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

/-! ### Family 1: `parse.artifact.ResolvedImports` -/

/-- A returning legal-reply Twin run of `parse.artifact.installed_import` agrees with
the extracted source equation. -/
theorem parse.artifact.installed_import_src {own : Option InputId}
    {s : parse.Input} {entry : parse.artifact.manifest.Import} {tc : Array U8 32#usize}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (alloc.sync.Arc parse.artifact.Installed) (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.artifact.installed_import s entry tc).eval
      (Twin.Body.Kernel.parse.artifact.installed_import s entry tc).entry q = .ok (r, rest)) :
    parse.artifact.installed_import s entry tc = .ok r := by
  rw [Twin.Body.Kernel.parse.artifact.installed_import.eq_body] at h
  unfold parse.artifact.installed_import
  obtain ⟨a, _, hg, h⟩ := body_bind_ok h
  rw [mapGet_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled hq hg, bind_ok]
  exact (body_lift_ok h).1

/-- A returning legal-reply Twin run of `parse.artifact.ResolvedImports.new_loop` agrees with
the extracted source equation (all `Map.get` calls are on panic-decoded `PairU32ArcInstalled`). -/
theorem parse.artifact.ResolvedImports.new_loop_src
    {entries : Slice parse.artifact.manifest.Import} {input : parse.Input}
    {module : U32} {toolchain : Array U8 32#usize}
    {modules : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {direct : alloc.vec.Vec U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result parse.artifact.ResolvedImports (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.ResolvedImports.new_loop
        entries input module toolchain modules direct i).eval
      (Twin.Body.Kernel.parse.artifact.ResolvedImports.new_loop
        entries input module toolchain modules direct i).entry q = ok (r, rest)) :
    parse.artifact.ResolvedImports.new_loop entries input module toolchain modules direct i = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.ResolvedImports.new_loop.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _) q r rest =>
    (∃ used, q = used ++ rest) ∧
    (AllReplies (LegalReply pureClosures own) q →
      parse.artifact.ResolvedImports.new_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        a.2.2.2.2.2.1 a.2.2.2.2.2.2 = .ok r))
    _ ?_ () (entries, input, module, toolchain, modules, direct, i) q r rest hrun).2 hq
  intro _ a calls hcc q r rest run
  refine ⟨member_prefix (fun i x q w mid hs => (hcc i x q w mid hs).1) _ _ run, ?_⟩
  intro hq
  obtain ⟨entries, s, modIdx, tc, mods, dir, i⟩ := a
  rw [parse.artifact.ResolvedImports.new_loop.eq_1]
  dsimp only at run ⊢
  by_cases hlt : i < entries.len
  · replace run := (evalWith_dite_pos hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    obtain ⟨entry, hentry, run⟩ := bind_lift_ok run
    rw [hentry, bind_ok]
    by_cases hself : entry.module = modIdx
    · replace run := (evalWith_dite_pos hself).symm.trans run
      simp only [hself, ↓reduceIte]
      exact (MBody.evalWith_lift_ok run).1
    · replace run := (evalWith_dite_neg hself).symm.trans run
      simp only [hself, ↓reduceIte]
      obtain ⟨r1, mid, himp, run⟩ := bind_body_ok run
      rw [parse.artifact.installed_import_src hq himp, bind_ok]
      obtain ⟨_, hpre⟩ := body_prefix _ _ himp
      have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
      cases r1 with
      | Err e => dsimp only; exact (MBody.evalWith_lift_ok run).1
      | Ok art =>
        dsimp only
        obtain ⟨mods1, hmods1, run⟩ := bind_lift_ok run
        obtain ⟨dir1, hdir1, run⟩ := bind_lift_ok run
        obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
        rw [hmods1, bind_ok, hdir1, bind_ok, hi1, bind_ok]
        exact (hcc () _ _ _ _ (MBody.evalWith_call_ok run)).2 hq1
  · replace run := (evalWith_dite_neg hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.ResolvedImports.new` agrees with
the extracted source equation. -/
theorem parse.artifact.ResolvedImports.new_src
    {input : parse.Input} {module : U32} {toolchain : Array U8 32#usize}
    {entries : Slice parse.artifact.manifest.Import}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result parse.artifact.ResolvedImports (error_ast.Error error.Diagnostic)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.ResolvedImports.new input module toolchain entries).eval
      (Twin.Body.Kernel.parse.artifact.ResolvedImports.new input module toolchain entries).entry q =
      ok (r, rest)) :
    parse.artifact.ResolvedImports.new input module toolchain entries = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.ResolvedImports.new.eq_body] at hrun
  unfold parse.artifact.ResolvedImports.new
  exact parse.artifact.ResolvedImports.new_loop_src hq hrun

/-! ### Family 2: `parse.artifact.manifest.read_references` -/

/-- A returning legal-reply Twin run of `parse.artifact.manifest.read_references_loop` agrees with
the extracted source equation (`artifact_imports` and `PairU32ArcInstalled` lookups require no
flat-base premises; only `views.native_indices` can read a flat `PairArcStrU32` base). -/
theorem parse.artifact.manifest.read_references_loop_src
    {reader : parse.artifact.wire.Reader} {input : parse.Input}
    {i : U32} {a : Array U8 32#usize} {all : Bool} {count : Usize}
    {references : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {i1 : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
        (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader)
      ((alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)) × parse.artifact.wire.Reader)}
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.manifest.read_references_loop
        reader input i a all count references seen i1).eval
      (Twin.Body.Kernel.parse.artifact.manifest.read_references_loop
        reader input i a all count references seen i1).entry q = ok (r, rest)) :
    parse.artifact.manifest.read_references_loop reader input i a all count references seen i1 = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.manifest.read_references_loop.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (args.2.1 = input → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.manifest.read_references_loop args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2.1 args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (reader, input, i, a, all, count, references, seen, i1) q r rest hrun).2 rfl hq
  intro _ args calls ih start result stop run
  refine ⟨member_prefix (fun c x q value rest call => (ih c x q value rest call).1) _ _ run, ?_⟩
  intro inputEq legal
  obtain ⟨reader, s, modIdx, tc, expose, count, refs, seen, idx⟩ := args
  dsimp only at inputEq
  subst s
  rw [parse.artifact.manifest.read_references_loop.eq_1]
  dsimp only at run ⊢
  by_cases more : idx < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨decoded, afterText⟩, text, run⟩ := bind_lift_ok run
    rw [text, bind_ok]
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, cursorEq⟩ := member_prefix (fun c x q value rest call => (ih c x q value rest call).1) _ _ stepRun
    have legalTail := allReplies_suffix (cursorEq ▸ legal)
    refine (fun (h : _ = Result.ok step ∧ (fun found => ∀ next, found = .inr next → next.2.1 = input) step) (k : _ → _) => (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
    · cases decoded with
      | Err _ =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          cases Result.ok_injective (stepAt.trans (congrArg Result.ok hb))⟩
      | Ok spelling =>
        obtain ⟨⟨hashValue, afterHash⟩, hash, stepRun⟩ := bind_lift_ok stepRun
        obtain ⟨read, _, readRun, finish⟩ := MBody.evalWith_bind_ok stepRun
        have readEq : read = step := by
          cases read <;> exact Result.ok_injective (MBody.evalWith_lift_ok finish).1
        dsimp only
        rw [Accessors.bind_ok_of hash]
        refine (fun (h : _ = Result.ok read ∧ (fun found => ∀ next, found = .inr next → next.2.1 = input) read) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
        · cases hashValue with
          | Err _ =>
            have readAt := (MBody.evalWith_lift_ok readRun).1
            exact ⟨readAt, fun b hb => by
              cases Result.ok_injective (readAt.trans (congrArg Result.ok hb))⟩
          | Ok expected =>
            dsimp only
            obtain ⟨index, cursor, nativeRun, readRun⟩ := bind_body_ok readRun
            have nativeAt := parse.views.Input.native_module_index_encode_src hni legal nativeRun
            obtain ⟨registered, converted, readRun⟩ := bind_lift_ok readRun
            obtain ⟨_, cut⟩ := body_prefix _ _ nativeRun
            have legalVisible := allReplies_suffix (cut ▸ legal)
            rw [Accessors.bind_ok_of nativeAt]
            rw [Accessors.bind_ok_of converted]
            cases registered with
            | Err _ =>
              have readAt := (MBody.evalWith_lift_ok readRun).1
              refine ⟨readAt, fun b hb => ?_⟩
              obtain ⟨_, _, impossible⟩ := bind_eq_ok (readAt.trans (congrArg Result.ok hb))
              cases Result.ok_injective impossible
            | Ok key =>
              dsimp only
              obtain ⟨inClosure, cursor', importsRun, readRun⟩ := bind_body_ok readRun
              have visibleAt := parse.views.Input.artifact_imports_src legalVisible importsRun
              obtain ⟨_, cut'⟩ := body_prefix _ _ importsRun
              have legalMap := allReplies_suffix (cut' ▸ legalVisible)
              rw [Accessors.bind_ok_of visibleAt]
              by_cases included : inClosure = true
              · replace readRun := (evalWith_dite_pos included).symm.trans readRun
                simp only [included, ↓reduceIte]
                obtain ⟨⟨changed, seen'⟩, inserted, readRun⟩ := bind_lift_ok readRun
                rw [Accessors.bind_ok_of inserted]
                by_cases unique : changed = true
                · replace readRun := (evalWith_dite_pos unique).symm.trans readRun
                  simp only [unique]
                  obtain ⟨entry, _, mapRun, readRun⟩ := bind_body_ok readRun
                  have entryAt := mapGet_U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled legalMap mapRun
                  refine ⟨(Accessors.bind_ok_of entryAt).trans (MBody.evalWith_lift_ok readRun).1, ?_⟩
                  intro b hb
                  have last := (MBody.evalWith_lift_ok readRun).1
                  obtain ⟨returned, _, result⟩ := bind_eq_ok (last.trans (congrArg Result.ok hb))
                  cases returned with
                  | Err _ =>
                    obtain ⟨_, _, impossible⟩ := bind_eq_ok result
                    cases Result.ok_injective impossible
                  | Ok art =>
                    obtain ⟨_, _, result⟩ := bind_eq_ok result
                    obtain ⟨_, _, result⟩ := bind_eq_ok result
                    obtain ⟨pairing, checked, result⟩ := bind_eq_ok result
                    cases pairing with
                    | inl rd =>
                      obtain ⟨_, _, result⟩ := bind_eq_ok result
                      cases Result.ok_injective result
                    | inr paired =>
                      have same := Sum.inr.inj (Result.ok_injective result)
                      subst b
                      split at checked
                      · cases Result.ok_injective checked
                      · obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                        obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                        obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                        split at checked
                        · cases Result.ok_injective checked
                        · obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                          obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                          obtain ⟨_, _, checked⟩ := bind_eq_ok checked
                          cases Result.ok_injective checked
                          rfl
                · replace readRun := (evalWith_dite_neg unique).symm.trans readRun
                  simp only [unique]
                  have last := (MBody.evalWith_lift_ok readRun).1
                  refine ⟨last, fun b hb => ?_⟩
                  obtain ⟨_, _, impossible⟩ := bind_eq_ok (last.trans (congrArg Result.ok hb))
                  cases Result.ok_injective impossible
              · replace readRun := (evalWith_dite_neg included).symm.trans readRun
                simp only [included]
                have last := (MBody.evalWith_lift_ok readRun).1
                refine ⟨last, fun b hb => ?_⟩
                obtain ⟨_, _, impossible⟩ := bind_eq_ok (last.trans (congrArg Result.ok hb))
                cases Result.ok_injective impossible
        · intro preserved
          exact ⟨(MBody.evalWith_lift_ok finish).1, fun b hb => preserved b (readEq.trans hb)⟩
    · intro kept
      cases hs : step with
      | inl _ => exact (MBody.evalWith_lift_ok (hs ▸ tailRun)).1
      | inr b => exact (ih () _ _ _ _ (MBody.evalWith_call_ok (hs ▸ tailRun))).2 (kept b hs) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.manifest.read_references` agrees with
the extracted source equation. -/
theorem parse.artifact.manifest.read_references_src
    {reader : parse.artifact.wire.Reader} {input : parse.Input}
    {module : parse.artifact.Module}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (core.result.Result (alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
      (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader}
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.manifest.read_references reader input module).eval
      (Twin.Body.Kernel.parse.artifact.manifest.read_references reader input module).entry q =
      ok (r, rest)) :
    parse.artifact.manifest.read_references reader input module = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.manifest.read_references.eq_body] at hrun
  unfold parse.artifact.manifest.read_references
  obtain ⟨⟨countRes, reader1⟩, hcount, hrun⟩ := body_bind_lift_ok hrun
  refine (Accessors.bind_ok_of hcount).trans ?_
  cases countRes with
  | Err _ => exact (body_lift_ok hrun).1
  | Ok count =>
    obtain ⟨seen, hseen, hrun⟩ := body_bind_lift_ok hrun
    refine (Accessors.bind_ok_of hseen).trans ?_
    obtain ⟨step, _, loopRun, hrun⟩ := body_bind_ok hrun
    exact (Accessors.bind_ok_of (parse.artifact.manifest.read_references_loop_src hni hq loopRun)).trans
      (body_lift_ok hrun).1

/-! ### Family 3: `parse.artifact.decls` inductive-link validation -/

/-- A returning legal-reply Twin run of `parse.artifact.decls.resolve_member` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.resolve_member_src
    {input : parse.Input}
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {nm : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : parse.artifact.decls.InductiveMember}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.resolve_member input loc nm).eval
      (Twin.Body.Kernel.parse.artifact.decls.resolve_member input loc nm).entry q = ok (r, rest)) :
    parse.artifact.decls.resolve_member input loc nm = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.resolve_member.eq_body] at hrun
  unfold parse.artifact.decls.resolve_member
  obtain ⟨o, ho, hrun⟩ := body_bind_lift_ok hrun
  rw [ho, bind_ok]
  obtain ⟨o1, ho1, hrun⟩ := body_bind_lift_ok hrun
  rw [ho1, bind_ok]
  cases o1 with
  | some _ => exact (body_lift_ok hrun).1
  | none =>
    obtain ⟨dep, _, depRun, hrun⟩ := body_bind_ok hrun
    rw [parse.views.Input.get_dependency_src hdecls hclosures hnames hq depRun, bind_ok]
    exact (body_lift_ok hrun).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_rules_loop` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.validate_rules_loop_src
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {rules : Slice env.Rule} {input : parse.Input} {induct : U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (error_ast.Error error.Diagnostic) Unit}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_rules_loop loc rules input induct i).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_rules_loop loc rules input induct i).entry q =
      ok (r, rest)) :
    parse.artifact.decls.validate_rules_loop loc rules input induct i = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_rules_loop.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (args.2.2.1 = input → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.decls.validate_rules_loop args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 =
        .ok result)) _
    ?_ () (loc, rules, input, induct, i) q r rest hrun).2 rfl hq
  intro _ args calls ih start result stop run
  refine ⟨member_prefix (fun c x q value rest call => (ih c x q value rest call).1) _ _ run, ?_⟩
  intro inputEq legal
  obtain ⟨loc, rules, s, induct, idx⟩ := args
  dsimp only at inputEq
  subst s
  rw [parse.artifact.decls.validate_rules_loop.eq_1]
  dsimp only at run ⊢
  by_cases hlt : idx < rules.len
  · replace run := (evalWith_dite_pos hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    obtain ⟨rule, hrule, run⟩ := bind_lift_ok run
    rw [hrule, bind_ok]
    obtain ⟨im, mid, imRun, run⟩ := bind_body_ok run
    rw [parse.artifact.decls.resolve_member_src hdecls hclosures hnames legal imRun, bind_ok]
    obtain ⟨_, hpre⟩ := body_prefix _ _ imRun
    have legalMid := allReplies_suffix (hpre ▸ legal)
    obtain ⟨b, hb, run⟩ := bind_lift_ok run
    rw [hb, bind_ok]
    by_cases hok : b = true
    · replace run := (evalWith_dite_pos hok).symm.trans run
      simp only [hok, ↓reduceIte]
      obtain ⟨idx1, hidx1, run⟩ := bind_lift_ok run
      rw [hidx1, bind_ok]
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 rfl legalMid
    · replace run := (evalWith_dite_neg hok).symm.trans run
      simp only [hok]
      exact (MBody.evalWith_lift_ok run).1
  · replace run := (evalWith_dite_neg hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_rules` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.validate_rules_src
    {input : parse.Input}
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {induct : U32} {rules : Slice env.Rule}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_rules input loc induct rules).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_rules input loc induct rules).entry q =
      ok (r, rest)) :
    parse.artifact.decls.validate_rules input loc induct rules = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_rules.eq_body] at hrun
  unfold parse.artifact.decls.validate_rules
  obtain ⟨im, mid, imRun, hrun⟩ := body_bind_ok hrun
  rw [parse.artifact.decls.resolve_member_src hdecls hclosures hnames hq imRun, bind_ok]
  obtain ⟨_, hpre⟩ := body_prefix _ _ imRun
  have hqMid := allReplies_suffix (hpre ▸ hq)
  obtain ⟨b, hb, hrun⟩ := body_bind_lift_ok hrun
  rw [hb, bind_ok]
  by_cases hok : b = true
  · replace hrun := (body_dite_pos hok).symm.trans hrun
    simp only [hok, ↓reduceIte]
    obtain ⟨s, _, loopRun, hrun⟩ := body_bind_ok hrun
    rw [parse.artifact.decls.validate_rules_loop_src hdecls hclosures hnames hqMid loopRun, bind_ok]
    exact (body_lift_ok hrun).1
  · replace hrun := (body_dite_neg hok).symm.trans hrun
    simp only [hok]
    exact (body_lift_ok hrun).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_inductive_links_loop1`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.validate_inductive_links_loop1_src
    {declarations : Slice env.Decl} {input : parse.Input}
    {loc : std.collections.hash.map.HashMap U32 parse.artifact.decls.InductiveMember
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {listed_constructors : std.collections.hash.set.HashSet U32
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {former_count i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links_loop1
        declarations input loc listed_constructors former_count i).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links_loop1
        declarations input loc listed_constructors former_count i).entry q = ok (r, rest)) :
    parse.artifact.decls.validate_inductive_links_loop1
      declarations input loc listed_constructors former_count i = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links_loop1.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (args.2.1 = input → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.decls.validate_inductive_links_loop1 args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2 = .ok result)) _
    ?_ () (declarations, input, loc, listed_constructors, former_count, i) q r rest hrun).2 rfl hq
  intro _ args calls ih start result stop run
  have prefixOf := fun c x q value rest call => (ih c x q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro inputEq legal
  obtain ⟨decls, s, loc, listed, fcount, idx⟩ := args
  dsimp only at inputEq
  subst s
  rw [parse.artifact.decls.validate_inductive_links_loop1.eq_1]
  dsimp only at run ⊢
  by_cases hlt : idx < decls.len
  · replace run := (evalWith_dite_pos hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    obtain ⟨decl, hdecl, run⟩ := bind_lift_ok run
    rw [hdecl, bind_ok]
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, hpre⟩ := member_prefix prefixOf _ _ stepRun
    have legalMid := allReplies_suffix (hpre ▸ legal)
    refine (Accessors.bind_ok_of (a := step) ?_).trans ?_
    · cases hk : decl.kind with
      | Recursor _ _ _ _ rules _ induct =>
        rw [hk] at stepRun
        obtain ⟨res, _, valRun, stepRun⟩ := bind_body_ok stepRun
        exact (Accessors.bind_ok_of
          (parse.artifact.decls.validate_rules_src hdecls hclosures hnames legal valRun)).trans
          (MBody.evalWith_lift_ok stepRun).1
      | _ =>
        rw [hk] at stepRun
        exact (MBody.evalWith_lift_ok stepRun).1
    · cases step with
      | inr res => exact (MBody.evalWith_lift_ok tailRun).1
      | inl _ =>
        obtain ⟨idx1, hidx1, tailRun⟩ := bind_lift_ok tailRun
        rw [hidx1, bind_ok]
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok tailRun)).2 rfl legalMid
  · replace run := (evalWith_dite_neg hlt).symm.trans run
    simp only [hlt, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.validate_inductive_links` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.validate_inductive_links_src
    {input : parse.Input} {declarations : Slice env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links input declarations).eval
      (Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links input declarations).entry q =
      ok (r, rest)) :
    parse.artifact.decls.validate_inductive_links input declarations = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.decls.validate_inductive_links.eq_body] at hrun
  unfold parse.artifact.decls.validate_inductive_links
  obtain ⟨loc, hloc, hrun⟩ := body_bind_lift_ok hrun
  rw [hloc, bind_ok]
  obtain ⟨listed, hlisted, hrun⟩ := body_bind_lift_ok hrun
  rw [hlisted, bind_ok]
  obtain ⟨⟨loc1, listed1, fcount⟩, hloop0, hrun⟩ := body_bind_lift_ok hrun
  rw [hloop0, bind_ok]
  exact parse.artifact.decls.validate_inductive_links_loop1_src hdecls hclosures hnames hq hrun

/-! ### Family 4: `parse.artifact.decls.BlockReader` term and declaration decoding -/

private theorem visible_constant_agree {own : Option InputId} {self : parse.Input} {n : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.visible_constant self n).eval
        (Twin.Body.Kernel.parse.views.Input.visible_constant self n).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.visible_constant.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
  exact PrefixAgreement.bind mapGet_PairU32U32_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem moduleViews_visible_agree {own : Option InputId}
    {v : parse.views.ModuleViews} {n : U32}
    (hclosures : FlatBaseOK GetKind.VecU64.kind.record v.closures) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.ModuleViews.visible v n).eval
        (Twin.Body.Kernel.parse.views.ModuleViews.visible v n).entry) := by
  transfer_agreement

private theorem unknown_constant_agree {own : Option InputId}
    {e : env.Environment} {n : U32}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.env.Environment.unknown_constant e n).eval
        (Twin.Body.Kernel.env.Environment.unknown_constant e n).entry) := by
  transfer_agreement

private theorem env_get_agree {own : Option InputId}
    {e : env.Environment} {n : U32}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref e.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.env.Environment.get e n).eval
        (Twin.Body.Kernel.env.Environment.get e n).entry) := by
  transfer_agreement

private theorem meta_at_agree {own : Option InputId}
    {s : scope_backend.Storage} {e : U32}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord s.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord s.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord s.wide_masks.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.scope_backend.Storage.meta_at s e).eval
        (Twin.Body.Kernel.scope_backend.Storage.meta_at s e).entry) := by
  transfer_agreement

-- Legal-reply Twin source equations for `parse.artifact.decls.valid_universes` and its loops.
derive_transfer_source Leap.Host.Transfer.parse.artifact.decls.valid_universes_loop1_src
  from Leap.Host.Twin.Body.Kernel.parse.artifact.decls.valid_universes_loop1
  with "1.0.0.0.0" "1.0.0.1.0" "1.0.0.2.0"

derive_transfer_source Leap.Host.Transfer.parse.artifact.decls.valid_universes_loop3_src
  from Leap.Host.Twin.Body.Kernel.parse.artifact.decls.valid_universes_loop3
  with "1.0.1.0.0"

derive_transfer_source Leap.Host.Transfer.parse.artifact.decls.valid_universes_src
  from Leap.Host.Twin.Body.Kernel.parse.artifact.decls.valid_universes
  with "0.0.0.0.0" "0.0.0.1.0" "0.0.0.2.0" "0.0.1.0.0"

private theorem moduleViews_visible_guarded_agree {own : Option InputId}
    {v : parse.views.ModuleViews} {n : U32}
    (hclosures : ∀ current, v.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record v.closures) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.ModuleViews.visible v n).eval
        (Twin.Body.Kernel.parse.views.ModuleViews.visible v n).entry) := by
  cases hcur : v.current with
  | none =>
    rw [Twin.Body.Kernel.parse.views.ModuleViews.visible.eq_body, hcur]
    exact PrefixAgreement.lift
  | some c => exact moduleViews_visible_agree (hclosures c hcur)

private theorem spelling_agree {own : Option InputId} {self : parse.Input} {text : Str}
    (hnameMap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.spelling self text).eval
        (Twin.Body.Kernel.parse.views.Input.spelling self text).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.spelling.eq_body]
  refine (AgreePost.bind (P := fun m => m = alloc.sync.Arc.deref self.env.name_map) (Q := fun _ => True)
    (AgreePost.lift fun m hm => by
      unfold env.Environment.impl.name_map at hm; exact (Result.ok_injective hm).symm) fun m hm => ?_).agree
  subst hm
  refine AgreePost.bind (AgreePost.of_agree (storage.Map.get.i1040473751_L000_11_src.agreement hnameMap))
    fun o _ => ?_
  cases o with
  | none => exact AgreePost.lift fun _ _ => trivial
  | some val =>
    refine AgreePost.bind (AgreePost.of_agree visible_constant_agree) fun _ _ => ?_
    refine AgreePost.dite (fun _ => ?_) (fun _ => AgreePost.lift fun _ _ => trivial)
    refine AgreePost.bind (P := fun d => d = alloc.sync.Arc.deref self.env.decls)
      (AgreePost.lift fun d hd => by
        unfold env.Environment.impl.decls at hd; exact (Result.ok_injective hd).symm) fun d hd => ?_
    subst hd
    refine AgreePost.bind (AgreePost.of_agree (storage.Map.contains_key.i2632023131_L000_1_src.agreement hdecls))
      fun _ _ => ?_
    refine AgreePost.dite (fun _ => ?_) (fun _ => AgreePost.lift fun _ _ => trivial)
    exact AgreePost.bind (AgreePost.of_agree (moduleViews_visible_guarded_agree hclosures))
      fun _ _ => AgreePost.lift fun _ _ => trivial

private theorem get_dependency_agree {own : Option InputId} {s : parse.Input} {n : U32}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.get_dependency s n).eval
        (Twin.Body.Kernel.parse.views.Input.get_dependency s n).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.get_dependency.eq_body]
  refine PrefixAgreement.bind ?_ fun r _ _ _ => ?_
  · rw [Twin.Body.Kernel.parse.views.Input.check_dependency_visibility.eq_body]
    refine PrefixAgreement.bind (moduleViews_visible_guarded_agree hclosures) fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    exact PrefixAgreement.bind (unknown_constant_agree hnames) fun _ _ _ _ => PrefixAgreement.lift
  · cases r with
    | Ok _ => exact env_get_agree hdecls hnames
    | Err _ => exact PrefixAgreement.lift

private theorem literal_dependencies_agree {own : Option InputId}
    {s : parse.Input} {spellings : Slice Str}
    (hnameMap : ∀ fm, s.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.Input.literal_dependencies s spellings).eval
        (Twin.Body.Kernel.parse.Input.literal_dependencies s spellings).entry) := by
  rw [Twin.Body.Kernel.parse.Input.literal_dependencies.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun iter _ _ _ => ?_
  rw [Twin.Body.Kernel.parse.Input.literal_dependencies_loop.eq_body]
  refine PrefixAgreement.mutual (fun _ p => p.2 = s) (fun _ st calls oracle =>
    MemberAgreement.introCore fun hst => ?_) rfl
  rcases st with ⟨it, inp⟩
  dsimp only at hst
  subst inp
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun p _ _ _ _ => ?_
  cases p.1 with
  | none => exact PrefixAgreement.mlift
  | some text =>
    refine PrefixAgreement.mbind (PrefixAgreement.membed (spelling_agree hnameMap hdecls hclosures))
      fun nm _ _ _ _ => ?_
    refine PrefixAgreement.mdite (fun _ => ?_) (fun _ => PrefixAgreement.mcall (oracle () _) rfl)
    refine (AgreePost.mbind (P := fun m => m = alloc.sync.Arc.deref s.env.name_map) (Q := fun _ => True)
      (AgreePost.mlift fun m hm => by
        unfold env.Environment.impl.name_map at hm; exact (Result.ok_injective hm).symm) fun m hm => ?_).agree
    subst hm
    refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree
      (storage.Map.get.i1040473751_L000_11_src.agreement hnameMap))) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun res _ => ?_
    cases res with
    | Err _ => exact AgreePost.mlift fun _ _ => trivial
    | Ok _ =>
      refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree
        (get_dependency_agree hdecls hclosures hnames))) fun dep _ => ?_
      cases dep with
      | Err _ => exact AgreePost.mlift fun _ _ => trivial
      | Ok _ =>
        refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree
          (unknown_constant_agree hnames))) fun _ _ => ?_
        exact AgreePost.mlift fun _ _ => trivial

private theorem BlockReader.term_agree {own : Option InputId}
    {self : parse.artifact.decls.BlockReader} {input : parse.Input}
    {row : parse.artifact.wire.Row} {local_block : Bool}
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord input.t.scope.wide_masks.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.decls.BlockReader.term self input row local_block).eval
        (Twin.Body.Kernel.parse.artifact.decls.BlockReader.term self input row local_block).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.term.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun res _ _ _ => ?_
  cases res with
  | Err _ => exact PrefixAgreement.lift
  | Ok _ =>
    refine PrefixAgreement.bind ?_ fun s _ _ _ => ?_
    · refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      refine PrefixAgreement.bind ?_ fun s1 _ _ _ => ?_
      · refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        exact PrefixAgreement.bind (literal_dependencies_agree hnameMap hdecls hclosures hnames)
          fun _ _ _ _ => PrefixAgreement.lift
      · cases s1 with
        | inr _ => exact PrefixAgreement.lift
        | inl _ =>
          refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          exact PrefixAgreement.bind (literal_dependencies_agree hnameMap hdecls hclosures hnames)
            fun _ _ _ _ => PrefixAgreement.lift
    · cases s with
      | inr _ => exact PrefixAgreement.lift
      | inl _ =>
        refine (AgreePost.bind (P := fun st => st = input.t.scope) (Q := fun _ => True)
          (AgreePost.lift fun st hst => by
            unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hst
            exact (Result.ok_injective hst).symm) fun st hst => ?_).agree
        subst hst
        refine AgreePost.bind (AgreePost.of_agree (meta_at_agree hpacked hfb hwm))
          fun _ _ => AgreePost.lift fun _ _ => trivial

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.term` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.term_src
    {self : parse.artifact.decls.BlockReader} {input : parse.Input}
    {row : parse.artifact.wire.Row} {local_block : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord input.t.scope.wide_masks.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.term
        self input row local_block).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.term
        self input row local_block).entry q = ok (r, rest)) :
    parse.artifact.decls.BlockReader.term self input row local_block = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.BlockReader.term.recovers self input row local_block)
    (BlockReader.term_agree hnameMap hdecls hclosures hnames hpacked hfb hwm)
    hrun hq

private theorem BlockReader.declaration_loop_agree {own : Option InputId}
    {self : parse.artifact.decls.BlockReader} {i : U32} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {index : Usize} {unsafe_ part : Bool}
    {params : alloc.vec.Vec U32} {ty_ref : parse.artifact.wire.Row}
    {tag : U8} {ty : U32} {params1 indices motives minors : Usize}
    {k : Bool} {induct : U32} {count : Usize} {rules : alloc.vec.Vec env.Rule} {i1 : Usize}
    {s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Slice U8}
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord input.t.scope.wide_masks.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration_loop
          self i input reader group index unsafe_ part params ty_ref tag ty params1 indices motives
          minors k induct count rules i1 s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10).eval
        (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration_loop
          self i input reader group index unsafe_ part params ty_ref tag ty params1 indices motives
          minors k induct count rules i1 s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration_loop.eq_body]
  refine (AgreePost.mutualUnit (fun a => a.2.2.1 = input) (Q := fun _ => True) ?_ rfl).agree
  intro st calls oracle hst
  rcases st with ⟨self, i, inp, reader, group, index, unsafe_, part, params, ty_ref, tag, ty,
    params1, indices, motives, minors, k, induct, count, rules, i1,
    s, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  dsimp only at hst
  subst inp
  refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun _ _ => trivial)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun p0 _ => ?_
  refine AgreePost.mbind (P := fun v => ∀ t, v = .inr (.inl t) → t.2.1 = input) ?_ fun s11 hs11 => ?_
  · cases p0.1 with
    | Err _ => exact AgreePost.mlift fun v hv => fun _ h => by cases Result.ok_injective (hv.trans (congrArg Result.ok h))
    | Ok _ =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r1 _ => ?_
      cases r1 with
      | Err _ => exact AgreePost.mlift fun v hv => fun _ h => by cases Result.ok_injective (hv.trans (congrArg Result.ok h))
      | Ok _ =>
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun p2 _ => ?_
        refine AgreePost.mbind (P := fun v => ∀ t, v = .inr t → t.2.1 = input) ?_ fun inner hinner => ?_
        · cases p2.1 with
          | Err _ => exact AgreePost.mlift fun v hv => fun _ h => by cases Result.ok_injective (hv.trans (congrArg Result.ok h))
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun p3 _ => ?_
            refine AgreePost.mbind (P := fun v => ∀ t, v = .inr t → t.2.1 = input) ?_ fun s13 hs13 => ?_
            · cases p3.1 with
              | Err _ => exact AgreePost.mlift fun v hv => fun _ h => by cases Result.ok_injective (hv.trans (congrArg Result.ok h))
              | Ok _ =>
                refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree
                  (BlockReader.term_agree hnameMap hdecls hclosures hnames hpacked hfb hwm))) fun r4 _ => ?_
                refine AgreePost.mlift fun v hv => fun t ht => ?_
                cases r4 with
                | Err _ => cases Result.ok_injective (hv.trans (congrArg Result.ok ht))
                | Ok _ =>
                  obtain ⟨_, _, hv⟩ := bind_eq_ok (hv.trans (congrArg Result.ok ht))
                  obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                  cases Sum.inr.inj (Result.ok_injective hv)
                  rfl
            · cases s13 with
              | inl _ => exact AgreePost.mlift fun v hv => fun _ h => by cases Result.ok_injective (hv.trans (congrArg Result.ok h))
              | inr t =>
                exact AgreePost.mlift fun v hv => fun t' ht => by
                  cases Sum.inr.inj (Result.ok_injective (hv.trans (congrArg Result.ok ht)))
                  exact hs13 t rfl
        · cases inner with
          | inl _ => exact AgreePost.mlift fun v hv => fun _ h => by cases Result.ok_injective (hv.trans (congrArg Result.ok h))
          | inr t =>
            exact AgreePost.mlift fun v hv => fun t' ht => by
              cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective (hv.trans (congrArg Result.ok ht))))
              exact hinner t rfl
  · refine AgreePost.mbind (P := fun v => ∀ t, v = .inr t → t.2.1 = input) (AgreePost.mlift fun v hv => fun t ht => ?_) fun s12 hs12 => ?_
    · have eq := hv.trans (congrArg Result.ok ht)
      cases s11 with
      | inl _ => cases Result.ok_injective eq
      | inr mid =>
        cases mid with
        | inr _ => cases Result.ok_injective eq
        | inl t' =>
          cases Sum.inr.inj (Result.ok_injective eq)
          exact hs11 t rfl
    · cases s12 with
      | inl _ => exact AgreePost.mlift fun _ _ => trivial
      | inr t => exact AgreePost.mcall (oracle _) (hs12 t rfl)

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.declaration_loop`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.declaration_loop_src
    {self : parse.artifact.decls.BlockReader} {i : U32} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {index : Usize} {unsafe_ part : Bool}
    {params : alloc.vec.Vec U32} {ty_ref : parse.artifact.wire.Row}
    {tag : U8} {ty : U32} {params1 indices motives minors : Usize}
    {k : Bool} {induct : U32} {count : Usize} {rules : alloc.vec.Vec env.Rule} {i1 : Usize}
    {s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Slice U8}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result env.Decl (error_ast.Error error.Diagnostic)) ×
        parse.artifact.wire.Reader)
      (parse.artifact.wire.Reader × Usize × Usize × Usize × Usize ×
        (alloc.vec.Vec env.Rule) × Bool × U32)}
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord input.t.scope.wide_masks.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration_loop
        self i input reader group index unsafe_ part params ty_ref tag ty params1 indices motives
        minors k induct count rules i1 s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration_loop
        self i input reader group index unsafe_ part params ty_ref tag ty params1 indices motives
        minors k induct count rules i1 s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10).entry q = ok (r, rest)) :
    parse.artifact.decls.BlockReader.declaration_loop
      self i input reader group index unsafe_ part params ty_ref tag ty params1 indices motives
      minors k induct count rules i1 s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration_loop.recovers
      self i input reader group index unsafe_ part params ty_ref tag ty params1 indices motives
      minors k induct count rules i1 s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)
    (BlockReader.declaration_loop_agree hnameMap hdecls hclosures hnames hpacked hfb hwm)
    hrun hq

private theorem BlockReader.declaration_agree {own : Option InputId}
    {self : parse.artifact.decls.BlockReader} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {index : Usize}
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord input.t.scope.wide_masks.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord input.t.scope.level_args.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord input.t.u.levels.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration self input reader group index).eval
        (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration self input reader group index).entry) := by
  have hterm : ∀ s0 r0 lb, PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.decls.BlockReader.term s0 input r0 lb).eval
        (Twin.Body.Kernel.parse.artifact.decls.BlockReader.term s0 input r0 lb).entry) :=
    fun _ _ _ => BlockReader.term_agree hnameMap hdecls hclosures hnames hpacked hfb hwm
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun p0 _ _ _ => ?_
  cases p0.1 with
  | Err _ => exact PrefixAgreement.lift
  | Ok _ =>
    refine PrefixAgreement.bind PrefixAgreement.lift fun p1 _ _ _ => ?_
    cases p1.1 with
    | Err _ => exact PrefixAgreement.lift
    | Ok _ =>
      refine PrefixAgreement.bind PrefixAgreement.lift fun s _ _ _ => ?_
      cases s with
      | inr _ => exact PrefixAgreement.lift
      | inl _ =>
        refine PrefixAgreement.bind PrefixAgreement.lift fun p2 _ _ _ => ?_
        cases p2.1 with
        | Err _ => exact PrefixAgreement.lift
        | Ok _ =>
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun p3 _ _ _ => ?_
          cases p3.1 with
          | Err _ => exact PrefixAgreement.lift
          | Ok _ =>
            refine PrefixAgreement.bind PrefixAgreement.lift fun p4 _ _ _ => ?_
            cases p4.1 with
            | Err _ => exact PrefixAgreement.lift
            | Ok _ =>
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.bind (hterm _ _ _) fun r5 _ _ _ => ?_
              cases r5 with
              | Err _ => exact PrefixAgreement.lift
              | Ok _ =>
                refine PrefixAgreement.bind ?_ fun s3 _ _ _ => ?_
                · refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                  refine PrefixAgreement.dite (fun _ => ?_) fun _ => ?_
                  · refine PrefixAgreement.bind PrefixAgreement.lift fun p6 _ _ _ => ?_
                    cases p6.1 with
                    | Err _ => exact PrefixAgreement.lift
                    | Ok _ =>
                      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                      exact PrefixAgreement.bind (hterm _ _ _) fun _ _ _ _ => PrefixAgreement.lift
                  · refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                    refine PrefixAgreement.dite (fun _ => ?_) fun _ => ?_
                    · refine PrefixAgreement.bind PrefixAgreement.lift fun p6 _ _ _ => ?_
                      cases p6.1 with
                      | Err _ => exact PrefixAgreement.lift
                      | Ok _ =>
                        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                        refine PrefixAgreement.bind PrefixAgreement.lift fun p7 _ _ _ => ?_
                        cases p7.1 with
                        | Err _ => exact PrefixAgreement.lift
                        | Ok _ =>
                          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                          refine PrefixAgreement.bind PrefixAgreement.lift fun p8 _ _ _ => ?_
                          cases p8.1 with
                          | Err _ => exact PrefixAgreement.lift
                          | Ok _ =>
                            refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                            refine PrefixAgreement.bind PrefixAgreement.lift fun p9 _ _ _ => ?_
                            cases p9.1 with
                            | Err _ => exact PrefixAgreement.lift
                            | Ok _ =>
                              refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                              refine PrefixAgreement.bind PrefixAgreement.lift fun p10 _ _ _ => ?_
                              cases p10.1 with
                              | Err _ => exact PrefixAgreement.lift
                              | Ok _ =>
                                refine PrefixAgreement.bind PrefixAgreement.lift fun p11 _ _ _ => ?_
                                cases p11.1 with
                                | Err _ => exact PrefixAgreement.lift
                                | Ok _ =>
                                  refine PrefixAgreement.bind PrefixAgreement.lift fun r12 _ _ _ => ?_
                                  cases r12 with
                                  | Err _ => exact PrefixAgreement.lift
                                  | Ok _ =>
                                    refine PrefixAgreement.bind PrefixAgreement.lift fun p13 _ _ _ => ?_
                                    cases p13.1 with
                                    | Err _ => exact PrefixAgreement.lift
                                    | Ok _ =>
                                      exact PrefixAgreement.bind
                                        (BlockReader.declaration_loop_agree hnameMap hdecls hclosures hnames hpacked hfb hwm)
                                        fun _ _ _ _ => PrefixAgreement.lift
                    · exact PrefixAgreement.lift
                · cases s3 with
                  | inr _ => exact PrefixAgreement.lift
                  | inl _ =>
                    refine PrefixAgreement.bind PrefixAgreement.lift fun p6 _ _ _ => ?_
                    cases p6.1 with
                    | Err _ => exact PrefixAgreement.lift
                    | Ok _ =>
                      refine PrefixAgreement.bind ?_ fun s4 _ _ _ => ?_
                      · refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                        refine PrefixAgreement.dite (fun _ => ?_) fun _ => ?_
                        · refine PrefixAgreement.bind PrefixAgreement.lift fun p7 _ _ _ => ?_
                          cases p7.1 with
                          | Err _ => exact PrefixAgreement.lift
                          | Ok _ => exact PrefixAgreement.bind (hterm _ _ _) fun _ _ _ _ => PrefixAgreement.lift
                        · exact PrefixAgreement.lift
                      · cases s4 with
                        | inr _ => exact PrefixAgreement.lift
                        | inl _ =>
                          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                          refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
                          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                          exact PrefixAgreement.bind
                            (parse.artifact.decls.valid_universes_src.agreement hpacked hextra hlevelArgs hlevels)
                            fun _ _ _ _ => PrefixAgreement.lift

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.declaration` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.declaration_src
    {self : parse.artifact.decls.BlockReader} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {index : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (core.result.Result env.Decl (error_ast.Error error.Diagnostic)) ×
      parse.artifact.wire.Reader}
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord input.t.scope.packed.base)
    (hfb : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.free_bounds.base)
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord input.t.scope.wide_masks.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord input.t.scope.level_args.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord input.t.u.levels.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration
        self input reader group index).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration
        self input reader group index).entry q = ok (r, rest)) :
    parse.artifact.decls.BlockReader.declaration self input reader group index = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.BlockReader.declaration.recovers self input reader group index)
    (BlockReader.declaration_agree hnameMap hdecls hclosures hnames hpacked hfb hwm
      hextra hlevelArgs hlevels)
    hrun hq

/-! ### Family 6: `parse.artifact.arena.read_tables` -/

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_tables_loop0_loop0` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_tables_loop0_loop0_src
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {count i count1 : Usize} {s : Slice U8}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)
      (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)}
    (hlevels : ArenaWF input.t.u.levels)
    (hlevelIntern : ∀ fm, (alloc.sync.Arc.deref input.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0
        imported input reader rows count i count1 s).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0
        imported input reader rows count i count1 s).entry q = ok (r, rest)) :
    parse.artifact.arena.read_tables_loop0_loop0 imported input reader rows count i count1 s = ok r := by
  let Inv := fun (u : term.Universes) =>
    ArenaWF u.levels ∧ ∀ fm, (alloc.sync.Arc.deref u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  rw [Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0_loop0.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (Inv args.2.1.t.u → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.arena.read_tables_loop0_loop0 args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2.1 args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (imported, input, reader, rows, count, i, count1, s) q r rest hrun).2
    ⟨hlevels, hlevelIntern⟩ hq
  intro _ args calls ih start result stop run
  have prefixOf := fun c x q value rest call => (ih c x q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro hinv legal
  obtain ⟨imported, inp, reader, rows, count, idx, count1, wire⟩ := args
  rw [parse.artifact.arena.read_tables_loop0_loop0.eq_1]
  dsimp only at run ⊢
  by_cases more : idx < count1
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterTag⟩, tag, run⟩ := bind_lift_ok run
    refine (Accessors.bind_ok_of tag).trans ?_
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ stepRun
    have legalTail := allReplies_suffix (split ▸ legal)
    refine (fun (h : _ = Result.ok step ∧ (fun found => ∀ next, found = .inr next → Inv next.1.t.u) step) (k : _ → _) => (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
    · cases read with
      | Err _ =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          cases Result.ok_injective (stepAt.trans (congrArg Result.ok hb))⟩
      | Ok code =>
        obtain ⟨parsed, raw, stepRun⟩ := bind_lift_ok stepRun
        refine And.imp_left (Accessors.bind_ok_of raw).trans ?_
        obtain ⟨decoded, _, decodedRun, finishing⟩ := MBody.evalWith_bind_ok stepRun
        have stepAt := (MBody.evalWith_lift_ok finishing).1
        refine (fun (h : _ = Result.ok decoded ∧ ∀ b, decoded = .inr b → (fun inner => ∀ next, inner = .inl next → Inv next.1.t.u) b) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
        · cases parsed with
          | inr failed =>
            have decodedAt := (MBody.evalWith_lift_ok decodedRun).1
            exact ⟨decodedAt, fun inner eq => by
              cases Result.ok_injective (decodedAt.trans (congrArg Result.ok eq))⟩
          | inl nodeTuple =>
            obtain ⟨afterNode, node, poly⟩ := nodeTuple
            obtain ⟨⟨interned, levels', hints'⟩, _, internRun, tailNode⟩ := bind_body_ok decodedRun
            have internEq := verified_level_store.intern_src hinv.1 hinv.2 legal internRun
            have wf' := verified_level_store.intern_wf hinv.1 hinv.2 internEq
            have tailAt := (MBody.evalWith_lift_ok tailNode).1
            refine ⟨(Accessors.bind_ok_of internEq).trans tailAt, fun inner eq next innerEq => ?_⟩
            subst inner
            obtain ⟨optRes, _, optTail⟩ := bind_eq_ok (tailAt.trans (congrArg Result.ok eq))
            cases optRes with
            | Err _ =>
              obtain ⟨_, _, impossible⟩ := bind_eq_ok optTail
              cases Result.ok_injective impossible
            | Ok _ =>
              obtain ⟨_, _, optTail⟩ := bind_eq_ok optTail
              obtain ⟨_, _, optTail⟩ := bind_eq_ok optTail
              obtain ⟨_, _, optTail⟩ := bind_eq_ok optTail
              cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective optTail))
              exact wf'
        · intro preserve
          refine ⟨stepAt, fun next nextEq => ?_⟩
          have stepEq := stepAt.trans (congrArg Result.ok nextEq)
          cases hd : decoded with
          | inl _ =>
            simp only [hd] at stepEq
            cases Result.ok_injective stepEq
          | inr inner =>
            simp only [hd] at stepEq
            cases hi : inner with
            | inr _ =>
              simp only [hi] at stepEq
              cases Result.ok_injective stepEq
            | inl carried =>
              simp only [hi] at stepEq
              cases Sum.inr.inj (Result.ok_injective stepEq)
              exact preserve _ hd _ hi
    · intro kept
      cases hs : step with
      | inl _ => exact (MBody.evalWith_lift_ok (hs ▸ tailRun)).1
      | inr args' =>
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok (hs ▸ tailRun))).2 (kept _ hs) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_tables_loop0` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_tables_loop0_src
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {count i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum
      ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)
      (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hlevels : ArenaWF input.t.u.levels)
    (hlevelIntern : ∀ fm, (alloc.sync.Arc.deref input.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0
        imported input reader rows count i).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0
        imported input reader rows count i).entry q = ok (r, rest)) :
    parse.artifact.arena.read_tables_loop0 imported input reader rows count i = ok r := by
  let NamesInv := fun (e : env.Environment) =>
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names.base ∧
    FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys.base ∧
    (∀ fm, e.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, e.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
  let LevelsInv := fun (u : term.Universes) =>
    ArenaWF u.levels ∧ ∀ fm, (alloc.sync.Arc.deref u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  let Inv := fun (s : parse.Input) => NamesInv s.env ∧ LevelsInv s.t.u
  rw [Twin.Body.Kernel.parse.artifact.arena.read_tables_loop0.eq_body] at hrun
  refine (Body.mutual_spec (spec := fun _ (args : _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (Inv args.2.1 → AllReplies (LegalReply pureClosures own) q →
      parse.artifact.arena.read_tables_loop0 args.1 args.2.1 args.2.2.1 args.2.2.2.1
        args.2.2.2.2.1 args.2.2.2.2.2 = .ok result)) _
    ?_ () (imported, input, reader, rows, count, i) q r rest hrun).2
    ⟨⟨hnames, hkeys, hintern, hnameMap⟩, ⟨hlevels, hlevelIntern⟩⟩ hq
  intro _ args calls ih start result stop run
  have prefixOf := fun c x q value rest call => (ih c x q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro hinv legal
  obtain ⟨imported, s, reader, rows, count, idx⟩ := args
  rw [parse.artifact.arena.read_tables_loop0.eq_1]
  dsimp only at run ⊢
  by_cases more : idx < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterTag⟩, tag, run⟩ := bind_lift_ok run
    refine (Accessors.bind_ok_of tag).trans ?_
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ stepRun
    have legalTail := allReplies_suffix (split ▸ legal)
    refine (fun (h : _ = Result.ok step ∧ (fun found => ∀ next, found = .inr next → Inv next.1) step) (k : _ → _) => (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
    · cases read with
      | Err _ =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          cases Result.ok_injective (stepAt.trans (congrArg Result.ok hb))⟩
      | Ok code =>
        obtain ⟨candidate, _, candidateRun, pushRun⟩ := MBody.evalWith_bind_ok stepRun
        have pushed := (MBody.evalWith_lift_ok pushRun).1
        refine (fun (h : _ = Result.ok candidate ∧ ∀ a, candidate = .inl a → (fun next => Inv next.1) a) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
        · by_cases zero : code.bv = 0#8
          · have codeEq : code = 0#u8 := UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)
            subst code
            have focused := (evalWith_dite_pos rfl).symm.trans candidateRun
            have atCandidate := (MBody.evalWith_lift_ok focused).1
            refine ⟨?_, fun a same => ?_⟩
            · split <;> first | exact atCandidate | contradiction
            · cases Sum.inl.inj (Result.ok_injective (atCandidate.trans (congrArg Result.ok same)))
              exact hinv
          · replace candidateRun := (evalWith_dite_neg zero).symm.trans candidateRun
            by_cases one : code.bv = 1#8
            · have codeEq : code = 1#u8 := UScalar.eq_of_val_eq (congrArg BitVec.toNat one)
              subst code
              have focused := (evalWith_dite_pos rfl).symm.trans candidateRun
              obtain ⟨⟨row, tail⟩, rowAt, focused⟩ := bind_lift_ok focused
              split <;> try contradiction
              have rowAt' : afterTag.row = .ok (row, tail) := rowAt
              rw [rowAt', bind_ok]
              simp only [Aeneas.Std.uncurry_apply_pair]
              obtain ⟨resolved, _, resolvedRun, closedRun⟩ := MBody.evalWith_bind_ok focused
              have closed := (MBody.evalWith_lift_ok closedRun).1
              refine (fun (h : _ = Result.ok resolved ∧ (fun val => ∀ named, val = .inr (.inr named) → Inv named.1) resolved) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
              · cases row with
                | Err _ =>
                  have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                  exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                | Ok rawRow =>
                  obtain ⟨resRow, hresRow, resolvedRun⟩ := bind_lift_ok resolvedRun
                  refine And.imp_left (Accessors.bind_ok_of hresRow).trans ?_
                  cases resRow with
                  | Err _ =>
                    have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                    exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                  | Ok parent =>
                    obtain ⟨nmArena, hnmArena, resolvedRun⟩ := bind_lift_ok resolvedRun
                    obtain ⟨nmLen, hnmLen, resolvedRun⟩ := bind_lift_ok resolvedRun
                    obtain ⟨idx32, hidx32, resolvedRun⟩ := bind_lift_ok resolvedRun
                    refine And.imp_left (Accessors.bind_ok_of hnmArena).trans ?_
                    refine And.imp_left (Accessors.bind_ok_of hnmLen).trans ?_
                    refine And.imp_left (Accessors.bind_ok_of hidx32).trans ?_
                    cases idx32 with
                    | Err _ =>
                      have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                      exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                    | Ok _ =>
                      obtain ⟨interned, _, internRun, finishRun⟩ := MBody.evalWith_bind_ok resolvedRun
                      have finished := (MBody.evalWith_lift_ok finishRun).1
                      refine (fun (h : _ = Result.ok interned ∧ (fun val => ∀ named, val = .inl named → NamesInv named.1) interned) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
                      · replace internRun := (evalWith_dite_pos rfl).symm.trans internRun
                        simp only [ite_true]
                        obtain ⟨⟨part, tail2⟩, partAt, internRun⟩ := bind_lift_ok internRun
                        refine And.imp_left (Accessors.bind_ok_of partAt).trans ?_
                        cases part with
                        | Err _ =>
                          have rAt := (MBody.evalWith_lift_ok internRun).1
                          exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                        | Ok text =>
                          obtain ⟨⟨nameKey, after⟩, _, nameRun, resRun⟩ := bind_body_ok internRun
                          have atName := env.Environment.str_name_src hinv.1.1 hinv.1.2.1
                            hinv.1.2.2.1 hinv.1.2.2.2 legal nameRun
                          have rAt := (MBody.evalWith_lift_ok resRun).1
                          refine ⟨(Accessors.bind_ok_of atName).trans rAt, fun named h => ?_⟩
                          cases Sum.inl.inj (Result.ok_injective (rAt.trans (congrArg Result.ok h)))
                          exact nameBacking_reads (str_name_backing atName)
                            hinv.1.1 hinv.1.2.1 hinv.1.2.2.1 hinv.1.2.2.2
                      · intro preserve
                        refine ⟨finished, fun named h => ?_⟩
                        have same := finished.trans (congrArg Result.ok h)
                        cases ih' : interned with
                        | inr _ =>
                          simp only [ih', bind_ok] at same
                          cases Result.ok_injective same
                        | inl decoded =>
                          obtain ⟨after, tail2, key⟩ := decoded
                          simp only [ih'] at same
                          obtain ⟨mid, midAt, same⟩ := bind_eq_ok same
                          cases Result.ok_injective midAt
                          cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective same))
                          exact ⟨preserve _ ih', hinv.2⟩
              · intro preserve
                refine ⟨closed, fun named h => ?_⟩
                have same := closed.trans (congrArg Result.ok h)
                cases rh : resolved with
                | inl refused =>
                  obtain ⟨err, tail2⟩ := refused
                  simp only [rh, Aeneas.Std.uncurry_apply_pair, bind_ok] at same
                  cases Result.ok_injective same
                | inr res =>
                  cases res with
                  | inl _ =>
                    simp only [rh, bind_ok] at same
                    cases Result.ok_injective same
                  | inr placed =>
                    simp only [rh, bind_ok] at same
                    cases Sum.inl.inj (Result.ok_injective same)
                    exact preserve _ rh
            · replace candidateRun := (evalWith_dite_neg one).symm.trans candidateRun
              by_cases two : code.bv = 2#8
              · have codeEq : code = 2#u8 := UScalar.eq_of_val_eq (congrArg BitVec.toNat two)
                subst code
                have focused := (evalWith_dite_pos rfl).symm.trans candidateRun
                obtain ⟨⟨row, tail⟩, rowAt, focused⟩ := bind_lift_ok focused
                split <;> try contradiction
                have rowAt' : afterTag.row = .ok (row, tail) := rowAt
                rw [rowAt', bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                obtain ⟨resolved, _, resolvedRun, closedRun⟩ := MBody.evalWith_bind_ok focused
                have closed := (MBody.evalWith_lift_ok closedRun).1
                refine (fun (h : _ = Result.ok resolved ∧ (fun val => ∀ named, val = .inr (.inr named) → Inv named.1) resolved) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
                · cases row with
                  | Err _ =>
                    have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                    exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                  | Ok rawRow =>
                    obtain ⟨resRow, hresRow, resolvedRun⟩ := bind_lift_ok resolvedRun
                    refine And.imp_left (Accessors.bind_ok_of hresRow).trans ?_
                    cases resRow with
                    | Err _ =>
                      have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                      exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                    | Ok parent =>
                      obtain ⟨nmArena, hnmArena, resolvedRun⟩ := bind_lift_ok resolvedRun
                      obtain ⟨nmLen, hnmLen, resolvedRun⟩ := bind_lift_ok resolvedRun
                      obtain ⟨idx32, hidx32, resolvedRun⟩ := bind_lift_ok resolvedRun
                      refine And.imp_left (Accessors.bind_ok_of hnmArena).trans ?_
                      refine And.imp_left (Accessors.bind_ok_of hnmLen).trans ?_
                      refine And.imp_left (Accessors.bind_ok_of hidx32).trans ?_
                      cases idx32 with
                      | Err _ =>
                        have rAt := (MBody.evalWith_lift_ok resolvedRun).1
                        exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                      | Ok _ =>
                        obtain ⟨interned, _, internRun, finishRun⟩ := MBody.evalWith_bind_ok resolvedRun
                        have finished := (MBody.evalWith_lift_ok finishRun).1
                        refine (fun (h : _ = Result.ok interned ∧ (fun val => ∀ named, val = .inl named → NamesInv named.1) interned) (k : _ → _) => And.imp_left (Accessors.bind_ok_of h.1).trans (k h.2)) ?_ ?_
                        · have ne21 : (2#u8 : U8) ≠ 1#u8 := by decide
                          replace internRun := (evalWith_dite_neg ne21).symm.trans internRun
                          simp only [ne21, ↓reduceIte]
                          obtain ⟨⟨part, tail2⟩, partAt, internRun⟩ := bind_lift_ok internRun
                          refine And.imp_left (Accessors.bind_ok_of partAt).trans ?_
                          cases part with
                          | Err _ =>
                            have rAt := (MBody.evalWith_lift_ok internRun).1
                            exact ⟨rAt, fun _ h => by cases Result.ok_injective (rAt.trans (congrArg Result.ok h))⟩
                          | Ok numVal =>
                            obtain ⟨⟨nameKey, after⟩, _, nameRun, resRun⟩ := bind_body_ok internRun
                            have atName := env.Environment.num_name_src hinv.1.1 hinv.1.2.1
                              hinv.1.2.2.1 hinv.1.2.2.2 legal nameRun
                            have rAt := (MBody.evalWith_lift_ok resRun).1
                            refine ⟨(Accessors.bind_ok_of atName).trans rAt, fun named h => ?_⟩
                            cases Sum.inl.inj (Result.ok_injective (rAt.trans (congrArg Result.ok h)))
                            exact nameBacking_reads (num_name_backing atName)
                              hinv.1.1 hinv.1.2.1 hinv.1.2.2.1 hinv.1.2.2.2
                        · intro preserve
                          refine ⟨finished, fun named h => ?_⟩
                          have same := finished.trans (congrArg Result.ok h)
                          cases ih' : interned with
                          | inr _ =>
                            simp only [ih', bind_ok] at same
                            cases Result.ok_injective same
                          | inl decoded =>
                            obtain ⟨after, tail2, key⟩ := decoded
                            simp only [ih'] at same
                            obtain ⟨mid, midAt, same⟩ := bind_eq_ok same
                            cases Result.ok_injective midAt
                            cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective same))
                            exact ⟨preserve _ ih', hinv.2⟩
                · intro preserve
                  refine ⟨closed, fun named h => ?_⟩
                  have same := closed.trans (congrArg Result.ok h)
                  cases rh : resolved with
                  | inl refused =>
                    obtain ⟨err, tail2⟩ := refused
                    simp only [rh, Aeneas.Std.uncurry_apply_pair, bind_ok] at same
                    cases Result.ok_injective same
                  | inr res =>
                    cases res with
                    | inl _ =>
                      simp only [rh, bind_ok] at same
                      cases Result.ok_injective same
                    | inr placed =>
                      simp only [rh, bind_ok] at same
                      cases Sum.inl.inj (Result.ok_injective same)
                      exact preserve _ rh
              · replace candidateRun := (evalWith_dite_neg two).symm.trans candidateRun
                have atCandidate := (MBody.evalWith_lift_ok candidateRun).1
                refine ⟨?_, fun a same => ?_⟩
                · split
                  · contradiction
                  · contradiction
                  · contradiction
                  · exact atCandidate
                · obtain ⟨_, _, eq⟩ := bind_eq_ok (atCandidate.trans (congrArg Result.ok same))
                  cases Result.ok_injective eq
        · intro preserve
          refine ⟨pushed, fun next nextAt => ?_⟩
          cases h : candidate with
          | inr _ =>
            have eq := pushed.trans (congrArg Result.ok nextAt)
            simp only [h, bind_ok] at eq
            cases Result.ok_injective eq
          | inl parsed =>
            obtain ⟨named, rd, key⟩ := parsed
            have eq := pushed.trans (congrArg Result.ok nextAt)
            rw [h] at eq
            obtain ⟨sum, sumAt, finish⟩ := bind_eq_ok eq
            cases sum with
            | inl _ => cases Result.ok_injective finish
            | inr _ =>
              cases Sum.inr.inj (Result.ok_injective finish)
              obtain ⟨_, _, sumAt⟩ := bind_eq_ok sumAt
              obtain ⟨_, _, sumAt⟩ := bind_eq_ok sumAt
              cases Result.ok_injective sumAt
              exact preserve _ h
    · intro preserve
      cases hs : step with
      | inl _ => exact (MBody.evalWith_lift_ok (hs ▸ tailRun)).1
      | inr args' =>
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok (hs ▸ tailRun))).2 (preserve _ hs) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, next⟩, n, run⟩ := bind_lift_ok run
    refine (Accessors.bind_ok_of n).trans ?_
    obtain ⟨step, _, stageRun, finish⟩ := MBody.evalWith_bind_ok run
    refine (Accessors.bind_ok_of (a := step) ?_).trans (MBody.evalWith_lift_ok finish).1
    cases read with
    | Err _ => exact (MBody.evalWith_lift_ok stageRun).1
    | Ok lvCount =>
      obtain ⟨value, _, levelsRun, tail⟩ := bind_body_ok stageRun
      exact (Accessors.bind_ok_of
        (parse.artifact.arena.read_tables_loop0_loop0_src hinv.2.1 hinv.2.2 legal levelsRun)).trans
        (MBody.evalWith_lift_ok tail).1

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_tables` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_tables_src
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {imported : Slice parse.artifact.InstalledRows} {rows : parse.artifact.arena.Rows}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hlevels : ArenaWF input.t.u.levels)
    (hlevelIntern : ∀ fm, (alloc.sync.Arc.deref input.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_tables input reader imported rows).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_tables input reader imported rows).entry q =
      ok (r, rest)) :
    parse.artifact.arena.read_tables input reader imported rows = ok r := by
  rw [Twin.Body.Kernel.parse.artifact.arena.read_tables.eq_body] at hrun
  unfold parse.artifact.arena.read_tables
  obtain ⟨⟨amount, next⟩, count, hrun⟩ := body_bind_lift_ok hrun
  refine (Accessors.bind_ok_of count).trans ?_
  cases amount with
  | Err _ => exact (body_lift_ok hrun).1
  | Ok n =>
    obtain ⟨result, _, nameRun, hrun⟩ := body_bind_ok hrun
    exact (Accessors.bind_ok_of
      (parse.artifact.arena.read_tables_loop0_src hnames hkeys hintern hnameMap hlevels hlevelIntern hq nameRun)).trans
      (body_lift_ok hrun).1

/-! ### Family 8: `parse.views.Input.replay_declaration_name` and `parse.artifact.decls` directory replay -/

/-- A returning legal-reply Twin run of `parse.views.Input.replay_declaration_name` agrees with
the extracted source equation. -/
theorem parse.views.Input.replay_declaration_name_src
    {self : parse.Input} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, self.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.replay_declaration_name self n).eval
      (Twin.Body.Kernel.parse.views.Input.replay_declaration_name self n).entry q = ok (r, rest)) :
    parse.views.Input.replay_declaration_name self n = ok r := by
  rw [Twin.Body.Kernel.parse.views.Input.replay_declaration_name.eq_body] at hrun
  unfold parse.views.Input.replay_declaration_name
  exact parse.views.Input.view_declaration_name_src hdecls hclosure hnames hkeys hintern hmap hq hrun

private theorem dir_next_replies {owner : Option InputId} {α : Type}
    {body : Body pureSignature α} {q rest : Cursor pureSignature} {out : α}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : body.eval body.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureClosures owner) rest := by
  obtain ⟨_, split⟩ := body_prefix _ _ run
  exact allReplies_suffix (split ▸ legal)

private def DirBackingOK (s : parse.Input) : Prop :=
  (∀ fm, s.env.decls.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  (∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures) ∧
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base ∧
  (∀ fm, s.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  (∀ fm, s.env.name_map.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

private abbrev DirTransfer (owner : Option InputId) {α : Type}
    (body : Body pureSignature α) (src : Result α) : Prop :=
  ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
    body.eval body.entry q = .ok (out, rest) → src = .ok out

private abbrev DirNameTransfer (owner : Option InputId) {α : Type}
    (P : α → Prop) (body : Body pureSignature α) (src : Result α) : Prop :=
  ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
    body.eval body.entry q = .ok (out, rest) → src = .ok out ∧ P out

private theorem dir_step {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q : β → Prop}
    (read : x = .ok a ∧ P a) (rest : P a → f a = .ok b ∧ Q b) :
    Aeneas.Std.bind x f = .ok b ∧ Q b :=
  let finish := rest read.2
  ⟨(Accessors.bind_ok_of read.1).trans finish.1, finish.2⟩

private noncomputable abbrev directoryContains := storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
  U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
  U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
  PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord

private theorem replay_directory_contains_src {owner : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc env.Decl)} {key : U32}
    (backing : ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6 m key)
      (directoryContains m key) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at ran
  unfold directoryContains storage.Map.contains_key
  obtain ⟨_, _, lookup, finish⟩ := body_bind_ok ran
  exact (Accessors.bind_ok_of (mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl backing legal lookup)).trans
    (body_lift_ok finish).1

private abbrev DirectoryReadError := error_ast.Error error.Diagnostic
private abbrev DirectoryReadStatus := core.result.Result Unit DirectoryReadError
private abbrev DirectoryReserved :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private abbrev DirectoryName :=
  parse.Input × parse.artifact.wire.Reader × U32
private abbrev DirectoryStop :=
  DirectoryReadStatus × alloc.vec.Vec U32 × alloc.vec.Vec Usize × alloc.vec.Vec U32 ×
    alloc.vec.Vec Bool × parse.Input × parse.artifact.wire.Reader × alloc.vec.Vec U32 × DirectoryReserved
private abbrev DirectoryNameResult := DirectoryName ⊕ DirectoryStop

private def finishGeneratedDirectoryName (dir : parse.artifact.decls.Directory) (s : parse.Input)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved) :
    (DirectoryReadStatus × parse.artifact.wire.Reader) ⊕ DirectoryName → Result DirectoryNameResult
  | .inl refused =>
    let (status, reader) := refused
    .ok (.inr (status, dir.blocks, dir.arities, dir.display, dir.generated, s, reader,
      rows.declarations, reserved))
  | .inr named => .ok (.inl named)

private abbrev DirectoryParentResult := (DirectoryReadStatus × parse.artifact.wire.Reader) ⊕ DirectoryName

private def finishDirectoryParent :
    parse.artifact.wire.Reader ⊕ DirectoryName →
      Result DirectoryParentResult
  | .inl tail => do
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "kernel artifact generated name does not extend its parent")
    Result.ok (.inl (.Err err, tail))
  | .inr named => .ok (.inr named)

private noncomputable def generatedDirectoryNameBody {Arg Out : Unit → Type}
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved)
    (display : U32) (start index : Usize) :
    MBody pureSignature Unit Arg Out DirectoryNameResult :=
  (MBody.lift reader.u32).bind fun read =>
    (core.result.Result.casesOn (motive := Function.const _ (MBody pureSignature Unit Arg Out DirectoryParentResult)) read.1
      (fun word =>
        (MBody.lift (lift (UScalar.cast UScalarTy.Usize word))).bind fun parent =>
          if parent ≥ index then
            MBody.lift do
              let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "kernel artifact name parent must precede its child")
              Result.ok (.inl (.Err err, read.2))
          else
            (MBody.lift (lift (start.wrapping_add parent))).bind fun actualIndex =>
              (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
                rows.declarations actualIndex)).bind fun actualParent =>
                (MBody.lift (lift (start.wrapping_add parent))).bind fun displayIndex =>
                  (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
                    dir.display displayIndex)).bind fun displayParent =>
                    (MBody.ofBody (Twin.Body.Kernel.env.Environment.name_key s.env display)).bind fun key =>
                      (MBody.lift (env.NameKey.Insts.CoreCloneClone.clone key)).bind fun cloned =>
                        (env.NameKey.casesOn (motive := Function.const _
                          (MBody pureSignature Unit Arg Out (parse.artifact.wire.Reader ⊕ DirectoryName))) cloned (MBody.lift (Result.ok (.inl read.2)))
                          (fun pre part =>
                            if pre = displayParent then
                              (MBody.lift (lift part.deref)).bind fun text =>
                                (MBody.ofBody (Twin.Body.Kernel.env.Environment.str_name
                                  s.env actualParent text)).bind fun pair =>
                                    MBody.lift (let (actual, env) := pair
                                      Result.ok (.inr ({ s with env }, read.2, actual)))
                            else MBody.lift (Result.ok (.inl read.2)))
                          (Function.const U32 (Function.const _ (MBody.lift (Result.ok (.inl read.2)))))).bind
                          fun chosen => MBody.lift (finishDirectoryParent chosen))
      (fun err => MBody.lift (Result.ok (.inl (.Err err, read.2))))).bind fun result =>
      MBody.lift (finishGeneratedDirectoryName dir s rows reserved result)

private noncomputable abbrev generatedDirectoryName (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (display : U32) (start index : Usize) :
    Result DirectoryNameResult := do
  let (read, tail) ← reader.u32
  let named : DirectoryParentResult ← match read with
    | .Ok word => do
      let parent ← lift (UScalar.cast UScalarTy.Usize word)
      if parent ≥ index then do
        let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
          (toStr "kernel artifact name parent must precede its child")
        Result.ok (.inl (.Err err, tail))
      else do
        let actualIndex ← lift (start.wrapping_add parent)
        let actualParent ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
          rows.declarations actualIndex
        let displayIndex ← lift (start.wrapping_add parent)
        let displayParent ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32)
          dir.display displayIndex
        let key ← s.env.name_key display
        let cloned ← env.NameKey.Insts.CoreCloneClone.clone key
        let chosen : parse.artifact.wire.Reader ⊕ DirectoryName ← match cloned with
          | .Str pre part =>
            if pre = displayParent then do
              let text ← lift part.deref
              let (actual, env) ← s.env.str_name actualParent text
              Result.ok (.inr ({ s with env }, tail, actual))
            else Result.ok (.inl tail)
          | _ => Result.ok (.inl tail)
        finishDirectoryParent chosen
    | .Err err => Result.ok (.inl (.Err err, tail))
  finishGeneratedDirectoryName dir s rows reserved named

private theorem generated_directory_name_src {owner : Option InputId} {P : parse.Input → Prop}
    (nameKey : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.env.Environment.name_key s.env key) (s.env.name_key key))
    (strName : ∀ (s : parse.Input) key text, P s → DirNameTransfer owner
      (fun result => P { s with env := result.2 })
      (Twin.Body.Kernel.env.Environment.str_name s.env key text) (s.env.str_name key text))
    {Arg Out : Unit → Type} {calls : (c : Unit) → Arg c → Core pureSignature (Out c)}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {display : U32} {start index : Usize}
    {q rest : Cursor pureSignature} {named : DirectoryNameResult}
    (phys : P s) (legalCopy : AllReplies (LegalReply pureClosures owner) q)
    (nameRun : (generatedDirectoryNameBody dir s reader rows reserved display start index).evalWith calls
      (generatedDirectoryNameBody dir s reader rows reserved display start index).entry q = .ok (named, rest)) :
    generatedDirectoryName dir s reader rows reserved display start index = .ok named ∧
      (∀ resolved, named = .inl resolved → P resolved.1) ∧
      (∀ stop, named = .inr stop → P stop.2.2.2.2.2.1) := by
  unfold generatedDirectoryNameBody at nameRun
  unfold generatedDirectoryName
  obtain ⟨⟨parent, afterParent⟩, parentAt, nameRun⟩ := bind_lift_ok nameRun
  rw [parentAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨parsed, _, parentRun, finish⟩ := MBody.evalWith_bind_ok nameRun
  have finished := (MBody.evalWith_lift_ok finish).1
  refine dir_step (a := parsed) (b := named)
    (P := fun value => ∀ resolved, value = .inr resolved → P resolved.1)
    (Q := fun value => (∀ resolved, value = .inl resolved → P resolved.1) ∧
      (∀ stop, value = .inr stop → P stop.2.2.2.2.2.1)) ?_ ?_
  · cases parent with
    | Err err =>
      have refused := (MBody.evalWith_lift_ok parentRun).1
      exact ⟨refused, fun _ next => by
        cases Result.ok_injective (refused.trans (congrArg Result.ok next))⟩
    | Ok word =>
      obtain ⟨parent, cast, parentRun⟩ := bind_lift_ok parentRun
      dsimp! only
      rw [cast, bind_ok]
      by_cases late : parent ≥ index
      · rw [ite_eq_left late]
        have refused := (MBody.evalWith_lift_ok
          ((evalWith_dite_pos late).symm.trans parentRun)).1
        exact ⟨refused, fun _ next => by
          obtain ⟨_, _, eq⟩ := bind_eq_ok
            (refused.trans (congrArg Result.ok next))
          cases Result.ok_injective eq⟩
      · rw [ite_eq_right late]
        replace parentRun := (evalWith_dite_neg late).symm.trans parentRun
        obtain ⟨actualIndex, startAt, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨actualParent, actualAt, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨displayIndex, dispIndex, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨displayParent, displayAt, parentRun⟩ := bind_lift_ok parentRun
        obtain ⟨key, _, readKey, parentRun⟩ := bind_body_ok parentRun
        have keyAt := nameKey _ _ phys _ _ _ legalCopy readKey
        have legalKey := dir_next_replies legalCopy readKey
        obtain ⟨cloned, cloneAt, parentRun⟩ := bind_lift_ok parentRun
        have sameIndex := Result.ok_injective (dispIndex.symm.trans startAt)
        rw [sameIndex] at displayAt
        simp only [startAt, actualAt, displayAt, keyAt, cloneAt, bind_ok]
        obtain ⟨chosen, _, choice, finish⟩ := MBody.evalWith_bind_ok parentRun
        have finished := (MBody.evalWith_lift_ok finish).1
        refine dir_step (a := chosen) (b := parsed)
          (P := fun value => ∀ resolved, value = .inr resolved → P resolved.1)
          (Q := fun value => ∀ resolved, value = .inr resolved → P resolved.1) ?_ ?_
        · cases cloned with
          | Root =>
            have refused := (MBody.evalWith_lift_ok choice).1
            exact ⟨refused, fun _ eq => by
              cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
          | Num parentKey num =>
            have refused := (MBody.evalWith_lift_ok choice).1
            exact ⟨refused, fun _ eq => by
              cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
          | Str parentKey part =>
            dsimp! only
            by_cases same : parentKey = displayParent
            · rw [ite_eq_left same]
              replace choice := (evalWith_dite_pos same).symm.trans choice
              obtain ⟨_, textAt, choice⟩ := bind_lift_ok choice
              obtain ⟨⟨actual, after⟩, _, call, finish⟩ := bind_body_ok choice
              obtain ⟨source, preserved⟩ := strName _ _ _ phys _ _ _ legalKey call
              have namedAt := (MBody.evalWith_lift_ok finish).1
              refine ⟨(Accessors.bind_ok_of textAt).trans ((Accessors.bind_ok_of source).trans namedAt), ?_⟩
              intro found eq
              cases Sum.inr.inj (Result.ok_injective
                (namedAt.trans (congrArg Result.ok eq)))
              exact preserved
            · rw [ite_eq_right same]
              have refused := (MBody.evalWith_lift_ok
                ((evalWith_dite_neg same).symm.trans choice)).1
              exact ⟨refused, fun _ eq => by
                cases Result.ok_injective (refused.trans (congrArg Result.ok eq))⟩
        · intro keep
          refine ⟨finished, ?_⟩
          intro next eq
          unfold finishDirectoryParent at finished
          cases chosen with
          | inl rejected =>
            obtain ⟨_, _, finished⟩ := bind_eq_ok finished
            cases Result.ok_injective (finished.trans (congrArg Result.ok eq))
          | inr accepted =>
            cases Sum.inr.inj (Result.ok_injective
              (finished.trans (congrArg Result.ok eq)))
            exact keep _ rfl
  · intro keep
    refine ⟨finished, ?_, ?_⟩
    · intro next eq
      unfold finishGeneratedDirectoryName at finished
      cases parsed with
      | inl rejected =>
        obtain ⟨_, _⟩ := rejected
        cases Result.ok_injective (finished.trans (congrArg Result.ok eq))
      | inr accepted =>
        cases Sum.inl.inj (Result.ok_injective
          (finished.trans (congrArg Result.ok eq)))
        exact keep _ rfl
    · intro stop eq
      unfold finishGeneratedDirectoryName at finished
      cases parsed with
      | inl rejected =>
        obtain ⟨_, _⟩ := rejected
        cases Sum.inr.inj (Result.ok_injective (finished.trans (congrArg Result.ok eq)))
        exact phys
      | inr accepted =>
        cases Result.ok_injective (finished.trans (congrArg Result.ok eq))

private abbrev DirectoryNext :=
  parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows × DirectoryReserved × U32 × parse.artifact.manifest.Provenance ×
    parse.artifact.decls.Group × Usize × Array U8 32#usize × Usize × Usize ×
    parse.artifact.decls.Group × Slice U8 × Slice U8

private noncomputable abbrev recordDirectoryMember (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (block : U32) (tag : parse.artifact.manifest.Provenance)
    (group : parse.artifact.decls.Group) (size : Usize) (address : Array U8 32#usize)
    (start index : Usize) (g : parse.artifact.decls.Group) (available payload : Slice U8)
    (display actual : U32) (generated present : Bool) : Result (DirectoryStop ⊕ DirectoryNext) := do
  let inserted : DirectoryReserved ⊕ (DirectoryNext ⊕ DirectoryStop) ←
    if present = true then Result.ok (.inl reserved)
    else do
      let (fresh, seen) ← std.collections.hash.set.HashSet.insert
        core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher reserved actual
      if fresh = true then do
        let decls ← rows.declarations.push actual
        let displays ← dir.display.push display
        let flags ← dir.generated.push generated
        let blocks ← dir.blocks.push block
        let (arity, tail) ← reader.u32
        match arity with
        | .Ok word => do
          let arity ← lift (UScalar.cast UScalarTy.Usize word)
          let arities ← dir.arities.push arity
          let idx ← parse.artifact.wire.index32 index
          match idx with
          | .Ok idx => do
            let addresses ← dir.addresses.push (address, idx)
            let next ← lift (index.wrapping_add 1#usize)
            Result.ok (.inr (.inl ({ dir with blocks, arities, addresses, display := displays, generated := flags },
              s, tail, { rows with declarations := decls }, seen, block, tag, group, size, address,
              start, next, g, available, payload)))
          | .Err err =>
            Result.ok (.inr (.inr (.Err err, blocks, arities, displays, flags, s, tail, decls, seen)))
        | .Err err =>
          Result.ok (.inr (.inr (.Err err, blocks, dir.arities, displays, flags, s, tail, decls, seen)))
      else Result.ok (.inl seen)
  match inserted with
  | .inl seen => do
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "duplicate kernel artifact declaration")
    Result.ok (.inl (.Err err, dir.blocks, dir.arities, dir.display, dir.generated, s,
      reader, rows.declarations, seen))
  | .inr written =>
    match written with
    | .inl next => Result.ok (.inr next)
    | .inr refused => Result.ok (.inl refused)

private theorem directory_member_recorded {P : parse.Input → Prop}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {block display actual : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {generated present : Bool} {next : DirectoryNext}
    (phys : P s)
    (written : recordDirectoryMember dir s reader rows reserved block tag group size address start index
      g available payload display actual generated present = Result.ok (.inr next)) : P next.2.1 := by
  unfold recordDirectoryMember at written
  obtain ⟨step, stepAt, written⟩ := bind_eq_ok written
  cases step with
  | inl seen =>
    obtain ⟨_, _, written⟩ := bind_eq_ok written
    cases Result.ok_injective written
  | inr step =>
    cases step with
    | inr refused => cases Result.ok_injective written
    | inl continued =>
      cases Sum.inr.inj (Result.ok_injective written)
      split at stepAt
      · cases Result.ok_injective stepAt
      · obtain ⟨⟨fresh, seen⟩, _, stepAt⟩ := bind_eq_ok stepAt
        change (if fresh = true then _ else _) = _ at stepAt
        split at stepAt
        · iterate 4 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
          obtain ⟨⟨arity, tail⟩, _, stepAt⟩ := bind_eq_ok stepAt
          cases arity with
          | Err err => cases Sum.inr.inj (Result.ok_injective stepAt)
          | Ok word =>
            iterate 2 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
            obtain ⟨idx, _, stepAt⟩ := bind_eq_ok stepAt
            cases idx with
            | Err err => cases Sum.inr.inj (Result.ok_injective stepAt)
            | Ok idx =>
              iterate 2 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
              cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective stepAt))
              exact phys
        · cases Result.ok_injective stepAt

private theorem directory_member_stopped {P : parse.Input → Prop}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {block display actual : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {generated present : Bool} {stop : DirectoryStop}
    (phys : P s)
    (written : recordDirectoryMember dir s reader rows reserved block tag group size address start index
      g available payload display actual generated present = Result.ok (.inl stop)) : P stop.2.2.2.2.2.1 := by
  unfold recordDirectoryMember at written
  obtain ⟨step, stepAt, written⟩ := bind_eq_ok written
  cases step with
  | inl seen =>
    obtain ⟨_, _, written⟩ := bind_eq_ok written
    cases Sum.inl.inj (Result.ok_injective written)
    exact phys
  | inr step =>
    cases step with
    | inl continued => cases Result.ok_injective written
    | inr refused =>
      cases Sum.inl.inj (Result.ok_injective written)
      split at stepAt
      · cases Result.ok_injective stepAt
      · obtain ⟨⟨fresh, seen⟩, _, stepAt⟩ := bind_eq_ok stepAt
        change (if fresh = true then _ else _) = _ at stepAt
        split at stepAt
        · iterate 4 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
          obtain ⟨⟨arity, tail⟩, _, stepAt⟩ := bind_eq_ok stepAt
          cases arity with
          | Err err =>
            cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective stepAt))
            exact phys
          | Ok word =>
            iterate 2 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
            obtain ⟨idx, _, stepAt⟩ := bind_eq_ok stepAt
            cases idx with
            | Err err =>
              cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective stepAt))
              exact phys
            | Ok idx =>
              iterate 2 obtain ⟨_, _, stepAt⟩ := bind_eq_ok stepAt
              cases Sum.inr.inj (Result.ok_injective stepAt)
        · cases Result.ok_injective stepAt

private noncomputable abbrev placeDirectoryName (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (block : U32) (tag : parse.artifact.manifest.Provenance)
    (group : parse.artifact.decls.Group) (size : Usize) (address : Array U8 32#usize)
    (start index : Usize) (g : parse.artifact.decls.Group) (available payload : Slice U8)
    (display actual : U32) (generated : Bool) : Result (DirectoryStop ⊕ DirectoryNext) := do
  let relocated ← parse.artifact.decls.check_relocation s display actual
  match relocated with
  | .Ok _ => do
    let decls ← env.Environment.impl.decls s.env
    let present ← directoryContains decls actual
    recordDirectoryMember dir s reader rows reserved block tag group size address start index
      g available payload display actual generated present
  | .Err _ =>
    Result.ok (.inl (relocated, dir.blocks, dir.arities, dir.display, dir.generated, s,
      reader, rows.declarations, reserved))

private noncomputable def placeDirectoryNameBody {Arg Out : Unit → Type}
    (dir : parse.artifact.decls.Directory)
    (s : parse.Input) (reader : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (reserved : DirectoryReserved) (block : U32) (tag : parse.artifact.manifest.Provenance)
    (group : parse.artifact.decls.Group) (size : Usize) (address : Array U8 32#usize)
    (start index : Usize) (g : parse.artifact.decls.Group) (available payload : Slice U8)
    (display actual : U32) (generated : Bool) :
    MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext) :=
  (MBody.ofBody (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display actual)).bind fun status =>
    core.result.Result.casesOn
      (motive := Function.const _ (MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext))) status
      (Function.const Unit ((MBody.lift (env.Environment.impl.decls s.env)).bind fun decls =>
        (MBody.ofBody
          (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6
            decls actual)).bind fun present =>
          MBody.lift (recordDirectoryMember dir s reader rows reserved block tag group size address start index
            g available payload display actual generated present)))
      (fun err => MBody.lift (Result.ok (.inl (.Err err, dir.blocks, dir.arities, dir.display, dir.generated,
        s, reader, rows.declarations, reserved))))

private theorem place_directory_name_src {owner : Option InputId} {P : parse.Input → Prop}
    (relocation : ∀ s display key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display key)
      (parse.artifact.decls.check_relocation s display key))
    (contains : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6
        s.env.decls.deref key) (directoryContains s.env.decls.deref key))
    {Arg Out : Unit → Type} {calls : (c : Unit) → Arg c → Core pureSignature (Out c)}
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {reserved : DirectoryReserved} {block display actual : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {generated : Bool} {q rest : Cursor pureSignature} {out : DirectoryStop ⊕ DirectoryNext}
    (phys : P s) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (placeDirectoryNameBody dir s reader rows reserved block tag group size address
      start index g available payload display actual generated).evalWith calls
      (placeDirectoryNameBody dir s reader rows reserved block tag group size address
        start index g available payload display actual generated).entry q = .ok (out, rest)) :
    placeDirectoryName dir s reader rows reserved block tag group size address start index g available
      payload display actual generated = Result.ok out ∧
      (∀ next, out = .inr next → P next.2.1) ∧
      (∀ stop, out = .inl stop → P stop.2.2.2.2.2.1) := by
  unfold placeDirectoryNameBody at run
  unfold placeDirectoryName
  obtain ⟨relocated, _, move, run⟩ := bind_body_ok run
  have moveAt := relocation _ _ _ phys _ _ _ legal move
  have legalMove := dir_next_replies legal move
  rw [moveAt, bind_ok]
  cases relocated with
  | Err err =>
    have refused := (MBody.evalWith_lift_ok run).1
    refine ⟨refused,
      (fun next eq => by cases Result.ok_injective (refused.trans (congrArg Result.ok eq))),
      fun stop eq => by
        cases Sum.inl.inj (Result.ok_injective (refused.trans (congrArg Result.ok eq)))
        exact phys⟩
  | Ok accepted =>
    obtain ⟨decls, declsAt, run⟩ := bind_lift_ok run
    have same : decls = s.env.decls.deref := (Result.ok_injective declsAt).symm
    subst decls
    obtain ⟨present, _, containsRun, finish⟩ := bind_body_ok run
    have containsAt := contains _ _ phys _ _ _ legalMove containsRun
    have written := (MBody.evalWith_lift_ok finish).1
    exact ⟨(Accessors.bind_ok_of declsAt).trans ((Accessors.bind_ok_of containsAt).trans written),
      fun next eq => directory_member_recorded phys (written.trans (congrArg Result.ok eq)),
      fun stop eq => directory_member_stopped phys (written.trans (congrArg Result.ok eq))⟩

private noncomputable def selectDirectoryMemberBody {Arg Out : Unit → Type}
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved) (block : U32)
    (tag : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group) (size : Usize)
    (address : Array U8 32#usize) (start index : Usize) (g : parse.artifact.decls.Group)
    (available payload : Slice U8) (display : U32) (generated : Bool) :
    MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext) :=
  (if generated = true then generatedDirectoryNameBody dir s reader rows reserved display start index
    else
      (MBody.ofBody (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s display)).bind fun found =>
        MBody.lift (let (actual, next) := found; Result.ok (Sum.inl (next, reader, actual)))).bind fun named =>
    (Sum.casesOn
      (motive := Function.const _ (MBody pureSignature Unit Arg Out (DirectoryStop ⊕ DirectoryNext))) named
      (fun placed => placeDirectoryNameBody dir placed.1 placed.2.1 rows reserved block tag group size address
        start index g available payload display placed.2.2 generated)
      (fun refused => MBody.lift (Result.ok (.inl refused)))).bind fun placed =>
      MBody.lift (match placed with
        | .inl _ => Result.ok placed
        | .inr _ => Result.ok placed)

private noncomputable abbrev selectDirectoryMember
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (reader : parse.artifact.wire.Reader)
    (rows : parse.artifact.arena.Rows) (reserved : DirectoryReserved) (block : U32)
    (tag : parse.artifact.manifest.Provenance) (group : parse.artifact.decls.Group) (size : Usize)
    (address : Array U8 32#usize) (start index : Usize) (g : parse.artifact.decls.Group)
    (available payload : Slice U8) (display : U32) (generated : Bool) :
    Result (DirectoryStop ⊕ DirectoryNext) := do
  let named : DirectoryNameResult ← if generated = true then generatedDirectoryName dir s reader rows reserved display start index
    else do
      let (actual, next) ← parse.views.Input.replay_declaration_name s display
      Result.ok (.inl (next, reader, actual))
  let placed : DirectoryStop ⊕ DirectoryNext ← match named with
    | .inl found =>
      let (next, tail, actual) := found
      placeDirectoryName dir next tail rows reserved block tag group size address start index
        g available payload display actual generated
    | .inr refused => Result.ok (.inl refused)
  match placed with
  | .inl _ => Result.ok placed
  | .inr _ => Result.ok placed

private theorem select_directory_member_src {owner : Option InputId} {P : parse.Input → Prop}
    (nameKey : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.env.Environment.name_key s.env key) (s.env.name_key key))
    (strName : ∀ (s : parse.Input) key text, P s → DirNameTransfer owner
      (fun result => P { s with env := result.2 })
      (Twin.Body.Kernel.env.Environment.str_name s.env key text) (s.env.str_name key text))
    (getName : ∀ s key, P s → DirNameTransfer owner (fun result => P result.2)
      (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s key)
      (parse.views.Input.replay_declaration_name s key))
    (relocation : ∀ s display key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display key)
      (parse.artifact.decls.check_relocation s display key))
    (contains : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6
        s.env.decls.deref key) (directoryContains s.env.decls.deref key))
    {Arg Out : Unit → Type} {calls : (c : Unit) → Arg c → Core pureSignature (Out c)}
    (prefixOf : ∀ c a q value rest, calls c a q = Result.ok (value, rest) → ∃ used, q = used ++ rest)
    {dir : parse.artifact.decls.Directory} {s : parse.Input} {afterFlag : parse.artifact.wire.Reader}
    {rows : parse.artifact.arena.Rows} {seen : DirectoryReserved} {block display : U32}
    {tag : parse.artifact.manifest.Provenance} {group g : parse.artifact.decls.Group}
    {size start index : Usize} {address : Array U8 32#usize} {available payload : Slice U8}
    {isGenerated : Bool} {afterCopy rest : Cursor pureSignature} {placement : DirectoryStop ⊕ DirectoryNext}
    (phys : P s) (legalCopy : AllReplies (LegalReply pureClosures owner) afterCopy)
    (place : (selectDirectoryMemberBody dir s afterFlag rows seen block tag group size address
      start index g available payload display isGenerated).evalWith calls
      (selectDirectoryMemberBody dir s afterFlag rows seen block tag group size address
        start index g available payload display isGenerated).entry afterCopy = .ok (placement, rest)) :
    selectDirectoryMember dir s afterFlag rows seen block tag group size address start index g available
      payload display isGenerated = .ok placement ∧
      (∀ next, placement = .inr next → P next.2.1) ∧
      (∀ stop, placement = .inl stop → P stop.2.2.2.2.2.1) := by
  unfold selectDirectoryMemberBody at place
  unfold selectDirectoryMember
  obtain ⟨named, qNamed, nameRun, insertRun⟩ := MBody.evalWith_bind_ok place
  obtain ⟨_, namedPrefix⟩ := member_prefix prefixOf _ _ nameRun
  have legalNamed := allReplies_suffix (namedPrefix ▸ legalCopy)
  refine dir_step (a := named) (b := placement)
    (P := fun value => (∀ resolved, value = .inl resolved → P resolved.1) ∧
      (∀ stop, value = .inr stop → P stop.2.2.2.2.2.1))
    (Q := fun value => (∀ next, value = .inr next → P next.2.1) ∧
      (∀ stop, value = .inl stop → P stop.2.2.2.2.2.1)) ?_ ?_
  · by_cases generated : isGenerated = true
    · rw [ite_eq_left generated]
      replace nameRun := (evalWith_dite_pos generated).symm.trans nameRun
      change (generatedDirectoryNameBody dir s afterFlag rows seen display start index).evalWith
        calls (generatedDirectoryNameBody dir s afterFlag rows seen display start index).entry
        afterCopy = .ok (named, qNamed) at nameRun
      change generatedDirectoryName dir s afterFlag rows seen display start index =
        .ok named ∧ _
      exact generated_directory_name_src nameKey strName phys legalCopy nameRun
    · rw [ite_eq_right generated]
      replace nameRun := (evalWith_dite_neg generated).symm.trans nameRun
      obtain ⟨⟨key, next⟩, _, call, finish⟩ := bind_body_ok nameRun
      obtain ⟨source, preserved⟩ := getName s display phys _ _ _ legalCopy call
      have atName := (MBody.evalWith_lift_ok finish).1
      refine ⟨(Accessors.bind_ok_of source).trans atName, ?_, ?_⟩
      · intro resolved eq
        cases Sum.inl.inj (Result.ok_injective (atName.trans (congrArg Result.ok eq)))
        exact preserved
      · intro stop eq
        cases Result.ok_injective (atName.trans (congrArg Result.ok eq))
  · intro keep
    obtain ⟨inserted, _, insertRun, finish⟩ := MBody.evalWith_bind_ok insertRun
    have finished := (MBody.evalWith_lift_ok finish).1
    refine dir_step (a := inserted) (b := placement)
      (P := fun value => (∀ next, value = .inr next → P next.2.1) ∧
        (∀ stop, value = .inl stop → P stop.2.2.2.2.2.1))
      (Q := fun value => (∀ next, value = .inr next → P next.2.1) ∧
        (∀ stop, value = .inl stop → P stop.2.2.2.2.2.1)) ?_ ?_
    · cases named with
      | inr err =>
        have refused := (MBody.evalWith_lift_ok insertRun).1
        refine ⟨refused,
          (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
          fun stop eq => by
            cases Sum.inl.inj (Result.ok_injective (refused.trans (congrArg Result.ok eq)))
            exact keep.2 _ rfl⟩
      | inl named =>
        have next := keep.1 _ rfl
        obtain ⟨nextInput, nextReader, actual⟩ := named
        clear * - relocation contains next legalNamed insertRun dir rows seen block tag group size
          address start index g available payload display actual nextInput nextReader isGenerated inserted
        change (placeDirectoryNameBody dir nextInput nextReader rows seen block tag group size
            address start index g available payload display actual isGenerated).evalWith calls
          (placeDirectoryNameBody dir nextInput nextReader rows seen block tag group size
            address start index g available payload display actual isGenerated).entry qNamed =
          .ok (inserted, _) at insertRun
        change placeDirectoryName dir nextInput nextReader rows seen block tag group size
          address start index g available payload display actual isGenerated = .ok inserted ∧ _
        exact place_directory_name_src (dir := dir) (rows := rows) (reserved := seen)
          (block := block) (tag := tag) (group := group) (size := size) (address := address)
          (start := start) (index := index) (g := g) (available := available) (payload := payload)
          (display := display) (actual := actual) (s := nextInput) (reader := nextReader)
          (generated := isGenerated) relocation contains next legalNamed insertRun
    · intro keep
      cases inserted <;> exact ⟨finished,
        fun next eq => keep.1 _ ((Result.ok_injective finished).trans eq),
        fun stop eq => keep.2 _ ((Result.ok_injective finished).trans eq)⟩

set_option pp.maxSteps 350 in
-- The directory loop couples nested early exits to the reader's recursive continuation.
private theorem replay_directory_members_src {owner : Option InputId}
    (P : parse.Input → Prop)
    (hasCopy : ∀ s key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.views.Input.artifact_has_copy_component s key)
      (parse.views.Input.artifact_has_copy_component s key))
    (nameKey : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.env.Environment.name_key s.env key) (s.env.name_key key))
    (strName : ∀ (s : parse.Input) key text, P s → DirNameTransfer owner
      (fun result => P { s with env := result.2 })
      (Twin.Body.Kernel.env.Environment.str_name s.env key text) (s.env.str_name key text))
    (getName : ∀ s key, P s → DirNameTransfer owner (fun result => P result.2)
      (Twin.Body.Kernel.parse.views.Input.replay_declaration_name s key)
      (parse.views.Input.replay_declaration_name s key))
    (relocation : ∀ s display key, P s → DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.check_relocation s display key)
      (parse.artifact.decls.check_relocation s display key))
    (contains : ∀ (s : parse.Input) key, P s → DirTransfer owner
      (Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6
        s.env.decls.deref key) (directoryContains s.env.decls.deref key))
    {imports : Slice parse.artifact.InstalledRows} {dir : parse.artifact.decls.Directory}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {seen} {block : U32} {tag : parse.artifact.manifest.Provenance}
    {group : parse.artifact.decls.Group} {size : Usize} {address : Array U8 32#usize}
    {start index : Usize} {g : parse.artifact.decls.Group} {available payload : Slice U8}
    (phys : P input) :
    DirNameTransfer owner (fun result => match result with
      | .inl stop => P stop.2.2.1
      | .inr next => P next.2.1)
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop
      imports dir input reader rows seen block tag group size address start index g available payload)
      (parse.artifact.decls.Directory.read_block_loop imports dir input reader rows seen block tag
        group size address start index g available payload) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop.eq_body] at ran
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧ (P a.2.2.1 → AllReplies (LegalReply pureClosures owner) q →
      parse.artifact.decls.Directory.read_block_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1
        a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = .ok result ∧
        (match result with | .inl stop => P stop.2.2.1 | .inr next => P next.2.1))) _
    ?_ () (imports, dir, input, reader, rows, seen, block, tag, group, size, address, start, index, g,
      available, payload) q out rest ran).2 phys legal
  intro _ args calls ih startReplies result stopReplies run
  clear ran
  have prefixOf := fun c a q value rest call => (ih c a q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro phys legal
  obtain ⟨imports, dir, s, reader, rows, seen, block, tag, group, size, address, start, index, g,
    available, payload⟩ := args
  rw [parse.artifact.decls.Directory.read_block_loop.eq_1]
  dsimp only at run ⊢
  by_cases more : index < size
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterRow⟩, rowAt, run⟩ := bind_lift_ok run
    have afterRow : _ := rowAt
    rw [afterRow, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨stage, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, consumed⟩ := member_prefix prefixOf _ _ step
    have legalAfter := allReplies_suffix (consumed ▸ legal)
    obtain ⟨branch, tail, close, run⟩ := MBody.evalWith_bind_ok run
    refine dir_step (a := stage) (b := result)
      (P := fun value => (∀ next, value = .inr (.inl next) → P next.2.1) ∧
        (∀ stop, value = .inr (.inr stop) → P stop.2.2.2.2.2.1))
      (Q := fun value => match value with | .inl stop => P stop.2.2.1 | .inr next => P next.2.1) ?_ ?_
    · cases read with
      | Err err =>
        have refused := (MBody.evalWith_lift_ok step).1
        exact ⟨refused,
          (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
          fun _ stop => by cases Result.ok_injective (refused.trans (congrArg Result.ok stop))⟩
      | Ok row =>
        obtain ⟨selected, rowKey, step⟩ := bind_lift_ok step
        dsimp only
        rw [rowKey, bind_ok]
        cases selected with
        | Err err =>
          have refused := (MBody.evalWith_lift_ok step).1
          exact ⟨refused,
            (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
            fun _ stop => by cases Result.ok_injective (refused.trans (congrArg Result.ok stop))⟩
        | Ok display =>
          obtain ⟨checked, _, check, close⟩ := MBody.evalWith_bind_ok step
          have closeAt := (MBody.evalWith_lift_ok close).1
          refine dir_step (a := checked) (b := stage)
            (P := fun value => (∀ next, value = .inr (.inl next) → P next.2.1) ∧
              (∀ stop, value = .inr (.inr stop) → P stop.2.2.2.2.2.1))
            (Q := fun value => (∀ next, value = .inr (.inl next) → P next.2.1) ∧
              (∀ stop, value = .inr (.inr stop) → P stop.2.2.2.2.2.1)) ?_ ?_
          · by_cases zero : display = 0#u32
            · rw [ite_eq_left zero]
              have refused := (MBody.evalWith_lift_ok ((evalWith_dite_pos zero).symm.trans check)).1
              exact ⟨refused,
                (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
                fun _ stop => by cases Result.ok_injective (refused.trans (congrArg Result.ok stop))⟩
            · rw [ite_eq_right zero]
              replace check := (evalWith_dite_neg zero).symm.trans check
              obtain ⟨copy, afterCopy, copyRun, check⟩ := bind_body_ok check
              have copyAt := hasCopy _ _ phys _ _ _ legal copyRun
              have legalCopy := dir_next_replies legal copyRun
              rw [copyAt, bind_ok]
              by_cases copied : copy = true
              · rw [ite_eq_left copied]
                have refused := (MBody.evalWith_lift_ok ((evalWith_dite_pos copied).symm.trans check)).1
                exact ⟨refused,
                  (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
                  fun _ stop => by cases Result.ok_injective (refused.trans (congrArg Result.ok stop))⟩
              · rw [ite_eq_right copied]
                replace check := (evalWith_dite_neg copied).symm.trans check
                obtain ⟨names, namesAt, check⟩ := bind_lift_ok check
                obtain ⟨count, countAt, check⟩ := bind_lift_ok check
                obtain ⟨allowed, allowedAt, check⟩ := bind_lift_ok check
                rw [namesAt, bind_ok, countAt, bind_ok, allowedAt, bind_ok]
                cases allowed with
                | Err err =>
                  have refused := (MBody.evalWith_lift_ok check).1
                  exact ⟨refused,
                    (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
                    fun _ stop => by
                      cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective (refused.trans (congrArg Result.ok stop))))
                      exact phys⟩
                | Ok _ =>
                  obtain ⟨⟨flag, afterFlag⟩, flagAt, check⟩ := bind_lift_ok check
                  rw [flagAt, bind_ok]
                  simp only [Aeneas.Std.uncurry_apply_pair]
                  obtain ⟨placement, _, place, packed⟩ := MBody.evalWith_bind_ok check
                  have packedAt := (MBody.evalWith_lift_ok packed).1
                  refine dir_step (a := placement) (b := checked)
                    (P := fun value => (∀ next, value = .inr next → P next.2.1) ∧
                      (∀ stop, value = .inl stop → P stop.2.2.2.2.2.1))
                    (Q := fun value => (∀ next, value = .inr (.inl next) → P next.2.1) ∧
                      (∀ stop, value = .inr (.inr stop) → P stop.2.2.2.2.2.1)) ?_ ?_
                  · cases flag with
                    | Err err =>
                      have refused := (MBody.evalWith_lift_ok place).1
                      exact ⟨refused,
                        (fun _ next => by cases Result.ok_injective (refused.trans (congrArg Result.ok next))),
                        fun _ stop => by
                          cases Sum.inl.inj (Result.ok_injective (refused.trans (congrArg Result.ok stop)))
                          exact phys⟩
                    | Ok isGenerated =>
                      exact select_directory_member_src (dir := dir) (rows := rows) (seen := seen)
                        (block := block) (tag := tag) (group := group) (size := size) (address := address)
                        (start := start) (index := index) (g := g) (available := available) (payload := payload)
                        (display := display) (isGenerated := isGenerated) nameKey strName getName relocation
                        contains prefixOf phys legalCopy place
                  · intro keep
                    refine ⟨packedAt, ?_, ?_⟩
                    · intro next eq
                      cases placement with
                      | inl err => cases Result.ok_injective (packedAt.trans (congrArg Result.ok eq))
                      | inr placed =>
                        cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective
                          (packedAt.trans (congrArg Result.ok eq))))
                        exact keep.1 _ rfl
                    · intro stop eq
                      cases placement with
                      | inl err =>
                        cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective
                          (packedAt.trans (congrArg Result.ok eq))))
                        exact keep.2 _ rfl
                      | inr placed => cases Result.ok_injective (packedAt.trans (congrArg Result.ok eq))
          · intro keep
            refine ⟨closeAt, ?_, ?_⟩
            · intro next eq
              cases checked with
              | inl err =>
                obtain ⟨_, _, closeAt⟩ := bind_eq_ok closeAt
                cases Result.ok_injective (closeAt.trans (congrArg Result.ok eq))
              | inr placed =>
                cases Sum.inr.inj (Result.ok_injective (closeAt.trans (congrArg Result.ok eq)))
                exact keep.1 _ rfl
            · intro stop eq
              cases checked with
              | inl err =>
                obtain ⟨_, _, closeAt⟩ := bind_eq_ok closeAt
                cases Sum.inr.inj (Result.ok_injective (closeAt.trans (congrArg Result.ok eq)))
                exact phys
              | inr placed =>
                cases Sum.inr.inj (Result.ok_injective (closeAt.trans (congrArg Result.ok eq)))
                exact keep.2 _ rfl
    · intro keep
      have normalized := (MBody.evalWith_lift_ok close).1
      rw [normalized, bind_ok]
      cases stage with
      | inl err =>
        obtain ⟨_, _⟩ := err
        cases Result.ok_injective normalized
        have closed := (MBody.evalWith_lift_ok run).1
        exact ⟨closed, by rw [← Result.ok_injective closed]; exact phys⟩
      | inr value =>
        cases value with
        | inr err =>
          cases Result.ok_injective normalized
          have closed := (MBody.evalWith_lift_ok run).1
          exact ⟨closed, by rw [← Result.ok_injective closed]; exact keep.2 _ rfl⟩
        | inl next =>
          have nextOk := keep.1 _ rfl
          cases Result.ok_injective normalized
          exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 nextOk ((MBody.evalWith_lift_ok close).2 ▸ legalAfter)
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    have closed := (MBody.evalWith_lift_ok run).1
    exact ⟨closed, by rw [← Result.ok_injective closed]; exact phys⟩

private theorem replay_directory_read_block_src {owner : Option InputId} {P : parse.Input → Prop}
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {dir : parse.artifact.decls.Directory} {imports : Slice parse.artifact.InstalledRows}
    {rows : parse.artifact.arena.Rows} {seen} {block : U32}
    {tag : parse.artifact.manifest.Provenance}
    (phys : P input)
    (readMembers : ∀ rd groups sizes group size address available payload,
      DirNameTransfer owner (fun result => match result with
        | .inl stop => P stop.2.2.1
        | .inr next => P next.2.1)
        (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop imports
          { dir with groups, sizes } input rd rows seen block tag group size address rows.declarations.len
          0#usize .Single available payload)
        (parse.artifact.decls.Directory.read_block_loop imports
          { dir with groups, sizes } input rd rows seen block tag group size address rows.declarations.len
          0#usize .Single available payload)) :
    DirNameTransfer owner (fun out => P out.2.2.1)
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block
        dir input reader imports rows seen block tag)
      (parse.artifact.decls.Directory.read_block dir input reader imports rows seen block tag) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.Directory.read_block.eq_body] at ran
  rw [parse.artifact.decls.Directory.read_block.eq_def]
  obtain ⟨⟨group, afterGroup⟩, groupAt, ran⟩ := body_bind_lift_ok ran
  apply And.imp_left (Accessors.bind_ok_of groupAt).trans
  cases group with
  | Err err =>
    have h := (body_lift_ok ran).1
    cases Result.ok_injective h
    exact ⟨rfl, phys⟩
  | Ok group =>
    obtain ⟨⟨size, afterCount⟩, countAt, ran⟩ := body_bind_lift_ok ran
    apply And.imp_left (Accessors.bind_ok_of countAt).trans
    cases size with
    | Err err =>
      have h := (body_lift_ok ran).1
      cases Result.ok_injective h
      exact ⟨rfl, phys⟩
    | Ok size =>
      by_cases empty : size = 0#usize
      · replace ran := (body_dite_pos empty).symm.trans ran
        simp only [empty]
        have h := (body_lift_ok ran).1
        refine ⟨h, ?_⟩
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact phys
      · replace ran := (body_dite_neg empty).symm.trans ran
        simp only [Aeneas.Std.uncurry_apply_pair]
        rw [ite_eq_right empty]
        obtain ⟨single, singleAt, ran⟩ := body_bind_lift_ok ran
        obtain ⟨blockStart, guarded, ran⟩ := body_bind_lift_ok ran
        rw [singleAt, bind_ok, guarded, bind_ok]
        cases blockStart with
        | inr err =>
          have h := (body_lift_ok ran).1
          cases Result.ok_injective h
          refine ⟨rfl, ?_⟩
          split at guarded
          · split at guarded
            · obtain ⟨_, _, guarded⟩ := bind_eq_ok guarded
              cases Sum.inr.inj (Result.ok_injective guarded)
              exact phys
            · cases Result.ok_injective guarded
          · cases Result.ok_injective guarded
        | inl payload =>
          obtain ⟨⟨addressBytes, afterAddr⟩, addressAt, ran⟩ := body_bind_lift_ok ran
          apply And.imp_left (Accessors.bind_ok_of addressAt).trans
          cases addressBytes with
          | Err err =>
            have h := (body_lift_ok ran).1
            cases Result.ok_injective h
            exact ⟨rfl, phys⟩
          | Ok bytes =>
            obtain ⟨cast, castAt, ran⟩ := body_bind_lift_ok ran
            obtain ⟨address, converted, ran⟩ := body_bind_lift_ok ran
            apply And.imp_left (fun h => (Accessors.bind_ok_of castAt).trans ((Accessors.bind_ok_of converted).trans h))
            cases address with
            | Err err =>
              have h := (body_lift_ok ran).1
              refine ⟨h, ?_⟩
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact phys
            | Ok digest =>
              obtain ⟨groups, groupsAt, ran⟩ := body_bind_lift_ok ran
              obtain ⟨sizes, sizesAt, ran⟩ := body_bind_lift_ok ran
              obtain ⟨result, _, loop, finish⟩ := body_bind_ok ran
              obtain ⟨loopEq, loopP⟩ := readMembers _ _ _ _ _ _ _ _ _ _ _ legal loop
              have finEq := (body_lift_ok finish).1
              refine ⟨(Accessors.bind_ok_of groupsAt).trans ((Accessors.bind_ok_of sizesAt).trans
                ((Accessors.bind_ok_of loopEq).trans finEq)), ?_⟩
              cases result with
              | inl stop =>
                cases Result.ok_injective finEq
                exact loopP
              | inr next =>
                cases Result.ok_injective finEq
                exact loopP

private theorem directory_source_dependent_step {α β γ : Type} {x : Result (α ⊕ β)}
    {f : α ⊕ β → Result γ} {step : α ⊕ β} {out : γ} {keeps : β → Prop}
    (read : x = .ok step ∧ ∀ b, step = .inr b → keeps b)
    (tail : (∀ b, step = .inr b → keeps b) → f step = .ok out) :
    Aeneas.Std.bind x f = .ok out :=
  (Accessors.bind_ok_of read.1).trans (tail read.2)

private theorem replay_directory_loop_src {owner : Option InputId}
    (P : parse.Input → parse.artifact.arena.Rows → Prop)
    (block : ∀ dir s rd imports rows seen index tag q rest out,
      P s rows → AllReplies (LegalReply pureClosures owner) q →
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen index tag).eval
        (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen index tag).entry q =
        .ok (out, rest) →
      parse.artifact.decls.Directory.read_block dir s rd imports rows seen index tag = .ok out ∧
        (out.1 = .Ok () → P out.2.2.1 out.2.2.2.2.1))
    {imports : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {tag : parse.artifact.manifest.Provenance}
    {seen} {count ord : Usize} (phys : P input rows) :
    DirTransfer owner
      (Twin.Body.Kernel.parse.artifact.decls.read_directory_loop imports input reader rows tag count dir seen ord)
      (parse.artifact.decls.read_directory_loop imports input reader rows tag count dir seen ord) := by
  intro q rest out legal ran
  rw [Twin.Body.Kernel.parse.artifact.decls.read_directory_loop.eq_body] at ran
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (P a.2.1 a.2.2.2.1 → AllReplies (LegalReply pureClosures owner) q →
      parse.artifact.decls.read_directory_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1
        a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (imports, input, reader, rows, tag, count, dir, seen, ord) q out rest ran).2 phys legal
  intro _ args calls ih start result stop run
  have prefixOf := fun c a q value rest call => (ih c a q value rest call).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro phys legal
  obtain ⟨imports, s, reader, rows, tag, count, dir, seen, ord⟩ := args
  rw [parse.artifact.decls.read_directory_loop.eq_1]
  dsimp only at run ⊢
  by_cases more : ord < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨next, nextAt, run⟩ := bind_lift_ok run
    obtain ⟨status, statusAt, run⟩ := bind_lift_ok run
    refine (Accessors.bind_ok_of nextAt).trans ((Accessors.bind_ok_of statusAt).trans ?_)
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ stepRun
    have legalAfter := allReplies_suffix (split ▸ legal)
    refine directory_source_dependent_step (step := step)
      (keeps := fun next => P next.1 next.2.2.1) ?_ ?_
    · cases status with
      | Err err =>
        have stepAt := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨stepAt, fun b hb => by
          have impossible := Result.ok_injective (stepAt.trans (congrArg Result.ok hb))
          cases impossible⟩
      | Ok k =>
        obtain ⟨⟨read, afterDir, after, tail, afterRows, afterSeen⟩, _, blockRun, run⟩ := bind_body_ok stepRun
        obtain ⟨readAt, afterPhys⟩ := block _ _ _ _ _ _ _ _ _ _ _ phys legal blockRun
        have stepAt := (MBody.evalWith_lift_ok run).1
        refine ⟨(Accessors.bind_ok_of readAt).trans stepAt, ?_⟩
        intro args argsAt
        have eq := stepAt.trans (congrArg Result.ok argsAt)
        cases read with
        | Err err => cases (Result.ok_injective eq)
        | Ok _ =>
          cases Sum.inr.inj (Result.ok_injective eq)
          exact afterPhys (by cases ‹Unit›; rfl)
    · intro preserve
      cases h : step with
      | inl _ => exact (MBody.evalWith_lift_ok (h ▸ tailRun)).1
      | inr args =>
        exact (ih () _ _ _ _ (MBody.evalWith_call_ok (h ▸ tailRun))).2 (preserve _ h) legalAfter
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1


private theorem dir_backing_read_block_loop {owner : Option InputId}
    {imports : Slice parse.artifact.InstalledRows} {dir : parse.artifact.decls.Directory}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {seen : DirectoryReserved} {block : U32} {tag : parse.artifact.manifest.Provenance}
    {group : parse.artifact.decls.Group} {size : Usize} {address : Array U8 32#usize}
    {start index : Usize} {g : parse.artifact.decls.Group} {available payload : Slice U8}
    (phys : DirBackingOK input) :
    DirNameTransfer owner (fun result => match result with
      | .inl stop => DirBackingOK stop.2.2.1
      | .inr next => DirBackingOK next.2.1)
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop
        imports dir input reader rows seen block tag group size address start index g available payload)
      (parse.artifact.decls.Directory.read_block_loop
        imports dir input reader rows seen block tag group size address start index g available payload) :=
  replay_directory_members_src DirBackingOK
    (fun _ _ p _ _ _ legal ran => parse.views.Input.artifact_has_copy_component_src p.2.2.2.1 legal ran)
    (fun _ _ p _ _ _ legal ran => env.Environment.name_key_src p.2.2.2.1 legal ran)
    (fun s key text p q rest out legal ran => by
      obtain ⟨decls, closures, names, keys, intern, display⟩ := p
      have source := env.Environment.str_name_src names keys intern display legal ran
      have frame := str_name_backing source
      obtain ⟨names', keys', intern', display'⟩ := nameBacking_reads frame names keys intern display
      have declsEq : out.2.decls = s.env.decls := congrArg (·.2.2.2.2) frame
      exact ⟨source, declsEq.symm ▸ decls, closures, names', keys', intern', display'⟩)
    (fun s key p q rest out legal ran => by
      obtain ⟨decls, closures, names, keys, intern, display⟩ := p
      rw [Twin.Body.Kernel.parse.views.Input.replay_declaration_name.eq_body] at ran
      unfold parse.views.Input.replay_declaration_name
      obtain ⟨source, frame, hClos, hCur⟩ :=
        parse.views.Input.view_declaration_name_replay decls closures names keys intern display legal ran
      obtain ⟨names', keys', intern', display'⟩ := nameBacking_reads frame names keys intern display
      have declsEq : out.2.env.decls = s.env.decls := congrArg (·.2.2.2.2) frame
      exact ⟨source, declsEq.symm ▸ decls,
        fun cur hc => hClos.symm ▸ closures cur (hCur.symm.trans hc),
        names', keys', intern', display'⟩)
    (fun _ _ _ p _ _ _ legal ran => parse.artifact.decls.check_relocation_src p.2.2.1 legal ran)
    (fun _ _ p => replay_directory_contains_src p.1)
    phys

/-- A returning legal-reply Twin run of `parse.artifact.decls.Directory.read_block_loop` agrees
with the extracted source equation. -/
theorem parse.artifact.decls.Directory.read_block_loop_src
    {imported : Slice parse.artifact.InstalledRows} {d : parse.artifact.decls.Directory}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {r : parse.artifact.arena.Rows}
    {reserved : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : U32} {provenance : parse.artifact.manifest.Provenance}
    {val : parse.artifact.decls.Group} {val1 : Usize} {val2 : Array U8 32#usize}
    {start index : Usize} {g : parse.artifact.decls.Group} {s s1 : Slice U8}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
        parse.artifact.arena.Rows ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) ⊕
      (parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
        parse.artifact.arena.Rows ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)}
    (hdecls : ∀ fm, input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop
        imported d input reader r reserved block provenance val val1 val2 start index g s s1).eval
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block_loop
        imported d input reader r reserved block provenance val val1 val2 start index g s s1).entry q =
      ok (res, rest)) :
    parse.artifact.decls.Directory.read_block_loop
      imported d input reader r reserved block provenance val val1 val2 start index g s s1 = ok res :=
  (dir_backing_read_block_loop ⟨hdecls, hclosure, hnames, hkeys, hintern, hmap⟩ q rest res hq hrun).1

private theorem dir_backing_read_block {owner : Option InputId}
    (dir : parse.artifact.decls.Directory) (s : parse.Input) (rd : parse.artifact.wire.Reader)
    (imports : Slice parse.artifact.InstalledRows) (rows : parse.artifact.arena.Rows)
    (seen : DirectoryReserved) (ordinal : U32) (tag : parse.artifact.manifest.Provenance)
    (q rest : Cursor pureSignature) (out) (phys : DirBackingOK s)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen ordinal tag).eval
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block dir s rd imports rows seen ordinal tag).entry q =
      ok (out, rest)) :
    parse.artifact.decls.Directory.read_block dir s rd imports rows seen ordinal tag = ok out ∧
      (out.1 = .Ok () → DirBackingOK out.2.2.1) :=
  let ⟨eq, keep⟩ := replay_directory_read_block_src phys
    (fun _ _ _ _ _ _ _ _ => dir_backing_read_block_loop phys) q rest out legal ran
  ⟨eq, fun _ => keep⟩

/-- A returning legal-reply Twin run of `parse.artifact.decls.Directory.read_block` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.Directory.read_block_src
    {self : parse.artifact.decls.Directory} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {rows : parse.artifact.arena.Rows}
    {reserved : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : U32} {provenance : parse.artifact.manifest.Provenance}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
      parse.artifact.arena.Rows ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hdecls : ∀ fm, input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block
        self input reader imported rows reserved block provenance).eval
      (Twin.Body.Kernel.parse.artifact.decls.Directory.read_block
        self input reader imported rows reserved block provenance).entry q = ok (res, rest)) :
    parse.artifact.decls.Directory.read_block
      self input reader imported rows reserved block provenance = ok res :=
  (dir_backing_read_block self input reader imported rows reserved block provenance
    q rest res ⟨hdecls, hclosure, hnames, hkeys, hintern, hmap⟩ hq hrun).1

/-- A returning legal-reply Twin run of `parse.artifact.decls.read_directory_loop` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.read_directory_loop_src
    {imported : Slice parse.artifact.InstalledRows} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance} {count : Usize}
    {directory : parse.artifact.decls.Directory}
    {reserved : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {block : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : (core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic) ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows) ⊕
      (parse.artifact.decls.Directory × parse.Input × parse.artifact.wire.Reader ×
        parse.artifact.arena.Rows)}
    (hdecls : ∀ fm, input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.read_directory_loop
        imported input reader rows provenance count directory reserved block).eval
      (Twin.Body.Kernel.parse.artifact.decls.read_directory_loop
        imported input reader rows provenance count directory reserved block).entry q = ok (res, rest)) :
    parse.artifact.decls.read_directory_loop
      imported input reader rows provenance count directory reserved block = ok res :=
  replay_directory_loop_src (fun s _ => DirBackingOK s) dir_backing_read_block
    ⟨hdecls, hclosure, hnames, hkeys, hintern, hmap⟩ q rest res hq hrun

/-- A returning legal-reply Twin run of `parse.artifact.decls.read_directory` agrees with
the extracted source equation. -/
theorem parse.artifact.decls.read_directory_src
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {imported : Slice parse.artifact.InstalledRows} {rows : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic) ×
      parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows}
    (hdecls : ∀ fm, input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hclosure : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.read_directory
        input reader imported rows provenance).eval
      (Twin.Body.Kernel.parse.artifact.decls.read_directory
        input reader imported rows provenance).entry q = ok (res, rest)) :
    parse.artifact.decls.read_directory input reader imported rows provenance = ok res := by
  rw [Twin.Body.Kernel.parse.artifact.decls.read_directory.eq_body] at hrun
  unfold parse.artifact.decls.read_directory
  obtain ⟨⟨amount, _⟩, count, hrun⟩ := body_bind_lift_ok hrun
  refine (Accessors.bind_ok_of count).trans ?_
  cases amount with
  | Err _ => exact (body_lift_ok hrun).1
  | Ok bound =>
    obtain ⟨_, init, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨_, _, loop, hrun⟩ := body_bind_ok hrun
    exact (Accessors.bind_ok_of init).trans
      ((Accessors.bind_ok_of
        (parse.artifact.decls.read_directory_loop_src hdecls hclosure hnames hkeys hintern hmap hq loop)).trans
        (body_lift_ok hrun).1)

end Leap.Host.Transfer
