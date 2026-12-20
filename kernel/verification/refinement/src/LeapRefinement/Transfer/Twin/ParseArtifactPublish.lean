import LeapRefinement.Transfer.Twin.InductiveDeclare
import LeapRefinement.Transfer.Twin.ParseViews
import LeapRefinement.Host.Twin.Bodies.L005_6
import LeapRefinement.Host.Twin.Bodies.L006_3
import LeapRefinement.Host.Twin.Bodies.L007_3
import LeapRefinement.Host.Twin.Bodies.L011_0
import LeapRefinement.Host.Twin.Bodies.L012_1
import LeapRefinement.Transfer.Twin.Env
import Layered.Check.ModuleTermReads
import Layered.Stateful.DeclareNodeP

/-! Legal-reply source transfer for `parse.views.Input.register_artifact_declaration`, the
`parse.artifact.decls.BlockReader` declaration-publication loops, and `parse.artifact.arena`
term reading. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

private theorem views_register_fields {before after : parse.views.ModuleViews}
    {key display : U32} {ev : env.Environment} {changed : Bool}
    (call : parse.views.ModuleViews.register before key display ev = .ok (changed, after)) :
    after.identities = before.identities ∧ after.closures = before.closures ∧
      after.current = before.current := by
  unfold parse.views.ModuleViews.register at call
  unwind call
  all_goals
    cases Result.ok_injective call
    exact ⟨rfl, rfl, rfl⟩

/-- A returning legal-reply Twin run of `parse.views.Input.register_artifact_declaration` agrees
with the extracted source equation. -/
theorem parse.views.Input.register_artifact_declaration_src
    {self : parse.Input} {nm display : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : parse.Input}
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord self.views.identities)
    (hclosures : ∀ current, self.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.register_artifact_declaration self nm display).eval
      (Twin.Body.Kernel.parse.views.Input.register_artifact_declaration self nm display).entry q =
      .ok (r, rest)) :
    parse.views.Input.register_artifact_declaration self nm display = .ok r := by
  rw [Twin.Body.Kernel.parse.views.Input.register_artifact_declaration.eq_body] at hrun
  unfold parse.views.Input.register_artifact_declaration
  obtain ⟨⟨changed, ready⟩, _, regRun, finish⟩ := body_bind_ok hrun
  have regEq := parse.views.ModuleViews.register_src hid hdecls hq regRun
  obtain ⟨_, hcls, hcur⟩ := views_register_fields regEq
  obtain ⟨_, pre⟩ := body_prefix _ _ regRun
  have hq' := allReplies_suffix (pre ▸ hq)
  refine (Accessors.bind_ok_of regEq).trans ?_
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases changed with
  | true =>
    simp only [↓reduceIte]
    replace finish := (body_dite_pos (rfl : true = true)).symm.trans finish
    refine parse.views.Input.refresh_context_src ?_ ?_
      (fun cur hc => hcls.symm ▸ hclosures cur (hcur.symm.trans hc)) hq' finish
    · intro m hm fm hf
      cases Result.ok_injective hm
      exact hnameMap fm hf
    · intro m hm fm hf
      cases Result.ok_injective hm
      exact hdecls fm hf
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (body_lift_ok ((body_dite_neg (by decide : false ≠ true)).symm.trans finish)).1

private theorem register_artifact_declaration_fields {self out : parse.Input} {nm display : U32}
    (call : parse.views.Input.register_artifact_declaration self nm display = .ok out) :
    out.env = self.env ∧ out.views.identities = self.views.identities ∧
      out.views.closures = self.views.closures ∧ out.views.current = self.views.current := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨changed, ready⟩, regEq, tail⟩ := bind_eq_ok call
  obtain ⟨hid, hcls, hcur⟩ := views_register_fields regEq
  simp only [Aeneas.Std.uncurry_apply_pair] at tail
  cases changed with
  | true =>
    simp only [↓reduceIte] at tail
    have fields := (Layered.Check.refresh_context_progress tail).1
    exact ⟨congrArg (·.env) fields,
      (congrArg (fun x => x.views.identities) fields).trans hid,
      (congrArg (fun x => x.views.closures) fields).trans hcls,
      (congrArg (fun x => x.views.current) fields).trans hcur⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    cases Result.ok_injective tail
    exact ⟨rfl, hid, hcls, hcur⟩

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.read_block_loop0_loop0`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.read_block_loop0_loop0_src
    {self : parse.artifact.decls.BlockReader}
    {iter : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter U32)}
    {i : U32} {input : parse.Input} {r : parse.artifact.wire.Reader}
    {group : parse.artifact.decls.Group} {size start i1 : Usize} {g : parse.artifact.decls.Group}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : parse.Input × parse.artifact.wire.Reader}
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord input.views.identities)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
        self iter i input r group size start i1 g).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0
        self iter i input r group size start i1 g).entry q = .ok (out, rest)) :
    parse.artifact.decls.BlockReader.read_block_loop0_loop0
      self iter i input r group size start i1 g = .ok out := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop0.eq_body] at hrun
  let Inv (s : parse.Input) : Prop :=
    (∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s.views.identities ∧
    (∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
  let spec (_ : Unit) (p : parse.artifact.decls.BlockReader ×
      core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter U32) × U32 ×
      parse.Input × parse.artifact.wire.Reader × parse.artifact.decls.Group ×
      Usize × Usize × Usize × parse.artifact.decls.Group)
      (cursor : Cursor pureSignature) (res : parse.Input × parse.artifact.wire.Reader)
      (_ : Cursor pureSignature) : Prop :=
    let (self, iter, i, input, r, group, size, start, i1, g) := p
    Inv input → AllReplies (LegalReply pureClosures own) cursor →
      parse.artifact.decls.BlockReader.read_block_loop0_loop0
        self iter i input r group size start i1 g = .ok res
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (self, iter, i, input, r, group, size, start, i1, g) q out rest hrun
    ⟨hnameMap, hdecls, hid, hclosures⟩ hq
  intro _ ⟨self, iter, i, input, r, group, size, start, i1, g⟩ calls ih cursor res tail run hinv legal
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop0.eq_def]
  obtain ⟨⟨item, nextIter⟩, nextEq, run⟩ := bind_lift_ok run
  refine (Accessors.bind_ok_of nextEq).trans ?_
  cases item with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some pair =>
    obtain ⟨idx, nm⟩ := pair
    obtain ⟨off, offEq, run⟩ := bind_lift_ok run
    obtain ⟨disp, dispEq, run⟩ := bind_lift_ok run
    obtain ⟨input1, _, regRun, run⟩ := bind_body_ok run
    have regEq := parse.views.Input.register_artifact_declaration_src
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2 legal regRun
    obtain ⟨henv, hid', hcls', hcur'⟩ := register_artifact_declaration_fields regEq
    obtain ⟨_, pre⟩ := body_prefix _ _ regRun
    have hinv1 : Inv input1 :=
      ⟨henv.symm ▸ hinv.1, henv.symm ▸ hinv.2.1, hid'.symm ▸ hinv.2.2.1,
        fun cur hc => hcls'.symm ▸ hinv.2.2.2 cur (hcur'.symm.trans hc)⟩
    have tailEq := ih () _ _ _ _ (MBody.evalWith_call_ok run) hinv1 (allReplies_suffix (pre ▸ legal))
    exact (Accessors.bind_ok_of offEq).trans
      ((Accessors.bind_ok_of dispEq).trans
        ((Accessors.bind_ok_of regEq).trans tailEq))

/-- A returning legal-reply Twin run of `parse.artifact.decls.BlockReader.read_block_loop0_loop1`
agrees with the extracted source equation. -/
theorem parse.artifact.decls.BlockReader.read_block_loop0_loop1_src
    {d : parse.artifact.decls.Directory} {declarations : alloc.vec.Vec env.Decl}
    {input : parse.Input} {r : parse.artifact.wire.Reader} {start i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {out : (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        parse.Input × parse.artifact.wire.Reader)}
    (hnames : ArenaWF input.env.names)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord input.views.identities)
    (hclosures : ∀ current, input.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
        d declarations input r start i).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1
        d declarations input r start i).entry q = .ok (out, rest)) :
    parse.artifact.decls.BlockReader.read_block_loop0_loop1
      d declarations input r start i = .ok out := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0_loop1.eq_body] at hrun
  let Inv (s : parse.Input) : Prop :=
    ArenaWF s.env.names ∧
    (∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    (∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
    FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s.views.identities ∧
    (∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
  let spec (_ : Unit) (p : parse.artifact.decls.Directory × alloc.vec.Vec env.Decl ×
      parse.Input × parse.artifact.wire.Reader × Usize × Usize)
      (cursor : Cursor pureSignature)
      (res : (parse.Input × parse.artifact.wire.Reader) ⊕
        (core.result.Result Unit (error_ast.Error error.Diagnostic) ×
          parse.Input × parse.artifact.wire.Reader))
      (_ : Cursor pureSignature) : Prop :=
    let (d, declarations, input, r, start, i) := p
    Inv input → AllReplies (LegalReply pureClosures own) cursor →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1
        d declarations input r start i = .ok res
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (d, declarations, input, r, start, i) q out rest hrun
    ⟨hnames, hnameMap, hdecls, hid, hclosures⟩ hq
  intro _ ⟨d, declarations, input, r, start, i⟩ calls ih cursor res tail run hinv legal
  rw [parse.artifact.decls.BlockReader.read_block_loop0_loop1.eq_def]
  obtain ⟨⟨item, remaining⟩, popped, run⟩ := bind_lift_ok run
  refine (Accessors.bind_ok_of popped).trans ?_
  cases item with
  | none => exact (MBody.evalWith_lift_ok run).1
  | some row =>
    obtain ⟨⟨status, after⟩, _, insRun, run⟩ := bind_body_ok run
    have insEq := parse.Input.insert_decl_src
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2 legal insRun
    obtain ⟨_, pre1⟩ := body_prefix _ _ insRun
    have legal1 := allReplies_suffix (pre1 ▸ legal)
    refine (Accessors.bind_ok_of insEq).trans ?_
    cases status with
    | Err _ => exact (MBody.evalWith_lift_ok run).1
    | Ok u =>
      cases u
      have envEq := Layered.Check.insert_decl_env insEq
      have arcEq : input.env.insert_arc (alloc.sync.Arc.new row) = Result.ok (.Ok (), after.env) := by
        simpa only [env.Environment.insert, lift, bind_ok] using envEq
      obtain ⟨namesEq, mapEq, _, _⟩ := Layered.Check.env_insert_arc_name_tables arcEq
      have declsEq := Layered.Check.env_insert_decls_flat_ok envEq
      have viewsEq : after.views = input.views := congrArg (·.views) (Layered.Check.insert_decl_frame insEq).1
      have hinvAfter : Inv after :=
        ⟨namesEq.symm ▸ hinv.1, mapEq.symm ▸ hinv.2.1, declsEq.symm ▸ hinv.2.2.1,
          viewsEq.symm ▸ hinv.2.2.2.1, viewsEq.symm ▸ hinv.2.2.2.2⟩
      obtain ⟨off, offEq, run⟩ := bind_lift_ok run
      obtain ⟨disp, dispEq, run⟩ := bind_lift_ok run
      obtain ⟨input2, _, regRun, run⟩ := bind_body_ok run
      have regEq := parse.views.Input.register_artifact_declaration_src
        hinvAfter.2.1 hinvAfter.2.2.1 hinvAfter.2.2.2.1 hinvAfter.2.2.2.2 legal1 regRun
      obtain ⟨henv2, hid2, hcls2, hcur2⟩ := register_artifact_declaration_fields regEq
      obtain ⟨_, pre2⟩ := body_prefix _ _ regRun
      have hinv2 : Inv input2 :=
        ⟨henv2.symm ▸ hinvAfter.1, henv2.symm ▸ hinvAfter.2.1, henv2.symm ▸ hinvAfter.2.2.1,
          hid2.symm ▸ hinvAfter.2.2.2.1,
          fun cur hc => hcls2.symm ▸ hinvAfter.2.2.2.2 cur (hcur2.symm.trans hc)⟩
      obtain ⟨nextIdx, nextEq, run⟩ := bind_lift_ok run
      have tailEq := ih () _ _ _ _ (MBody.evalWith_call_ok run) hinv2 (allReplies_suffix (pre2 ▸ legal1))
      exact (Accessors.bind_ok_of offEq).trans
        ((Accessors.bind_ok_of dispEq).trans
          ((Accessors.bind_ok_of regEq).trans
            ((Accessors.bind_ok_of nextEq).trans tailEq)))

/-! ### Family 7: `parse.artifact.arena.read_terms_loop` and `parse.artifact.arena.read_terms` -/

private def TermsBackingOK (s : parse.Input) : Prop :=
  TermStoreWF s.t.scope ∧ ArenaWF s.env.names ∧
  ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

private theorem replay_construct_artifact_src {s : parse.Input} {node : expr_ast.Node}
    {leaf : Bool} {fresh : Option U32} {scope : scope_backend.Storage} {owner : Option InputId}
    {q rest : Cursor pureSignature} (physical : TermsBackingOK s)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.construct_artifact s.t.scope node leaf).eval
      (Twin.Body.Kernel.scope_backend.Storage.construct_artifact s.t.scope node leaf).entry q =
        .ok ((fresh, scope), rest)) :
    scope_backend.Storage.construct_artifact s.t.scope node leaf = .ok (fresh, scope) ∧
      TermsBackingOK { s with t := { s.t with scope } } := by
  obtain ⟨store, names, decls⟩ := physical
  have call := scope_backend.Storage.construct_artifact_src store legal run
  have source : s.t.scope.node node leaf true = .ok (fresh, scope) := call
  have wf := Layered.Terms.storage_node_spec store source
  have safe : TermStoreWF scope := by
    cases fresh with
    | none => rw [show scope = s.t.scope from wf]; exact store
    | some _ => exact wf.1
  exact ⟨call, safe, names, decls⟩

private theorem replay_term_bv {a b : U8} (same : a.bv = b.bv) : a = b :=
  congrArg UScalar.mk same

private abbrev ReplayTermArgs :=
  Slice parse.artifact.InstalledRows × Slice U32 × Slice Usize × parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Rows × alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs × Usize × Usize

private abbrev ReplayTermStop :=
  core.result.Result ((alloc.vec.Vec parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)

private abbrev ReplayTermOutput :=
  (ReplayTermStop × parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows) ⊕
    ((alloc.vec.Vec parse.artifact.arena.Needs) × parse.artifact.arena.Needs × parse.Input ×
      parse.artifact.wire.Reader × parse.artifact.arena.Rows)

private abbrev ReplayTermMBody (α : Type) :=
  MBody pureSignature Unit (fun _ => ReplayTermArgs) (fun _ => ReplayTermOutput) α

private abbrev ReplayTermDecode :=
  (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Needs × parse.artifact.arena.Needs × Bool ×
    expr_ast.Node) ⊕ (ReplayTermStop × parse.Input × parse.artifact.wire.Reader)

private abbrev ReplayTermDecodeStop := ReplayTermStop × parse.Input × parse.artifact.wire.Reader

private abbrev ReplayTermIntermediate :=
  ReplayTermDecodeStop ⊕ (parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
    parse.artifact.arena.Needs × Bool × expr_ast.Node)

private noncomputable def replayTermDecoder (p : ReplayTermArgs)
    (a : core.result.Result U8 (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader)
    (a_1 : U8) (a_2 : parse.artifact.arena.Needs) : ReplayTermMBody ReplayTermDecode :=
  let source (tag : U8) : Result ReplayTermDecode :=
    Layered.Check.ModuleCodec.readTermFields p.1 p.2.1 p.2.2.1 p.2.2.2.1 a.2 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 a_2 tag
  if h : a_1.bv = 0#8 then
    MBody.lift (Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 0#u8) h)
  else if h : a_1.bv = 1#8 then
    MBody.lift (Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 1#u8) h)
  else if a_1.bv = 2#8 then
      (MBody.lift a.2.row).bind fun a =>
        (core.result.Result.casesOn (motive := fun _ => ReplayTermMBody ReplayTermIntermediate) a.1
              (fun a_3 =>
                (MBody.lift
                      (parse.artifact.arena.resolve a_3 p.2.2.2.2.2.1 p.1
                        parse.artifact.arena.Table.Declarations)).bind
                  fun a_4 =>
                  (core.result.Result.casesOn (motive := fun _ => ReplayTermMBody ReplayTermIntermediate) a_4
                        (fun a_5 =>
                          ((if a_3.slot = parse.artifact.wire.SELF_SLOT then
                                MBody.lift do
                                  let i1 ← lift (UScalar.cast UScalarTy.Usize a_3.index)
                                  let i2 ← p.2.1.index_usize i1
                                  let i3 ← lift (UScalar.cast UScalarTy.Usize a_3.index)
                                  let arity ← p.2.2.1.index_usize i3
                                  Result.ok
                                      (Sum.inl
                                        (p.2.2.2.1, a.2,
                                          { block := i2, nat := a_2.nat,
                                            string := a_2.string },
                                          arity))
                              else
                                (MBody.ofBody
                                      (Twin.Body.Kernel.env.Environment.get p.2.2.2.1.env
                                        a_5)).bind
                                  fun a_6 =>
                                  MBody.lift
                                    (match a_6 with
                                    | core.result.Result.Ok val3 =>
                                      let arity := val3.params.len;
                                      Result.ok (Sum.inl (p.2.2.2.1, a.2, a_2, arity))
                                    | core.result.Result.Err e =>
                                      Result.ok
                                        (Sum.inr
                                          (core.result.Result.Err e, p.2.2.2.1, a.2)))) :
                                ReplayTermMBody ((parse.Input × parse.artifact.wire.Reader ×
                                  parse.artifact.arena.Needs × Usize) ⊕ ReplayTermDecodeStop)).bind
                            fun a =>
                            MBody.lift do
                              let s5 : ReplayTermIntermediate ←
                                match a with
                                  | Sum.inl t =>
                                    let (input1, reader3, required1, arity) := t
                                    do
                                    let (r3, reader4) ←
                                      parse.artifact.arena.read_arguments reader3
                                          p.2.2.2.2.2.1 p.1 arity
                                    match r3 with
                                      | core.result.Result.Ok val3 =>
                                        let (levels, parameters) := val3
                                        let s6 := levels.deref;
                                        do
                                        let ua ← term.universe_args s6
                                        Result.ok
                                            (Sum.inr
                                              (input1, reader4, p.2.2.2.2.2.2.2.1, required1, parameters,
                                                expr_ast.Node.Const a_5 ua))
                                      | core.result.Result.Err e =>
                                        Result.ok
                                          (Sum.inl
                                            (core.result.Result.Err e, input1, reader4))
                                  | Sum.inr t => Result.ok (Sum.inl t)
                              match s5 with
                                | Sum.inl val => Result.ok s5
                                | Sum.inr val => Result.ok s5)
                        fun a_5 =>
                        MBody.lift
                          (Result.ok (Sum.inl (core.result.Result.Err a_5, p.2.2.2.1, a.2)))).bind
                    fun a =>
                    MBody.lift
                      (match a with
                      | Sum.inl val => Result.ok a
                      | Sum.inr val => Result.ok a))
              fun a_3 =>
              MBody.lift
                (Result.ok (Sum.inl (core.result.Result.Err a_3, p.2.2.2.1, a.2)))).bind
          fun a =>
          MBody.lift
            (match a with
            | Sum.inl t => Result.ok (Sum.inr t)
            | Sum.inr t => Result.ok (Sum.inl t))
  else
    MBody.lift
      (if h : a_1.bv = 6#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 6#u8) h
       else if h : a_1.bv = 7#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 7#u8) h
       else if h : a_1.bv = 8#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 8#u8) h
       else if h : a_1.bv = 9#8 then Eq.ndrec_symm (motive := fun _ => Result ReplayTermDecode) (source 9#u8) h
       else Layered.Check.ModuleCodec.readTermBinary p.1 p.2.2.2.1 a.2 p.2.2.2.2.2.1
         p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 a_2 a_1)

private theorem replay_term_decoder_src {owner : Option InputId} {p : ReplayTermArgs}
    {a : core.result.Result U8 (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader}
    {code : U8} {required : parse.artifact.arena.Needs} {q rest : Cursor pureSignature} {out : ReplayTermDecode}
    {calls : Unit → ReplayTermArgs → Core pureSignature ReplayTermOutput}
    (phys : TermsBackingOK p.2.2.2.1) (legal : AllReplies (LegalReply pureClosures owner) q)
    (decodeRun : (replayTermDecoder p a code required).evalWith calls (replayTermDecoder p a code required).entry
      q = Result.ok (out, rest)) :
    Layered.Check.ModuleCodec.readTermFields p.1 p.2.1 p.2.2.1 p.2.2.2.1 a.2 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 required code = Result.ok out := by
  unfold replayTermDecoder at decodeRun
  unfold Layered.Check.ModuleCodec.readTermFields
  split
  all_goals try exact (MBody.evalWith_lift_ok decodeRun).1
  · unfold Layered.Check.ModuleCodec.readTermConstant
    obtain ⟨⟨readRow, tail⟩, atRow, decodeRun⟩ := bind_lift_ok decodeRun
    rw [atRow, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨decoded, _, branchRun, finish⟩ := MBody.evalWith_bind_ok decodeRun
    refine Layered.Check.bind_ok_of (a := decoded) ?_ (MBody.evalWith_lift_ok finish).1
    cases readRow with
    | Err err => exact (MBody.evalWith_lift_ok branchRun).1
    | Ok key =>
      obtain ⟨resolved, atResolved, branchRun⟩ := bind_lift_ok branchRun
      refine Layered.Check.bind_ok_of atResolved ?_
      obtain ⟨resolvedNode, _, keyRun, finish⟩ := MBody.evalWith_bind_ok branchRun
      refine Layered.Check.bind_ok_of (a := resolvedNode) ?_ (MBody.evalWith_lift_ok finish).1
      cases resolved with
      | Err err => exact (MBody.evalWith_lift_ok keyRun).1
      | Ok handle =>
        obtain ⟨target, _, targetRun, buildRun⟩ := MBody.evalWith_bind_ok keyRun
        refine Layered.Check.bind_ok_of (a := target) ?_ (MBody.evalWith_lift_ok buildRun).1
        by_cases same : key.slot = parse.artifact.wire.SELF_SLOT
        · rw [ite_eq_left same]
          exact (MBody.evalWith_lift_ok ((evalWith_dite_pos same).symm.trans targetRun)).1
        · rw [ite_eq_right same]
          replace targetRun := (evalWith_dite_neg same).symm.trans targetRun
          obtain ⟨decl, _, readDecl, finish⟩ := bind_body_ok targetRun
          exact Layered.Check.bind_ok_of
            (env.Environment.get_src phys.2.2 phys.2.1 legal readDecl)
            (MBody.evalWith_lift_ok finish).1
  · have n0 : code.bv ≠ 0#8 := fun h => (by assumption : code ≠ 0#u8) (replay_term_bv h)
    have n1 : code.bv ≠ 1#8 := fun h => (by assumption : code ≠ 1#u8) (replay_term_bv h)
    have n2 : code.bv ≠ 2#8 := fun h => (by assumption : code ≠ 2#u8) (replay_term_bv h)
    have n6 : code.bv ≠ 6#8 := fun h => (by assumption : code ≠ 6#u8) (replay_term_bv h)
    have n7 : code.bv ≠ 7#8 := fun h => (by assumption : code ≠ 7#u8) (replay_term_bv h)
    have n8 : code.bv ≠ 8#8 := fun h => (by assumption : code ≠ 8#u8) (replay_term_bv h)
    have n9 : code.bv ≠ 9#8 := fun h => (by assumption : code ≠ 9#u8) (replay_term_bv h)
    replace decodeRun := (evalWith_dite_neg n0).symm.trans decodeRun
    replace decodeRun := (evalWith_dite_neg n1).symm.trans decodeRun
    replace decodeRun := (evalWith_dite_neg n2).symm.trans decodeRun
    simpa only [n6, n7, n8, n9, ↓reduceDIte] using (MBody.evalWith_lift_ok decodeRun).1

private abbrev ReplayTermNext :=
  parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows × alloc.vec.Vec parse.artifact.arena.Needs ×
    parse.artifact.arena.Needs × Usize × Usize

private abbrev ReplayTermWriteStep := ReplayTermDecodeStop ⊕ ReplayTermNext

private noncomputable def replayWriteTermOutcome (p : ReplayTermArgs)
    (value : parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
      parse.artifact.arena.Needs × Bool × expr_ast.Node)
    (out : Option U32 × scope_backend.Storage) : Result ReplayTermWriteStep := do
  let (key, scope) := out
  let status ← core.option.Option.ok_or key (toStr "invalid kernel artifact term")
  match status with
  | .Ok key =>
    let terms ← p.2.2.2.2.2.1.terms.push key
    let needs ← p.2.2.2.2.2.2.1.push value.2.2.2.1
    let next ← lift (p.2.2.2.2.2.2.2.2.2.wrapping_add 1#usize)
    Result.ok (.inr ({ value.1 with t := { value.1.t with scope } }, value.2.1,
      { p.2.2.2.2.2.1 with terms }, needs, value.2.2.1, p.2.2.2.2.2.2.2.2.1, next))
  | .Err err =>
    let err ← error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» err
    Result.ok (.inl (.Err err, { value.1 with t := { value.1.t with scope } }, value.2.1))

private noncomputable def replayTermWriter (p : ReplayTermArgs) (decoded : ReplayTermDecode) :
    ReplayTermMBody ReplayTermWriteStep :=
  match decoded with
  | .inl value =>
    (MBody.ofBody (Twin.Body.Kernel.scope_backend.Storage.construct_artifact
      value.1.t.scope value.2.2.2.2.2 value.2.2.2.2.1)).bind fun out =>
      MBody.lift (replayWriteTermOutcome p value out)
  | .inr stopped => MBody.lift (Result.ok (.inl stopped))

private noncomputable def replayTermMember (p : ReplayTermArgs) : ReplayTermMBody ReplayTermOutput :=
  if p.2.2.2.2.2.2.2.2.2 < p.2.2.2.2.2.2.2.2.1 then
    (MBody.lift p.2.2.2.2.1.byte).bind fun first =>
      (core.result.Result.casesOn (motive := fun _ => ReplayTermMBody ReplayTermWriteStep) first.1
        (fun tag =>
          (MBody.lift parse.artifact.arena.Needs.Insts.CoreDefaultDefault.default).bind fun required =>
            (replayTermDecoder p first tag required).bind fun decoded =>
              (replayTermWriter p decoded).bind fun written =>
                MBody.lift (match written with
                  | .inl _ => Result.ok written
                  | .inr _ => Result.ok written))
        (fun err => MBody.lift (Result.ok (.inl (.Err err, p.2.2.2.1, first.2))))).bind fun written =>
        Sum.casesOn written
          (fun stopped => MBody.lift (let (status, input, tail) := stopped
            Result.ok (.inl (status, input, tail, p.2.2.2.2.2.1))))
          (fun next => MBody.call ()
            (p.1, p.2.1, p.2.2.1, next.1, next.2.1, next.2.2.1, next.2.2.2.1,
              next.2.2.2.2.1, next.2.2.2.2.2.1, next.2.2.2.2.2.2))

  else
    MBody.lift (Result.ok (.inr (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.1,
      p.2.2.2.2.1, p.2.2.2.2.2.1)))

private theorem replay_term_member_eq (p : ReplayTermArgs) :
    Twin.Body.Kernel.parse.artifact.arena.read_terms_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2 =
    Body.mutual (Function.const Unit replayTermMember) () p := by
  obtain ⟨imports, blocks, arities, input, reader, rows, needs, literals, count, i⟩ := p
  rw [Twin.Body.Kernel.parse.artifact.arena.read_terms_loop.eq_body]
  congr 1
  funext member args
  unfold replayTermMember
  dsimp only [Function.const]
  by_cases next : args.2.2.2.2.2.2.2.2.2 < args.2.2.2.2.2.2.2.2.1
  · simp only [next, ↓reduceDIte, ↓reduceIte]
    congr 1
    funext read
    obtain ⟨status, afterTag⟩ := read
    cases status with
    | Ok tag =>
      dsimp! only
      congr 1
      congr 1
      funext required
      congr 1
      funext decoded
      cases decoded <;> rfl
    | Err error => rfl
  · simp only [next, ↓reduceDIte, ↓reduceIte]

-- The source match covers the nested decode and validation branches for every tag.
private theorem replay_terms_loop_src {owner : Option InputId}
    {imported : Slice parse.artifact.InstalledRows} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs} {literals : parse.artifact.arena.Needs}
    {count i : Usize} {q rest : Cursor pureSignature} {out} (phys : TermsBackingOK input)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (ran : (Twin.Body.Kernel.parse.artifact.arena.read_terms_loop
        imported blocks arities input reader rows needs literals count i).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_terms_loop
        imported blocks arities input reader rows needs literals count i).entry q = .ok (out, rest)) :
    parse.artifact.arena.read_terms_loop imported blocks arities input reader rows needs literals count i =
      .ok out := by
  rw [replay_term_member_eq (imported, blocks, arities, input, reader, rows, needs, literals, count, i)] at ran
  refine (Body.mutual_spec (spec := fun _ (a : _ × _ × _ × _ × _ × _ × _ × _ × _ × _) q result rest =>
    (∃ used, q = used ++ rest) ∧
    (TermsBackingOK a.2.2.2.1 → AllReplies (LegalReply pureClosures owner) q →
      parse.artifact.arena.read_terms_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1
        a.2.2.2.2.2.2.2.2.2 = .ok result)) _
    ?_ () (imported, blocks, arities, input, reader, rows, needs, literals, count, i) q out rest ran).2 phys legal
  intro _ args calls ih start result stop run
  have pre := fun c a q value rest call => (ih c a q value rest call).1
  refine ⟨member_prefix pre _ _ run, ?_⟩
  intro phys legal
  obtain ⟨imported, blocks, arities, s, reader, rows, needs, literals, count, i⟩ := args
  clear ran
  rw [parse.artifact.arena.read_terms_loop.eq_1]
  unfold replayTermMember at run
  dsimp only at run ⊢
  by_cases more : i < count
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [more, ↓reduceIte]
    obtain ⟨⟨read, afterTag⟩, tag, run⟩ := bind_lift_ok run
    refine Layered.Check.bind_ok_of tag ?_
    obtain ⟨step, mid, stepRun, tailRun⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix pre _ _ stepRun
    have legalTail := allReplies_suffix (split ▸ legal)
    refine Layered.Check.bind_ok_step (a := step) (P := fun value => ∀ next, value = .inr next → TermsBackingOK next.1) ?_ ?_
    · cases read with
      | Err error =>
        have atStep := (MBody.evalWith_lift_ok stepRun).1
        exact ⟨atStep, fun _ next => by
          cases Result.ok_injective (atStep.trans (congrArg Result.ok next))⟩
      | Ok code =>
        obtain ⟨required, defaults, stepRun⟩ := bind_lift_ok stepRun
        dsimp only
        rw [defaults, bind_ok]
        obtain ⟨node, qNode, decodeRun, writeRun⟩ := MBody.evalWith_bind_ok stepRun
        obtain ⟨written, _, writeRun, normalized⟩ := MBody.evalWith_bind_ok writeRun
        obtain ⟨_, split⟩ := member_prefix pre _ _ decodeRun
        have legalWrite := allReplies_suffix (split ▸ legal)
        refine Layered.Check.bind_ok_path (a := node) (b := step)
          (Q := fun value => ∀ next, value = .inr next → TermsBackingOK next.1)
          (P := fun value => ∀ next, value = .inl next → next.1 = s) ?_ ?_
        · have source := replay_term_decoder_src phys legal decodeRun
          refine ⟨source, ?_⟩
          intro next selected
          cases selected
          exact (Layered.Check.ModuleCodec.read_term_fields tag source).1
        · intro unchanged
          have normalizedAt := (MBody.evalWith_lift_ok normalized).1
          refine Layered.Check.bind_ok_path (a := written) (b := step)
            (Q := fun value => ∀ next, value = .inr next → TermsBackingOK next.1)
            (P := fun value => ∀ next, value = .inr next → TermsBackingOK next.1) ?_ ?_
          · unfold replayTermWriter at writeRun
            cases node with
            | inr declined =>
              have atWritten := (MBody.evalWith_lift_ok writeRun).1
              exact ⟨atWritten, fun _ next => by
                cases Result.ok_injective (atWritten.trans (congrArg Result.ok next))⟩
            | inl built =>
              have same := unchanged _ rfl
              clear unchanged
              obtain ⟨src, rd, literal, required, leaf, node⟩ := built
              dsimp only at same
              subst src
              obtain ⟨⟨found, scope⟩, _, call, writeRun⟩ := bind_body_ok writeRun
              obtain ⟨write, nextPhys⟩ := replay_construct_artifact_src phys legalWrite call
              have returned := (MBody.evalWith_lift_ok writeRun).1
              unfold replayWriteTermOutcome at returned
              refine ⟨Layered.Check.bind_ok_of write returned, ?_⟩
              intro next isNext
              have reached := returned.trans (congrArg Result.ok isNext)
              obtain ⟨status, _, reached⟩ := bind_eq_ok reached
              cases status with
              | Err err =>
                obtain ⟨_, _, reached⟩ := bind_eq_ok reached
                cases Result.ok_injective reached
              | Ok key =>
                iterate 3 obtain ⟨_, _, reached⟩ := bind_eq_ok reached
                cases Sum.inr.inj (Result.ok_injective reached)
                exact nextPhys
          · intro keep
            have same : written = step := by
              cases written <;> exact Result.ok_injective normalizedAt
            exact ⟨normalizedAt, fun next h => keep _ (same.trans h)⟩
    · intro keep
      cases step with
      | inl refusal => exact (MBody.evalWith_lift_ok tailRun).1
      | inr next => exact (ih () _ _ _ _ (MBody.evalWith_call_ok tailRun)).2 (keep _ rfl) legalTail
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [more, ↓reduceIte]
    exact (MBody.evalWith_lift_ok run).1


/-- A returning legal-reply Twin run of `parse.artifact.arena.read_terms_loop` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_terms_loop_src
    {imported : Slice parse.artifact.InstalledRows} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs} {literals : parse.artifact.arena.Needs}
    {count i : Usize} {own : Option InputId} {q rest : Cursor pureSignature}
    {res : (core.result.Result (alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs)
          (error_ast.Error error.Diagnostic) ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows) ⊕
      (alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs ×
        parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows)}
    (hscope : TermStoreWF input.t.scope)
    (hnames : ArenaWF input.env.names)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_terms_loop
        imported blocks arities input reader rows needs literals count i).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_terms_loop
        imported blocks arities input reader rows needs literals count i).entry q = .ok (res, rest)) :
    parse.artifact.arena.read_terms_loop
      imported blocks arities input reader rows needs literals count i = .ok res :=
  replay_terms_loop_src ⟨hscope, hnames, hdecls⟩ hq hrun

/-- A returning legal-reply Twin run of `parse.artifact.arena.read_terms` agrees with
the extracted source equation. -/
theorem parse.artifact.arena.read_terms_src
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {imported : Slice parse.artifact.InstalledRows} {rows : parse.artifact.arena.Rows}
    {blocks : Slice U32} {arities : Slice Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs)
        (error_ast.Error error.Diagnostic) ×
      parse.Input × parse.artifact.wire.Reader × parse.artifact.arena.Rows}
    (hscope : TermStoreWF input.t.scope)
    (hnames : ArenaWF input.env.names)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.read_terms
        input reader imported rows blocks arities).eval
      (Twin.Body.Kernel.parse.artifact.arena.read_terms
        input reader imported rows blocks arities).entry q = .ok (res, rest)) :
    parse.artifact.arena.read_terms input reader imported rows blocks arities = .ok res := by
  rw [Twin.Body.Kernel.parse.artifact.arena.read_terms.eq_body] at hrun
  unfold parse.artifact.arena.read_terms
  obtain ⟨literals, defaultAt, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨⟨amount, _⟩, countAt, hrun⟩ := body_bind_lift_ok hrun
  refine Layered.Check.bind_ok_of defaultAt (Layered.Check.bind_ok_of countAt ?_)
  cases amount with
  | Err _ => exact (body_lift_ok hrun).1
  | Ok count =>
    obtain ⟨_, _, loop, hrun⟩ := body_bind_ok hrun
    exact Layered.Check.bind_ok_of
      (parse.artifact.arena.read_terms_loop_src hscope hnames hdecls hq loop)
      (body_lift_ok hrun).1

end Leap.Host.Transfer
