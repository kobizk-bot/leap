module

public import LeapRefinement.Transfer.Twin.NbeEngineExtra
public import LeapRefinement.Transfer.Twin.NbeStringSchema
public import LeapRefinement.Transfer.Twin.NbeStringSchemaClosures
public import LeapRefinement.Host.Twin.Bodies.L001_2
public import LeapRefinement.Host.Twin.Bodies.L001_3
public import LeapRefinement.Host.Twin.Bodies.L002_2
public import LeapRefinement.Host.Twin.Bodies.L004_3
public import LeapRefinement.Host.Twin.Bodies.L004_4
public import LeapRefinement.Host.Twin.Bodies.L005_3
public import LeapRefinement.Host.Twin.Bodies.L005_4
public import LeapRefinement.Host.Twin.Bodies.L007_3
public import LeapRefinement.Host.Twin.Bodies.L008_1
public import LeapRefinement.Host.Twin.Bodies.L008_2
public import LeapRefinement.Host.Twin.Bodies.L009_0
public import LeapRefinement.Host.Twin.Bodies.L009_1
public import LeapRefinement.Host.Twin.Bodies.L010_0
public import LeapRefinement.Host.Twin.Bodies.L010_1
public import LeapRefinement.Host.Twin.Bodies.L011_0
public import LeapRefinement.Host.Twin.Bodies.L013_0
public import LeapRefinement.Host.Twin.Bodies.L014_0
public import LeapRefinement.Host.Twin.Bodies.L003_1
import LeapRefinement.Transfer.Twin.StringSchemaM4

/-! Pure-run transfers for `nbe.Engine.impl.string_expansion_supported` and `nbe.Engine.string_type`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)

namespace Leap.Host.Transfer

private theorem ite_true_eq {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_false_eq {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

/-- 14a. `nbe.Engine.impl.string_expansion_supported_src` -/
theorem nbe.Engine.impl.string_expansion_supported_src {self : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hp : ArenaWF self.t.scope.packed) (he : ArenaWF self.t.scope.extra)
    (ha : ArenaWF self.t.scope.level_args) (hl : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported self).entry q = ok (r, rest)) :
    nbe.Engine.impl.string_expansion_supported self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported.eq_body] at h
  unfold nbe.Engine.impl.string_expansion_supported
  cases hses : self.string_expansion_supported with
  | some val =>
    rw [hses] at h
    exact (body_lift_ok h).1
  | none =>
    rw [hses] at h
    dsimp only at h ⊢
    obtain ⟨sup, mid, hsup, h⟩ := body_bind_ok h
    have hsup' := nbe.string_schema.supported_src hp he ha hl hfmD hq hsup
    rw [hsup', bind_ok]
    exact (body_lift_ok h).1

private theorem string_expansion_supported_env {self self1 : nbe.Engine} {b : Bool}
    (h : nbe.Engine.impl.string_expansion_supported self = ok (b, self1)) :
    self1.env = self.env := by
  unfold nbe.Engine.impl.string_expansion_supported at h
  cases hses : self.string_expansion_supported with
  | some val =>
    rw [hses] at h
    cases Result.ok_injective h
    rfl
  | none =>
    rw [hses] at h
    obtain ⟨sup, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- 14b. `nbe.Engine.string_type_src` -/
theorem nbe.Engine.string_type_src {self : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF self.env.names)
    (hp : ArenaWF self.t.scope.packed) (he : ArenaWF self.t.scope.extra)
    (ha : ArenaWF self.t.scope.level_args) (hl : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type self).entry q = ok (r, rest)) :
    nbe.Engine.string_type self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type.eq_body] at h
  unfold nbe.Engine.string_type
  obtain ⟨⟨b, self1⟩, mid0, hses, h⟩ := body_bind_ok h
  have hses' := nbe.Engine.impl.string_expansion_supported_src hfmD hp he ha hl hq hses
  have haenv : self1.env = self.env := string_expansion_supported_env hses'
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hses
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  refine (congrArg (fun x => Aeneas.Std.bind x _) hses').trans ?_; rw [bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  cases b with
  | true =>
    replace h := (body_dite_pos (rfl : true = true)).symm.trans h
    refine (ite_true_eq _ _).trans ?_
    obtain ⟨⟨kr, self2⟩, mid1, hk, h⟩ := body_bind_ok h
    have hk' := nbe.Engine.impl.known_src (haenv ▸ hfmD) (haenv ▸ hfmN) (haenv ▸ hnames) hq0 hk
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hk
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    rw [hk', bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
    cases kr with
    | Err e => exact (body_lift_ok h).1
    | Ok val =>
      dsimp only at h ⊢
      have hkenv : self2.env = self1.env := engine_impl_known_env hk'
      obtain ⟨s, hs, h⟩ := body_bind_lift_ok h; rw [hs, bind_ok]
      obtain ⟨⟨v, self3⟩, mid2, hnm, h⟩ := body_bind_ok h
      have hnm' := nbe.Engine.named_src (hkenv ▸ haenv ▸ hfmD) (hkenv ▸ haenv ▸ hnames) hq1 hnm
      rw [hnm', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
      exact (body_lift_ok h).1
  | false =>
    replace h := (body_dite_neg (by decide : ¬ (false = true))).symm.trans h
    refine (ite_false_eq _ _).trans ?_
    exact (body_lift_ok h).1

/-- Replay opaque-projection receiver lookup through `check_proj_opaque`. -/
theorem nbe.Engine.check_proj_opaque_src {self : nbe.Engine} {v : nbe.V}
    (declsOK : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (namesWF : ArenaWF self.env.names)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque self v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque self v).entry q = ok (r, rest)) :
    nbe.Engine.check_proj_opaque self v = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque.eq_body] at h
  unfold nbe.Engine.check_proj_opaque
  obtain ⟨v1, hv1, h⟩ := body_bind_lift_ok h
  obtain ⟨v2, hv2, h⟩ := body_bind_lift_ok h
  nth_rw 1 [hv1]; rw [bind_ok, hv2, bind_ok]
  cases v2 <;> try exact (body_lift_ok h).1
  case Neutral hd _ =>
    cases hd <;> try exact (body_lift_ok h).1
    case Proj _ _ s =>
      dsimp only
      obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
      obtain ⟨v3, hv3, h⟩ := body_bind_lift_ok h
      obtain ⟨v4, hv4, h⟩ := body_bind_lift_ok h
      rw [hs1, bind_ok, hv3, bind_ok, hv4, bind_ok]
      cases v4 <;> try exact (body_lift_ok h).1
      case Neutral h1 _ =>
        cases h1 <;> try exact (body_lift_ok h).1
        case Const c _ cls =>
          cases cls <;> try exact (body_lift_ok h).1
          case Opaque =>
            dsimp only
            obtain ⟨⟨rd, self1⟩, _, hdec, h⟩ := body_bind_ok h
            have hdec' := nbe.Engine.decl_src declsOK namesWF hq hdec
            rw [hdec', bind_ok]
            cases rd <;> exact (body_lift_ok h).1

private def sameOpaqueRhs (en0 : nbe.Engine) (x y : nbe.V)
    (recCall : nbe.V → nbe.V → Result (Bool × nbe.Engine)) (v6 v8 : nbe.Val) :
    Result (Bool × nbe.Engine) :=
  match v6 with
  | nbe.Val.Neutral hdx i6 =>
    match v8 with
    | nbe.Val.Neutral hdy i7 =>
      match hdx with
      | nbe.Head.Proj nx ix sx =>
        match i6 with
        | 0#uscalar =>
          match hdy with
          | nbe.Head.Proj ny iy sy =>
            match i7 with
            | 0#uscalar =>
              if nx = ny then if ix = iy then recCall sx sy else ok (false, en0)
              else ok (false, en0)
            | _ => ok (false, en0)
          | _ => ok (false, en0)
        | _ => ok (false, en0)
      | nbe.Head.Const _ _ cx =>
        match i6 with
        | 0#uscalar =>
          match hdy with
          | nbe.Head.Const _ _ cy =>
            match i7 with
            | 0#uscalar =>
              match cx with
              | nbe.Class.Opaque =>
                match cy with
                | nbe.Class.Opaque => nbe.Engine.same_head en0 x y
                | _ => ok (false, en0)
              | _ => ok (false, en0)
            | _ => ok (false, en0)
          | _ => ok (false, en0)
        | _ => ok (false, en0)
      | _ => ok (false, en0)
    | _ => ok (false, en0)
  | _ => ok (false, en0)

private theorem same_opaque_atom_body_src
    {In : Unit → Type}
    {en0 : nbe.Engine} {v6 v8 : nbe.Val} {x y : nbe.V}
    {recCall : nbe.V → nbe.V → Result (Bool × nbe.Engine)}
    {cc : ∀ i : Unit, In i → Core pureSignature (Bool × nbe.Engine)}
    {mkArg : nbe.V → nbe.V → In ()}
    {own : Option InputId} {start finish : Cursor pureSignature} {out : Bool × nbe.Engine}
    (wf : ArenaWF en0.s.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) start)
    (hrec : ∀ sx sy, cc () (mkArg sx sy) start = ok (out, finish) →
      recCall sx sy = ok out)
    (run :
      let m : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine) :=
        let retF : MBody pureSignature Unit In (fun _ => Bool × nbe.Engine) (Bool × nbe.Engine) :=
          MBody.lift (ok (false, en0))
        nbe.Val.rec
          (fun hdx i6 =>
            nbe.Val.rec
              (fun hdy i7 =>
                nbe.Head.rec
                  (fun _ _ => retF) (fun _ => retF) (fun _ _ => retF)
                  (fun nx ix sx =>
                    if _ : i6.bv = 0#32 then
                      nbe.Head.rec
                        (fun _ _ => retF) (fun _ => retF) (fun _ _ => retF)
                        (fun ny iy sy =>
                          if _ : i7.bv = 0#32 then
                            if _ : nx = ny then
                              if _ : ix = iy then MBody.call () (mkArg sx sy)
                              else retF
                            else retF
                          else retF)
                        (fun _ => retF) (fun _ _ _ => retF) hdy
                    else retF)
                  (fun _ => retF)
                  (fun _ _ cx =>
                    if _ : i6.bv = 0#32 then
                      nbe.Head.rec
                        (fun _ _ => retF) (fun _ => retF) (fun _ _ => retF) (fun _ _ _ => retF) (fun _ => retF)
                        (fun _ _ cy =>
                          if _ : i7.bv = 0#32 then
                            nbe.Class.rec retF retF retF retF retF retF retF
                              (nbe.Class.rec retF retF retF retF retF retF retF
                                (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_head en0 x y)) cy) cx
                          else retF) hdy
                    else retF) hdx)
              (fun _ _ _ => retF) (fun _ _ _ => retF) (fun _ _ _ => retF)
              (fun _ => retF) (fun _ => retF) (fun _ => retF) retF v8)
          (fun _ _ _ => retF) (fun _ _ _ => retF) (fun _ _ _ => retF)
          (fun _ => retF) (fun _ => retF) (fun _ => retF) retF v6
      m.evalWith cc m.entry start = ok (out, finish)) :
    sameOpaqueRhs en0 x y recCall v6 v8 = ok out := by
  unfold sameOpaqueRhs
  cases v6 with
  | Neutral hdx i6 =>
    cases v8 with
    | Neutral hdy i7 =>
      cases hdx with
      | Proj nx ix sx =>
        dsimp only at run ⊢
        cases i6 with | mk bv6 =>
        by_cases h6 : bv6 = 0#32
        · subst h6
          replace run := (evalWith_dite_pos (rfl : (0#32 : BitVec 32) = 0#32)).symm.trans run
          cases hdy with
          | Proj ny iy sy =>
            dsimp only at run ⊢
            cases i7 with | mk bv7 =>
            by_cases h7 : bv7 = 0#32
            · subst h7
              replace run := (evalWith_dite_pos (rfl : (0#32 : BitVec 32) = 0#32)).symm.trans run
              by_cases hne : nx = ny
              · rw [ite_eq_left hne]
                replace run := (evalWith_dite_pos hne).symm.trans run
                by_cases hie : ix = iy
                · rw [ite_eq_left hie]
                  exact hrec sx sy (MBody.evalWith_call_ok ((evalWith_dite_pos hie).symm.trans run))
                · rw [ite_eq_right hie]
                  exact (MBody.evalWith_lift_ok ((evalWith_dite_neg hie).symm.trans run)).1
              · rw [ite_eq_right hne]
                exact (MBody.evalWith_lift_ok ((evalWith_dite_neg hne).symm.trans run)).1
            · have hlift := (MBody.evalWith_lift_ok ((evalWith_dite_neg h7).symm.trans run)).1
              clear run
              split
              · split
                · next heq => exact absurd (congrArg UScalar.bv heq) h7
                · exact hlift
              · next hne => exact absurd rfl hne
          | _ => dsimp only at run ⊢; exact (MBody.evalWith_lift_ok run).1
        · have hlift := (MBody.evalWith_lift_ok ((evalWith_dite_neg h6).symm.trans run)).1
          clear run
          split
          · next heq => exact absurd (congrArg UScalar.bv heq) h6
          · exact hlift
      | Const _ _ cx =>
        dsimp only at run ⊢
        cases i6 with | mk bv6 =>
        by_cases h6 : bv6 = 0#32
        · subst h6
          replace run := (evalWith_dite_pos (rfl : (0#32 : BitVec 32) = 0#32)).symm.trans run
          cases hdy with
          | Const _ _ cy =>
            dsimp only at run ⊢
            cases i7 with | mk bv7 =>
            by_cases h7 : bv7 = 0#32
            · subst h7
              replace run := (evalWith_dite_pos (rfl : (0#32 : BitVec 32) = 0#32)).symm.trans run
              cases cx with
              | Opaque =>
                cases cy with
                | Opaque =>
                  exact nbe.Engine.same_head_src wf legal (MBody.evalWith_ofBody_ok run)
                | _ => exact (MBody.evalWith_lift_ok run).1
              | _ => exact (MBody.evalWith_lift_ok run).1
            · have hlift := (MBody.evalWith_lift_ok ((evalWith_dite_neg h7).symm.trans run)).1
              clear run
              split
              · split
                · next heq => exact absurd (congrArg UScalar.bv heq) h7
                · exact hlift
              · next hne => exact absurd rfl hne
          | _ => dsimp only at run ⊢; exact (MBody.evalWith_lift_ok run).1
        · have hlift := (MBody.evalWith_lift_ok ((evalWith_dite_neg h6).symm.trans run)).1
          clear run
          split
          · next heq => exact absurd (congrArg UScalar.bv heq) h6
          · exact hlift
      | _ => exact (MBody.evalWith_lift_ok run).1
    | _ => exact (MBody.evalWith_lift_ok run).1
  | _ => exact (MBody.evalWith_lift_ok run).1

/-- Replay `same_opaque_atom_loop` through its single-member mutual body. -/
theorem nbe.Engine.same_opaque_atom_loop_src
    {self : nbe.Engine} {t : term.Terms} {e : env.Environment} {c : synthetic.Context}
    {s : nbe.Store} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec (U32 × Option U32)}
    {v2 : alloc.vec.Vec (U32 × U32)} {t1 t2 : table.Table nbe.V}
    {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known}
    {c1 : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native}
    {o1 : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission}
    {b3 : Bool} {i4 : U32} {v4 : alloc.vec.Vec nbe.reduction.Evaluation} {i5 : Usize}
    {o2 : Option nbe.region.RegionFrame}
    {hm : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {hm1 : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {hm2 : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o3 : Option U32} {b4 : Bool} {o4 : Option nbe.Failure} {x y : nbe.V}
    (wf : ArenaWF s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2
      v3 i b k c1 o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2
      v3 i b k c1 o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y).entry q = ok (r, rest)) :
    nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3
      b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom_loop.eq_body] at h
  refine Body.mutual_spec (spec := fun _ (p : _ × _ × _ × _ × nbe.Store ×
      _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _ × _) start out _ =>
      let (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1, i1, i2, i3,
        b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, x, y) := p
      ArenaWF s.u.levels → AllReplies (LegalReply pureClosures own) start →
        nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b k c1 o b1 n o1 i1 i2 i3
          b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 x y = ok out)
    _ ?_ () (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1, i1, i2, i3,
      b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, x, y) q r rest h wf hq
  intro _ ⟨self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1, i1, i2, i3,
      b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, x, y⟩ callCore ih start out finish run wf legal
  rw [Kernel.nbe.Engine.same_opaque_atom_loop.eq_def]
  obtain ⟨b5, hb5, run⟩ := bind_lift_ok run
  rw [hb5, bind_ok]
  cases b5 with
  | true =>
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos (rfl : true = true)).symm.trans run)).1
  | false =>
    replace run := (evalWith_dite_neg (by decide : ¬ (false = true))).symm.trans run
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨vw1, hvw1, run1⟩ := bind_lift_ok run; clear run
    obtain ⟨v6, hv6, run2⟩ := bind_lift_ok run1; clear run1
    obtain ⟨vw2, hvw2, run3⟩ := bind_lift_ok run2; clear run2
    obtain ⟨v8, hv8, run⟩ := bind_lift_ok run3; clear run3
    nth_rw 1 [hvw1]; rw [bind_ok, hv6, bind_ok, hvw2, bind_ok, hv8, bind_ok]
    dsimp only at run
    exact same_opaque_atom_body_src (v6 := v6) (v8 := v8) (x := x) (y := y) (cc := callCore)
      (en0 := { self with
        t := t, env := e, context := c, s := s, params := v, locals := v1,
        local_binders := v2, local_infer := t1, local_eval := t2, local_values := v3, scope := i,
        unsafe_ := b, known := k, config := c1, string_expansion_supported := o, eager := b1,
        native := n, wanted := o1, d := i1, depth := i2, depth_limit := i3, budget := b2,
        admission := a, in_whnf := b3, first_trial_env := i4, trial_evals := v4, region_at := i5,
        region := o2, dropped_whnf_fps := hm, region_subst_keys := hm1, closures := hm2,
        probe := o3, aborted := b4, failure := o4 })
      (recCall := fun sx sy => nbe.Engine.same_opaque_atom_loop self t e c s v v1 v2 t1 t2 v3 i b
        k c1 o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5 o2 hm hm1 hm2 o3 b4 o4 sx sy)
      (mkArg := fun sx sy => (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, c1, o, b1, n, o1,
        i1, i2, i3, b2, a, b3, i4, v4, i5, o2, hm, hm1, hm2, o3, b4, o4, sx, sy))
      wf legal (fun sx sy hcall => ih () _ start out finish hcall wf legal) run

theorem nbe.Engine.same_opaque_atom_src {self : nbe.Engine} {x y : nbe.V}
    (wf : ArenaWF self.s.u.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom self x y).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom self x y).entry q = ok (r, rest)) :
    nbe.Engine.same_opaque_atom self x y = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom.eq_body] at h
  exact nbe.Engine.same_opaque_atom_loop_src wf hq h

end Leap.Host.Transfer
