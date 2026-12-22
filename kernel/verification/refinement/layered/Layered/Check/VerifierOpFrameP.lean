import Layered.Check.VerifierOpLoopsP
import Layered.Check.VerifierEngineP
import Layered.Check.VerifierLoopDecompP
import Layered.Check.ArcLaw

/-! Frames of the verifier's methods that run its loops, up to the operation check `op`, each from the
frames of the methods it calls. -/

set_option autoImplicit false
set_option maxErrors 2000

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check.VFP

begin_verifier_frameP bits_function_schemas 8 :
    ∀ {rows Δ} {self out : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
      VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).eval (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).entry q = Result.ok ((res, out), rest) →
      Live self function →
      Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out b function values res o q rest hv legal call h_function
  vstartP Twin.Body.Kernel.native.Verifier.bits_function_schemas.eq_body

split_verifier_frameP bits_function_schemas 8
split_verifier_frameP bits_function_schemas 8
split_verifier_frameP bits_function_schemas 8
split_verifier_frameP bits_function_schemas 8

theorem bits_function_schemas {rows Δ} {self out : native.Verifier} {b : native.Bits} {function : Std.U32} {values : Array Bool 4#usize} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).eval (Twin.Body.Kernel.native.Verifier.bits_function_schemas self b function values).entry q = Result.ok ((res, out), rest))
    (h_function : Live self function := by vlive) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP bits_function_schemas

theorem decides_bool {rows Δ} {self out : native.Verifier} {l : native.Logic} {eq : Std.U32} {dec_eq_bool : Std.U32} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides_bool self l eq dec_eq_bool).eval (Twin.Body.Kernel.native.Verifier.decides_bool self l eq dec_eq_bool).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.decides_bool.eq_body
  vrunP

begin_verifier_frameP dite_schemas 8 :
    ∀ {rows Δ} {self out : native.Verifier} {l : native.Logic} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature},
      VS rows Δ self → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.native.Verifier.dite_schemas self l).eval (Twin.Body.Kernel.native.Verifier.dite_schemas self l).entry q = Result.ok ((res, out), rest) →
      Step self out ∧ (res = some () → VS rows Δ out) =>
  intro rows Δ self out l res o q rest hv legal call
  vstartP Twin.Body.Kernel.native.Verifier.dite_schemas.eq_body

split_verifier_frameP dite_schemas 8
split_verifier_frameP dite_schemas 8
split_verifier_frameP dite_schemas 8
split_verifier_frameP dite_schemas 8

theorem dite_schemas {rows Δ} {self out : native.Verifier} {l : native.Logic} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.dite_schemas self l).eval (Twin.Body.Kernel.native.Verifier.dite_schemas self l).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  finish_verifier_frameP dite_schemas

theorem fix_common {rows Δ} {self out : native.Verifier} {c : native.Closure} {res : Option (native.Logic × native.Fuel × native.Fix)} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fix_common self c).eval (Twin.Body.Kernel.native.Verifier.fix_common self c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (∀ x, res = some x → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fix_common.eq_body
  vrunP

def bitwiseProofName (takesM : Bool) : Str :=
  if takesM then toStr "Nat.bitwise._unary._proof_1" else toStr "Nat.bitwise_rec_lemma"

/-- The closure lookup selects the two-argument `Nat.bitwise_rec_lemma` first and falls back to the
three-argument `Nat.bitwise._unary._proof_1` only when absent, returning the chosen handle and shape
once. When neither is in the closure, the verifier is unchanged and declines this operation. -/
theorem bitwiseProofGet (v : native.Verifier) (c : native.Closure)
    {o3 : Option U32}
    {s : Sum (native.Verifier × U32 × Bool) (Option Unit × native.Verifier)}
    (lookup : (match o3 with
      | none => do
        let o4 ← native.Closure.get c (toStr "Nat.bitwise._unary._proof_1")
        match o4 with
        | some id => Result.ok (Sum.inl (v, id, true))
        | none => Result.ok (Sum.inr (none, v))
      | some id => Result.ok (Sum.inl (v, id, false))) = Result.ok s)
    (hrec : native.Closure.get c (toStr "Nat.bitwise_rec_lemma") = Result.ok o3) :
    s = .inr (none, v) ∨
    (∃ id takesM, native.Closure.get c (bitwiseProofName takesM) = Result.ok (some id) ∧
      s = .inl (v, id, takesM)) := by
  cases o3 with
  | some id => exact .inr ⟨id, false, hrec, (Result.ok_injective lookup).symm⟩
  | none =>
    obtain ⟨o4, ho4, hret⟩ := bind_eq_ok lookup
    cases o4 with
    | none => exact .inl (Result.ok_injective hret).symm
    | some id => exact .inr ⟨id, true, ho4, (Result.ok_injective hret).symm⟩

theorem bitwise {rows Δ} {self out : native.Verifier} {op : Std.U32} {env1 : env.Environment} {c : native.Closure} {values : Array Bool 4#usize} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.bitwise self op env1 c values).eval (Twin.Body.Kernel.native.Verifier.bitwise self op env1 c values).entry q = Result.ok ((res, out), rest))
    (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  rw [Twin.Body.Kernel.native.Verifier.bitwise.eq_body] at call
  obtain ⟨⟨o0, w0⟩, q0, h0, call⟩ := body_bind_ok call
  obtain ⟨_, cut0⟩ := body_prefix _ _ h0
  have legal0 := allReplies_suffix (cut0 ▸ legal)
  obtain ⟨g0, hvs0⟩ := VFP.fix_common hv legal h0
  cases o0 with
  | none =>
    obtain ⟨h, _⟩ := body_lift_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨g0, fun hc => by cases hc⟩
  | some x0 =>
    have hv0 := hvs0 x0 rfl
    have he0 := h_env1.lift g0
    obtain ⟨o1, _, call⟩ := body_bind_lift_ok call; cases o1 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v1 =>
    obtain ⟨o2, _, call⟩ := body_bind_lift_ok call; cases o2 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v2 =>
    obtain ⟨o3, hrec, call⟩ := body_bind_lift_ok call
    obtain ⟨s, pick, call⟩ := body_bind_lift_ok call
    rcases bitwiseProofGet w0 c pick hrec with rfl | ⟨_, _, _, rfl⟩
    · obtain ⟨h, _⟩ := body_lift_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨g0, fun hc => by cases hc⟩
    obtain ⟨o4, _, call⟩ := body_bind_lift_ok call; cases o4 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v4 =>
    obtain ⟨o5, _, call⟩ := body_bind_lift_ok call; cases o5 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v5 =>
    obtain ⟨o6, _, call⟩ := body_bind_lift_ok call; cases o6 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v6 =>
    obtain ⟨o7, _, call⟩ := body_bind_lift_ok call; cases o7 with | none => obtain ⟨h, _⟩ := body_lift_ok call; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨g0, fun hc => by cases hc⟩ | some v7 =>
    obtain ⟨o8, q8, h8, call⟩ := body_bind_ok call
    obtain ⟨_, cut8⟩ := body_prefix _ _ h8
    have legal8 := allReplies_suffix (cut8 ▸ legal0)
    have hf8 := VFP.fix_functional_live hv0 he0 legal0 h8
    cases o8 with
    | none =>
      obtain ⟨h, _⟩ := body_lift_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨g0, fun hc => by cases hc⟩
    | some p8 =>
      rcases p8 with ⟨dOpt, b8⟩
      obtain ⟨hb8, hd8⟩ := hf8 (dOpt, b8) rfl
      cases dOpt with
      | none =>
        obtain ⟨h, _⟩ := body_lift_ok call
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨g0, fun hc => by cases hc⟩
      | some d8 =>
        have hliveD8 : Live w0 d8 := hd8 d8 rfl
        have hliveB8 : Live w0 b8 := hb8
        obtain ⟨⟨lamNode, t9⟩, q9, h9, call⟩ := body_bind_ok call
        obtain ⟨_, cut9⟩ := body_prefix _ _ h9
        have legal := allReplies_suffix (cut9 ▸ legal8)
        obtain ⟨g9, hv1, hlive9⟩ := VFP.lam_node hv0 legal8 h9 hliveD8 hliveB8
        have g1 := g0.trans g9
        have he1 := he0.lift g9
        obtain ⟨o10, q10, h10, call⟩ := body_bind_ok call
        obtain ⟨_, cut10⟩ := body_prefix _ _ h10
        have legal10 := allReplies_suffix (cut10 ▸ legal)
        have hlive10 := VFP.bitwise_function_live hv1 he1 legal h10
        have hv := hv1
        have g0 := g1
        have legal := legal10
        have h := call
        clear call hv0 hvs0 he0 legal0 legal8 hv1 g1 he1
        vrunP

theorem gcd {rows Δ} {self out : native.Verifier} {op : Std.U32} {env1 : env.Environment} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.gcd self op env1 c).eval (Twin.Body.Kernel.native.Verifier.gcd self op env1 c).entry q = Result.ok ((res, out), rest))
    (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.gcd.eq_body
  vrunP

theorem decides_le {rows Δ} {self out : native.Verifier} {l : native.Logic} {f : native.Fuel} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.decides_le self l f c).eval (Twin.Body.Kernel.native.Verifier.decides_le self l f c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.decides_le.eq_body
  vrunP

theorem fuel_recursion {rows Δ} {self out : native.Verifier} {c : native.Closure} {r : native.Recursion} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.fuel_recursion self c r).eval (Twin.Body.Kernel.native.Verifier.fuel_recursion self c r).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.fuel_recursion.eq_body
  vrunP

theorem modulo {rows Δ} {self out : native.Verifier} {op : Std.U32} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.modulo self op c).eval (Twin.Body.Kernel.native.Verifier.modulo self op c).entry q = Result.ok ((res, out), rest))
    :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.modulo.eq_body
  vrunP

theorem op {rows Δ} {self out : native.Verifier} {op : native.Op} {n : Std.U32} {env1 : env.Environment} {c : native.Closure} {res : Option Unit} {o : Option InputId} {q rest : Cursor pureSignature}
    (hv : VS rows Δ self) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q := by assumption)
    (call : (Twin.Body.Kernel.native.Verifier.op self op n env1 c).eval (Twin.Body.Kernel.native.Verifier.op self op n env1 c).entry q = Result.ok ((res, out), rest))
    (h_env1 : EnvAt rows env1 self := by assumption) :
    Step self out ∧ (res = some () → VS rows Δ out) := by
  vstartP Twin.Body.Kernel.native.Verifier.op.eq_body
  vrunP

end Layered.Check.VFP

namespace Layered.Check

/-- The verifier engine state built by `Twin.Body.Kernel.nbe.Engine.without_native`,
keeping the runtime budget and resolving spellings as in the caller, with all bodies available for verification. -/
theorem verifier_state_newP {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {hb : U64} {depth : U32} {en : nbe.Engine} {rows : U32 → Option env.Decl}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (inst : InstOK t) (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb depth).eval
      (Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb depth).entry q = Result.ok (en, rest)) :
    ∃ G Δ, VerifierState rows G Δ en ∧ Δ.params = [] ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ en.t = t ∧ en.env = ev ∧ en.context = { ctx with «opaque» := none } ∧ en.known = kn := by
  have source := engine_without_native_normalized_src envOK.nameMapFlat legal run
  obtain ⟨G, Δ, st, hp, hu, hpa, hdep, hctx0, het, heenv, hect, hkn⟩ :=
    verifier_state_new store levels inst
      (show EnvOK t ev { ctx with «opaque» := none } rows from { envOK with reservedNamed := envOK.reservedNamed })
      known resolutions source
  refine ⟨G, Δ, ⟨st.inv.with_budget en.budget, st.store, st.levels, st.inst, st.envOK, st.known,
    st.declMeta, st.noNodes, st.noLocals⟩, hp, hu, hpa, hdep, hctx0, het, heenv, hect, hkn⟩

/-- A returning terminal verifier check (`VerifyTailAny`, either verdict) preserves the entry
term store's cells, level values, packing, and free bounds after rewind. -/
theorem verifier_op_step_frameP {t out : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} {kn : nbe.Known} {n : U32} {op : native.Op}
    {closure : native.Closure} {verdict : Option Unit}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = .ok kn)
    (resolved : KnownResolutions ev ctx kn)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (tail : VerifyTailAny t ev ctx n op closure verdict out q rest) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
      TermArenasEq out.scope t.scope ∧ arenaVals out.u.levels = arenaVals t.u.levels ∧
      PackingKeep t out ∧ out.scope.free_bounds = t.scope.free_bounds := by
  obtain ⟨kn', nat, zero, succ, mark, blank, hb, en, one, built, boolean, checked, rewindTerms,
    afterKnown, beforeEngine, afterEngine, afterOne, afterBool, afterOp,
    hknRun, _, _, _, hcp, _, hdefRun, henRun, hsuccRun, hboolRun, hopRun, hparts, hrwRun⟩ := tail
  obtain ⟨_, cut0⟩ := body_prefix _ _ hknRun
  have legal1 := allReplies_suffix (cut0 ▸ legal)
  obtain ⟨_, cut1⟩ := body_prefix _ _ hdefRun
  have legal2 := allReplies_suffix (cut1 ▸ legal1)
  obtain ⟨_, cut2⟩ := body_prefix _ _ henRun
  have legal3 := allReplies_suffix (cut2 ▸ legal2)
  obtain ⟨_, cut3⟩ := body_prefix _ _ hsuccRun
  have legal4 := allReplies_suffix (cut3 ▸ legal3)
  obtain ⟨_, cut4⟩ := body_prefix _ _ hboolRun
  have legal5 := allReplies_suffix (cut4 ▸ legal4)
  obtain ⟨_, cut5⟩ := body_prefix _ _ hopRun
  have legal6 := allReplies_suffix (cut5 ▸ legal5)
  obtain ⟨G, Δ, st, -, -, -, -, -, het, heenv, -, -⟩ :=
    verifier_state_newP store levels inst envOK known resolved legal2 henRun
  obtain ⟨st1, ext1, -, -, -, hMap1, -⟩ := verifier_oneP st legal3 hsuccRun
  have hvs : VS rows Δ ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := ⟨G, st1⟩
  have henvAt : EnvAt rows ev ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ := by
    have h1 : EnvOK built en.env en.context rows := st1.envOK
    rw [heenv] at h1
    exact ⟨en.context, h1⟩
  obtain ⟨step, -⟩ := VFP.op hvs legal5 hopRun henvAt
  rw [het] at ext1 hMap1
  have ext : TermsPrivExt t checked.en.t := ext1.trans step.ext
  have hMap : checked.en.t.u.map.base.flat = t.u.map.base.flat :=
    (step.map arcGetMutLaw).trans hMap1
  obtain ⟨_, hpartsEq⟩ := hparts
  unfold nbe.Engine.into_parts at hpartsEq
  have hrewEq : rewindTerms = checked.en.t := (Prod.mk.inj (Result.ok_injective hpartsEq)).1.symm
  subst hrewEq
  exact verifier_rewind_frameP store levels inst hcp ext hMap legal6 hrwRun

end Layered.Check
