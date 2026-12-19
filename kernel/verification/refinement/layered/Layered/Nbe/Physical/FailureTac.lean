import Layered.Nbe.Physical.Failure
import Layered.Check.Unwind
import LeapRefinement.Host.Twin.Aliases
import LeapRefinement.Host.PureRun

/-!
# Closing refusal receipts

`receipt` closes a goal `FailureIn W G Δ en u`: a plain error carries no payload; otherwise it finds a receipt for
an engine in the context and carries it along engine posts (`FailureIn.post`), store/failure-preserving updates
(`FailureIn.of_rd_failure`), and diagnostic transformers (`binder_failure_failureIn`, `source_binder_failureIn`).
A receipt may also be the refusal clause of a callee, `∀ f', r = .Err f' → FailureIn …`, at the failure the callee
returned. A refusal the engine builds from a message, lookup error, or diagnostic error is a plain error (`.Error`),
which carries no payload.
-/

namespace Layered.Nbe.Physical

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Statement Leap.EndStatement
open Leap.Host.PureRun

/-! ### Plain errors -/

theorem FailureOK.of_error {G : Ghost} {Δ : Ctx} {R : Rd} {Nd : U32 → Prop} {f : nbe.Failure}
    (h : ∃ e, f = .Error e) : FailureOK G Δ R Nd f := by
  obtain ⟨e, rfl⟩ := h
  trivial

theorem failure_of_str {m : Str} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str m = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str
    nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

theorem failure_of_string {m : String} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromString m = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromString
    nbe.Failure.Insts.CoreConvertFromString.from at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

theorem failure_of_diag {d : error_ast.Error error.Diagnostic} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic d = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic
    nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at h
  exact ⟨d, (Result.ok_injective h).symm⟩

theorem failure_of_lookupErr {err : nbe.LookupErr} {f : nbe.Failure}
    (h : nbe.LookupErr.into_failure err = Result.ok f) :
    ∃ e, f = .Error e := by
  unfold nbe.LookupErr.into_failure at h
  cases err with
  | LooseBound => exact failure_of_str h
  | OutsidePruned => exact failure_of_str h

theorem EngineFailurePlain.of_failure_eq {en en' : nbe.Engine}
    (hf : en'.failure = en.failure) (h : EngineFailurePlain en) : EngineFailurePlain en' :=
  fun f hsome => h f (hf ▸ hsome)

theorem EngineFailurePlain.of_some {en : nbe.Engine} {f0 : nbe.Failure}
    (hf : en.failure = some f0) (hp : ∃ e, f0 = .Error e) : EngineFailurePlain en := by
  intro f hsome
  rw [hf] at hsome
  cases Option.some.inj hsome
  exact hp

theorem fail_str_plain {en en' : nbe.Engine} {msg : Str} {u : nbe.Fail}
    (h : nbe.Engine.fail_str en msg = Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, hf, rfl⟩ := fail_str_engine_eq h
  exact EngineFailurePlain.of_some rfl (failure_of_str hf)

theorem fail_lookup_plain {en en' : nbe.Engine} {err : nbe.LookupErr} {u : nbe.Fail}
    (h : nbe.Engine.fail_lookup en err = Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, hf, rfl⟩ := fail_lookup_engine_eq h
  exact EngineFailurePlain.of_some rfl (failure_of_lookupErr hf)

theorem fail_depth_limit_plain {en en' : nbe.Engine} {u : nbe.Fail}
    (h : nbe.Engine.fail_depth_limit en = Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, rfl, hp⟩ := fail_depth_limit_engine_eq h
  exact EngineFailurePlain.of_some rfl hp

theorem unknown_decl_plain {en en' : nbe.Engine} {n : U32} {u : nbe.Fail}
    (h : nbe.Engine.unknown_decl en n = Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, rfl, hp⟩ := unknown_decl_engine_eq h
  exact EngineFailurePlain.of_some rfl hp

theorem fail_from_str_plain {en en' : nbe.Engine} {msg : Str} {u : nbe.Fail}
    (h : nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str) en msg =
      Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, hf, rfl⟩ := fail_engine_eq h
  exact EngineFailurePlain.of_some rfl (failure_of_str hf)

theorem fail_from_string_plain {en en' : nbe.Engine} {msg : String} {u : nbe.Fail}
    (h : nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromString) en msg =
      Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, hf, rfl⟩ := fail_engine_eq h
  exact EngineFailurePlain.of_some rfl (failure_of_string hf)

theorem fail_from_diag_plain {en en' : nbe.Engine} {d : error_ast.Error error.Diagnostic} {u : nbe.Fail}
    (h : nbe.Engine.fail (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic) en d =
      Result.ok (u, en')) : EngineFailurePlain en' := by
  obtain ⟨f, hf, rfl⟩ := fail_engine_eq h
  exact EngineFailurePlain.of_some rfl (failure_of_diag hf)

/-- The oversized-numeral refusal is a plain error. -/
theorem oversized_nat_plain {en en' : nbe.Engine} {u : nbe.Fail}
    (h : nbe.Engine.oversized_nat en = Result.ok (u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.oversized_nat at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact fail_from_diag_plain h

/-- The oversized-numeral refusal changes the engine only by recording itself. -/
theorem oversized_nat_post {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {u : nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.oversized_nat en = Result.ok (u, en')) :
    EnginePost W G Δ en en' G ∧ FailureIn W G Δ en' u := by
  refine ⟨?_, FailureIn.of_plain (oversized_nat_plain h)⟩
  unfold nbe.Engine.oversized_nat at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact EnginePost.of_fail hinv h

/-- `Engine::decl` refuses only with a plain error. -/
theorem engine_decl_err {en en' : nbe.Engine} {n : U32} {u : nbe.Fail}
    (h : nbe.Engine.decl en n = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.decl at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h
  | none =>
    obtain ⟨⟨u1, en1⟩, hu, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact unknown_decl_plain hu

/-- `Engine::known` refuses only with a plain error. -/
theorem engine_known_err {en en' : nbe.Engine} {k : Option U32} {what : Str} {u : nbe.Fail}
    (h : nbe.Engine.impl.known en k what = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.impl.known at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl n1 =>
    obtain ⟨⟨r1, en1⟩, hd, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ => cases Result.ok_injective h
    | Err e1 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact engine_decl_err hd
  | inr p =>
    cases Result.ok_injective h
    cases k with
    | some _ => cases Result.ok_injective hs
    | none =>
      obtain ⟨r0, -, hs⟩ := bind_eq_ok hs
      cases r0 with
      | Ok _ => cases Result.ok_injective hs
      | Err err =>
        obtain ⟨⟨u1, en1⟩, hf, hs⟩ := bind_eq_ok hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs))
        exact fail_from_diag_plain hf

/-- `Engine::lookup` refuses only with a plain error. -/
theorem engine_lookup_err {en en' : nbe.Engine} {env1 : nbe.EnvId} {i : U32} {u : nbe.Fail}
    (h : nbe.Engine.lookup en env1 i = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.lookup at h
  obtain ⟨vw, -, h⟩ := bind_eq_ok h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ => cases Result.ok_injective h
  | Err err =>
    obtain ⟨⟨u1, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact fail_lookup_plain hf

/-- A refusal of the step budget is a plain error. -/
theorem heartbeat_errP {q : Cursor pureSignature}
    {en en' : nbe.Engine} {u : nbe.Fail}
    (h : bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat en) q = ok (.Err u, en')) :
    EngineFailurePlain en' := by
  obtain ⟨rest, h⟩ := of_bodyAt h
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat at h
  obtain ⟨⟨rb, b⟩, q1, hbeatT, h⟩ := body_bind_ok h
  obtain ⟨hv, -⟩ := body_lift_ok h
  cases rb with
  | Ok _ => cases Result.ok_injective hv
  | Err err =>
    obtain ⟨⟨u1, en1⟩, hf, hv⟩ := bind_eq_ok hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hv)
    exact fail_from_diag_plain hf

theorem heartbeat_err {en en' : nbe.Engine} {u : nbe.Fail}
    (h : nbe.Engine.heartbeat en = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.heartbeat at h
  obtain ⟨⟨r, b⟩, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ => cases Result.ok_injective h
  | Err err =>
    obtain ⟨⟨u1, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact fail_from_diag_plain hf

/-- `charge_probe_err` over the twin's pure core: its heartbeat (a poll site) enters through
`heartbeat_errP`. -/
theorem charge_probe_errP {q : Cursor pureSignature}
    {en en' : nbe.Engine} {u : nbe.Fail}
    (h : bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe en) q = ok (.Err u, en')) :
    EngineFailurePlain en' := by
  obtain ⟨rest, h⟩ := of_bodyAt h
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, en1⟩, q1, hhbT, h⟩ := body_bind_ok h
  obtain ⟨h, -⟩ := body_lift_ok h
  cases r1 with
  | Err e1 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact heartbeat_errP (bodyAt_of hhbT)
  | Ok _ =>
    change (match en1.probe with
      | none => ok (core.result.Result.Ok (), en1)
      | some left => _) = ok (.Err u, en') at h
    cases hp : en1.probe with
    | none => rw [hp] at h; cases Result.ok_injective h
    | some left =>
      rw [hp] at h
      by_cases h0 : left = 0#u32
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨d, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨u1, en2⟩, hf, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact fail_from_diag_plain hf
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨i, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h

/-- `charge_probe` refuses only with a plain error: an exhausted step budget or argument probe. -/
theorem charge_probe_err {en en' : nbe.Engine} {u : nbe.Fail}
    (h : nbe.Engine.charge_probe en = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, en1⟩, hhb, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e1 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact heartbeat_err hhb
  | Ok _ =>
    change (match en1.probe with
      | none => ok (core.result.Result.Ok (), en1)
      | some left => _) = ok (.Err u, en') at h
    cases hp : en1.probe with
    | none => rw [hp] at h; cases Result.ok_injective h
    | some left =>
      rw [hp] at h
      by_cases h0 : left = 0#u32
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨d, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨u1, en2⟩, hf, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact fail_from_diag_plain hf
      · simp only [h0, ↓reduceIte] at h
        obtain ⟨i, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h

/-- `native_count` refuses only with a plain error. -/
theorem native_count_err {en en' : nbe.Engine} {n : num_bigint.biguint.BigUint} {op : Str} {u : nbe.Fail}
    (h : nbe.Engine.native_count en n op = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.native_count at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨u1, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact fail_from_diag_plain hf

/-- `projection_error` records the projected value as a diagnostic payload. -/
theorem projection_error_failureIn (W : World) {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {n i : U32} {msg : Str} {u : nbe.Fail} (hv : ValAt G Δ (EngineRd en) en.d v)
    (h : nbe.Engine.projection_error en v n i msg = Result.ok (u, en')) : FailureIn W G Δ en' u := by
  unfold nbe.Engine.projection_error at h
  obtain ⟨e, -, hd⟩ := bind_eq_ok h
  exact diagnostic_failureIn (by simp only [KindAt, ExprAt]; exact hv) hd

/-- `value_type_expected` records the non-type value as a diagnostic payload. -/
theorem value_type_expected_failureIn (W : World) {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {u : nbe.Fail} (hv : ValAt G Δ (EngineRd en) en.d v)
    (h : nbe.Engine.value_type_expected en v = Result.ok (u, en')) : FailureIn W G Δ en' u := by
  unfold nbe.Engine.value_type_expected at h
  exact diagnostic_failureIn (by simp only [KindAt, ExprAt]; exact hv) h

/-- `never_zero` refuses only with `Engine::decl`'s plain error. -/
theorem never_zero_err {en en' : nbe.Engine} {n : U32} {u : nbe.Fail}
    (h : nbe.Engine.never_zero en n = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.never_zero at h
  obtain ⟨⟨r, en1⟩, hr, h⟩ := bind_eq_ok h
  cases r with
  | Ok d =>
    rcases d with ⟨_, _, _, k, _, _, _⟩
    cases k with
    | Inductive _ _ _ _ _ _ _ _ _ =>
      change (do let b ← en1.t.positive _; ok (core.result.Result.Ok b, en1)) = ok (.Err u, en') at h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | _ =>
      change ok (core.result.Result.Ok false, en1) = ok (.Err u, en') at h
      cases Result.ok_injective h
  | Err e =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact engine_decl_err hr

/-- The walk of `complete_env` refuses only with a plain error. -/
theorem complete_env_walk_err (self : nbe.Engine) :
    ∀ (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store) (v : alloc.vec.Vec U32)
      (v1 : alloc.vec.Vec (U32 × Option U32)) (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
      (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool)
      (n : nbe.Native) (o1 : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission)
      (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
      (atVal : Usize) (region : Option nbe.region.RegionFrame)
      (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
      (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V
        rustc_hash.FxBuildHasher alloc.alloc.Global) (o2 : Option U32) (b4 : Bool)
      (o3 : Option nbe.Failure) (env1 : nbe.EnvId) (todo : alloc.vec.Vec nbe.EnvId) out,
      nbe.Engine.complete_env_loop0 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 atVal region fps keys closures o2 b4 o3
        env1 todo = Result.ok out →
      ∀ u en', out = Sum.inr (u, en') → EngineFailurePlain en' := by
  partial_induct nbe.Engine.complete_env_loop0
  intro loop ih t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 atVal region fps keys closures o2 b4 o3 env1 todo out h u en' hout
  unwind h
  all_goals first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h u en' hout
    | (cases Result.ok_injective h; cases hout; done)
    | (cases Result.ok_injective h; simp at hout; done)
    | (cases Result.ok_injective h
       simp only [Sum.inr.injEq, Prod.mk.injEq] at hout
       obtain ⟨-, rfl⟩ := hout
       exact fail_str_plain ‹_›)

/-- `complete_env` refuses only with a plain error. -/
theorem complete_env_err {en en' : nbe.Engine} {env1 : nbe.EnvId} {u : nbe.Fail}
    (h : nbe.Engine.complete_env en env1 = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.complete_env at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rcases s with ⟨s1, x, todo⟩ | ⟨u1, en1⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact complete_env_walk_err en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ rfl

/-! ### The node of an inferred term -/

/-- A term whose type is derived is a node of the world: every inference rule reads the term's node. -/
theorem Derives.infer_node {W : World} {Δ : Ctx} {g : Grade} {σ : CEnv} {e : U32} {τ : CVal}
    (h : Derives W Δ (.infer g σ e τ)) : (W.node e).isSome := by
  generalize hj : Form.infer g σ e τ = j at h
  induction h generalizing g σ e τ
  all_goals first
    | (cases hj; done)
    | (cases hj; exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩)
    | (cases hj; rename_i ih; exact ih rfl)

theorem LocalOrigin.allows_of_context {o : LocalOrigin} {Δ Δ' : Ctx} (hc : Δ'.context = Δ.context)
    (h : o.Allows Δ) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c => exact hc.trans h

/-- The term of an inference the engine proved is a node of the world. -/
theorem infer_out_node {W : World} {G : Ghost} {Δ : Ctx} {o : LocalOrigin} {check : Bool} {σ : CEnv} {e : U32}
    {τ : CVal} (ho : o.Allows Δ)
    (h : if check then ScopedEvidence W G o Δ.scope (.infer .full σ e τ)
      else Evidence W G.locals o (.infer .io σ e τ)) : (W.node e).isSome := by
  cases check with
  | false =>
    let Δ' : Ctx := { Δ with locals := G.locals Δ.context }
    exact Derives.infer_node (h Δ' (fun _ => rfl) (LocalOrigin.allows_of_context (Δ := Δ) rfl ho))
  | true =>
    obtain ⟨info, -, hder⟩ := h
    let Δ' : Ctx := { Δ with locals := G.locals Δ.context, params := info.params, unsafe_ := info.unsafe_ }
    let Δ'' : Ctx := { Δ' with partial_ := info.partial_ }
    exact Derives.infer_node (hder Δ'' (fun _ => rfl) rfl rfl rfl rfl (LocalOrigin.allows_of_context (Δ := Δ) rfl ho))

/-- A refusal passed through `map_err` comes out as the closure's result on it. -/
theorem map_err_err {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {e : E} {op : O}
    {r' : core.result.Result T F} (h : core.result.Result.map_err inst (.Err e) op = Result.ok r') :
    ∃ f, r' = .Err f ∧ inst.call_once op e = Result.ok f := by
  unfold core.result.Result.map_err at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  exact ⟨f, (Result.ok_injective h).symm, hf⟩

/-- A receipt depends on the engine only through its store reading. -/
theorem FailureOK.of_rd {G : Ghost} {Δ : Ctx} {R R' : Rd} {Nd : U32 → Prop} {f : nbe.Failure} (h : R' = R)
    (pf : FailureOK G Δ R Nd f) : FailureOK G Δ R' Nd f := h ▸ pf

/-- `check_constant` refuses only with a plain error: an environment error or a rejected constant. -/
theorem check_constant_err {en en' : nbe.Engine} {n : U32} {lvls : nbe.List} {u : nbe.Fail}
    (h : nbe.Engine.check_constant en n lvls = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.check_constant at h
  unwind h
  all_goals first
    | (simp at h; done)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
       first
         | exact fail_from_diag_plain ‹_›
         | exact fail_from_string_plain ‹_›
         | exact engine_decl_err ‹_›)

/-- `same_closure` refuses only with a plain error. -/
theorem same_closure_err {en en' : nbe.Engine} {x y : nbe.V} {u : nbe.Fail}
    (h : nbe.Engine.same_closure en x y = Result.ok (.Err u, en')) : EngineFailurePlain en' := by
  unfold nbe.Engine.same_closure at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; done)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact fail_lookup_plain ‹_›)

open Lean Meta Elab Tactic

/-- Lemmas that show an engine's pending failure is a plain error from a hypothesis about how it was built. -/
def plainErrorLemmas : Array Name :=
  #[``fail_str_plain, ``fail_lookup_plain, ``fail_depth_limit_plain, ``unknown_decl_plain,
    ``fail_from_str_plain, ``fail_from_string_plain, ``fail_from_diag_plain,
    ``engine_decl_err, ``engine_known_err, ``engine_lookup_err,
    ``heartbeat_err, ``charge_probe_err, ``native_count_err,
    ``never_zero_err, ``complete_env_err, ``check_constant_err, ``same_closure_err]

/-- Lemmas that show a pure `nbe.Failure` value is a plain `.Error`. -/
def plainFailureValueLemmas : Array Name :=
  #[``failure_of_str, ``failure_of_string, ``failure_of_diag, ``failure_of_lookupErr]

/-- The `FailureIn` receipts a proof states: directly, a refusal clause instantiated at `()`, or inside a
conjunction. -/
private partial def receiptsIn (e : Expr) (fuel : Nat := 6) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let ty ← whnfCore (← instantiateMVars (← inferType e))
  if ty.isAppOf ``FailureIn then
    return #[e]
  if ty.isAppOfArity ``And 2 then
    let l ← receiptsIn (← mkAppM ``And.left #[e]) (fuel - 1)
    let r ← receiptsIn (← mkAppM ``And.right #[e]) (fuel - 1)
    return l ++ r
  if ty.isForall then
    try
      let uExpr := mkConst ``Unit.unit
      let e' ← mkAppOptM' e #[some uExpr]
      let ety ← whnfCore (← inferType e')
      if let .forallE _ eqTy _ _ := ety then
        if let some (_, lhs, rhs) := eqTy.eq? then
          if ← isDefEq lhs rhs then
            return #[mkApp e' (← mkEqRefl lhs)]
    catch _ => pure ()
  return #[]

/-- All `FailureIn` receipts in the local context. -/
private def receiptsInContext : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    out := out ++ (← receiptsIn d.toExpr)
  return out

/-- The engine posts a proof states, directly or inside a conjunction. -/
private partial def postsIn (e : Expr) (fuel : Nat := 6) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let ty ← whnfCore (← instantiateMVars (← inferType e))
  if ty.isAppOf ``EnginePost then return #[e]
  if ty.isAppOfArity ``And 2 then
    return (← postsIn (← mkAppM ``And.left #[e]) (fuel - 1)) ++ (← postsIn (← mkAppM ``And.right #[e]) (fuel - 1))
  return #[]

/-- The equations between engines' store readings the local context states, both ways. -/
private def rdEqsInContext : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, rhs) := ty.eq? | continue
    if lhs.isAppOf ``EngineRd && rhs.isAppOf ``EngineRd then
      out := out.push d.toExpr
      out := out.push (← mkEqSymm d.toExpr)
  return out

/-- The equations between engines' `failure` fields in the local context, both ways. -/
private def failureEqsInContext : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, rhs) := ty.eq? | continue
    if lhs.isAppOf ``nbe.Engine.failure && rhs.isAppOf ``nbe.Engine.failure then
      out := out.push d.toExpr
      out := out.push (← mkEqSymm d.toExpr)
  return out

/-- The engine posts the local context states. -/
private def postsInContext : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    out := out ++ (← postsIn d.toExpr)
  return out

/-- Try to prove `en'.failure = en.failure` by `rfl` or from `failureEqsInContext`. -/
private def proveFailureEq (failEqs : Array Expr) (en' en : Expr) : MetaM (Option Expr) := do
  let lhs ← mkAppM ``nbe.Engine.failure #[en']
  let rhs ← mkAppM ``nbe.Engine.failure #[en]
  if ← withNewMCtxDepth (isDefEq lhs rhs) then
    return some (← mkEqRefl lhs)
  let eqTy ← mkEq lhs rhs
  for h in failEqs do
    if ← withNewMCtxDepth (isDefEq (← inferType h) eqTy) then
      return some h
  return none

/-- Try to prove `EngineRd en' = EngineRd en` by `rfl` or from `rdEqsInContext`. -/
private def proveRdEq (rds : Array Expr) (en' en : Expr) : MetaM (Option Expr) := do
  let lhs ← mkAppM ``EngineRd #[en']
  let rhs ← mkAppM ``EngineRd #[en]
  if ← withNewMCtxDepth (isDefEq lhs rhs) then
    return some (← mkEqRefl lhs)
  let eqTy ← mkEq lhs rhs
  for h in rds do
    if ← withNewMCtxDepth (isDefEq (← inferType h) eqTy) then
      return some h
  return none

/-- A proof of `EngineFailurePlain en` (or `∃ e, f = .Error e`), from hypotheses in the context. -/
private def plainProof (goalTy : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← withNewMCtxDepth (isDefEq d.type goalTy) then return some d.toExpr
    for l in plainErrorLemmas do
      let pf? ← observing? (mkAppM l #[d.toExpr])
      if let some pf := pf? then
        if ← withNewMCtxDepth (isDefEq (← inferType pf) goalTy) then return some pf
        -- Also bridge struct updates `{ en0 with d := ... }` whose `.failure` is defeq to `en0.failure`
        let pfTy ← whnfCore (← inferType pf)
        let gt ← whnfCore goalTy
        if pfTy.isAppOfArity ``EngineFailurePlain 1 && gt.isAppOfArity ``EngineFailurePlain 1 then
          let en0 := pfTy.getAppArgs[0]!
          let en1 := gt.getAppArgs[0]!
          let f0 ← mkAppM ``nbe.Engine.failure #[en0]
          let f1 ← mkAppM ``nbe.Engine.failure #[en1]
          if ← withNewMCtxDepth (isDefEq f1 f0) then
            if let some pf' ← observing? (mkAppM ``EngineFailurePlain.of_failure_eq #[← mkEqRefl f1, pf]) then
              if ← withNewMCtxDepth (isDefEq (← inferType pf') goalTy) then return some pf'
    for l in plainFailureValueLemmas do
      let pf? ← observing? (mkAppM l #[d.toExpr])
      if let some pf := pf? then
        if ← withNewMCtxDepth (isDefEq (← inferType pf) goalTy) then return some pf
        -- Bridge `en.failure = some f0` when goal is `EngineFailurePlain en`
        let gt ← whnfCore goalTy
        if gt.isAppOfArity ``EngineFailurePlain 1 then
          let en1 := gt.getAppArgs[0]!
          let f1 ← mkAppM ``nbe.Engine.failure #[en1]
          -- Try `EngineFailurePlain.of_some rfl pf`
          let rfl? ← observing? (mkAppM ``EngineFailurePlain.of_some #[← mkEqRefl f1, pf])
          if let some pf' := rfl? then
            if ← withNewMCtxDepth (isDefEq (← inferType pf') goalTy) then return some pf'
  return none

/-- Producers whose refusal records one value: the lemma, the function, and the position of the value among the
function's arguments. -/
def valueProducers : Array (Name × Name × Nat) :=
  #[(``projection_error_failureIn, ``nbe.Engine.projection_error, 1),
    (``value_type_expected_failureIn, ``nbe.Engine.value_type_expected, 1)]

/-- A proof that `v` reads at engine `en`, carried from a `ValAt` in the context along the engine posts. -/
private def valAtAt (posts : Array Expr) (en v : Expr) (ghost : Option Expr := none) (depth : Nat := 8) :
    MetaM (Option Expr) := do
  let mut frontier : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfCore (← instantiateMVars d.type)
    if ty.isAppOfArity ``ValAt 5 then
      if ← isDefEq ty.getAppArgs[4]! v then frontier := frontier.push d.toExpr
  for _ in [0:depth + 1] do
    let mut next := #[]
    for pf in frontier do
      let ty ← whnfCore (← inferType pf)
      if ← isDefEq ty.getAppArgs[2]! (← mkAppM ``EngineRd #[en]) then
        if ← isDefEq ty.getAppArgs[3]! (← mkAppM ``nbe.Engine.d #[en]) then
          match ghost with
          | none => return some pf
          | some g => if ← isDefEq ty.getAppArgs[0]! g then return some pf
      for p in posts do
        if let some pf' ← observing? (mkAppM ``ValAt.post #[p, pf]) then next := next.push pf'
    if next.isEmpty then return none
    frontier := next
  return none

/-- Receipts from a value producer in the context whose recorded value reads. -/
private def producerReceipts (W : Expr) (posts : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, rhs) := ty.eq? | continue
    for (lem, fn, pos) in valueProducers do
      if lhs.isAppOf fn then
        let args := lhs.getAppArgs
        let some en := args[0]? | continue
        let some v := args[pos]? | continue
        let rhs ← whnfR rhs
        unless rhs.isAppOf ``Result.ok do continue
        if let some vpf ← valAtAt posts en v none then
          if let some r ← observing? (mkAppM lem #[W, vpf, d.toExpr]) then out := out.push r
  return out

/-- Close a receipt goal whose engine carries a plain error. -/
private def plainClose (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  let gs? ← observing? (g.apply (← mkConstWithFreshMVarLevels ``FailureIn.of_plain))
  if let some [g'] := gs? then
    if let some pf ← g'.withContext (do plainProof (← instantiateMVars (← g'.getType))) then
      g'.assign pf
      return true
  saved.restore
  let saved2 ← saveState
  let gs2? ← observing? (g.apply (← mkConstWithFreshMVarLevels ``FailureOK.of_error))
  if let some [g'] := gs2? then
    if let some pf ← g'.withContext (do plainProof (← instantiateMVars (← g'.getType))) then
      g'.assign pf
      return true
  saved2.restore
  return false

/-- The failure-transforming steps the context states: a binder named on a refusal (`source_binder`), and a
binder recorded on a refusal (`binder_failure`), each with its input engine. -/
private def transformers : MetaM (Array (Expr × Expr × Option Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let some (_, lhs, _) := ty.eq? | continue
    let lhs ← if lhs.isAppOfArity ``nbe.diagnostic.Engine.source_binder 2 ||
        lhs.isAppOfArity ``nbe.diagnostic.Engine.binder_failure 2 then pure lhs else do
      let l ← whnfR lhs
      if l.isAppOfArity ``nbe.diagnostic.Engine.source_binder 2 ||
          l.isAppOfArity ``nbe.diagnostic.Engine.binder_failure 2 then pure l else
        match ← unfoldDefinition? l with
        | some l' => pure l'
        | none => pure lhs
    if lhs.isAppOfArity ``nbe.diagnostic.Engine.source_binder 2 then
      out := out.push (d.toExpr, lhs.getAppArgs[0]!, none)
    else if lhs.isAppOfArity ``nbe.diagnostic.Engine.binder_failure 2 then
      let a := lhs.getAppArgs
      out := out.push (d.toExpr, a[0]!, some a[1]!)
  return out

/-- One transforming step from a receipt `pf : FailureIn W G Δ en _`. -/
private def transformStep (posts rds failEqs : Array Expr) (pf : Expr)
    (ts : Array (Expr × Expr × Option Expr)) : MetaM (Array Expr) := do
  let ty ← whnfCore (← inferType pf)
  unless ty.isAppOfArity ``FailureIn 5 do return #[]
  let args := ty.getAppArgs
  let ghost := some args[1]!
  let en := args[3]!
  let mut out := #[]
  for (h, inputEn, dom?) in ts do
    let pfAt? ← do
      if ← withNewMCtxDepth (isDefEq inputEn en) then
        pure (some pf)
      else if let some hrd ← proveRdEq rds inputEn en then
        if let some hfail ← proveFailureEq failEqs inputEn en then
          observing? (mkAppM ``FailureIn.of_rd_failure #[hrd, hfail, pf])
        else pure none
      else pure none
    let some pfAt := pfAt? | continue
    match dom? with
    | none =>
      if let some r ← observing? (mkAppM ``source_binder_failureIn #[pfAt, h]) then out := out.push r
    | some dom =>
      if let some vpf ← valAtAt posts inputEn dom ghost then
        if let some r ← observing? (mkAppM ``binder_failure_failureIn #[pfAt, vpf, h]) then out := out.push r
  return out

/-- Close a receipt goal by a plain error, or by a receipt carried along at most `depth` steps. -/
def receiptClose (g : MVarId) (depth : Nat := 8) : MetaM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  if ← withNewMCtxDepth (isDefEq target (mkConst ``True)) then
    g.assign (mkConst ``True.intro)
    return true
  if ← plainClose g then return true
  let tgt ← whnfCore target
  unless tgt.isAppOfArity ``FailureIn 5 do return false
  let W := tgt.getAppArgs[0]!
  let tgtEn := tgt.getAppArgs[3]!
  let posts ← postsInContext
  let ts ← transformers
  let rds ← rdEqsInContext
  let failEqs ← failureEqsInContext
  let mut frontier := (← receiptsInContext) ++ (← producerReceipts W posts)
  let mut seen : Array Expr := #[]
  for _ in [0:depth + 1] do
    let mut next := #[]
    for pf in frontier do
      let ty ← instantiateMVars (← inferType pf)
      if seen.contains ty then continue
      seen := seen.push ty
      if ← withNewMCtxDepth (isDefEq ty target) then
        g.assign pf
        return true
      let tyC ← whnfCore ty
      if tyC.isAppOfArity ``FailureIn 5 then
        let en := tyC.getAppArgs[3]!
        -- Direct bridge to target engine if `EngineRd` and `failure` match
        if let some hrd ← proveRdEq rds tgtEn en then
          if let some hfail ← proveFailureEq failEqs tgtEn en then
            if let some pf' ← observing? (mkAppM ``FailureIn.of_rd_failure #[hrd, hfail, pf]) then
              if ← withNewMCtxDepth (isDefEq (← inferType pf') target) then
                g.assign pf'
                return true
        for p in posts do
          let pty ← whnfCore (← inferType p)
          if pty.isAppOfArity ``EnginePost 6 then
            let en1 := pty.getAppArgs[3]!
            let en2 := pty.getAppArgs[4]!
            if ← withNewMCtxDepth (isDefEq en1 en) then
              if let some hfail ← proveFailureEq failEqs en2 en1 then
                if let some pf' ← observing? (mkAppM ``FailureIn.post #[p, hfail, pf]) then
                  next := next.push pf'
        next := next ++ (← transformStep posts rds failEqs pf ts)
    if next.isEmpty then return false
    frontier := next
  return false

elab "plain" : tactic => do
  let g ← getMainGoal
  let some pf ← g.withContext (do plainProof (← instantiateMVars (← g.getType)))
    | throwError "plain: no hypothesis shows the failure is a plain error"
  g.assign pf
  replaceMainGoal []

elab "receipt" : tactic => do
  let g ← getMainGoal
  unless ← receiptClose g do
    throwError "receipt: no receipt for the refusal reaches the goal"
  replaceMainGoal []

end Layered.Nbe.Physical
