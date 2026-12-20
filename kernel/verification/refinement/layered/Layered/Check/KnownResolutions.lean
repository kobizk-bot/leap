import Layered.Check.SpellingSearch
import Layered.Check.Unwind

/-! # Resolution of the builtin names in a live or captured checking context -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem synthetic_resolve_eq_context_new_call_framing {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) spellingSlotCount} {k0 : nbe.Known} {text : Str}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false, «opaque» := mask } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

private theorem resolved_calls {T : Type} (f : core.ops.function.Fn T Str (Option U32))
    {x : T} {k : nbe.Known} (h : nbe.Known.resolved f x = Result.ok k) :
    List.Forall₂ (fun text o => f.call x text = Result.ok o) (knownTexts.map toStr) (knownOptions k) := by
  unfold nbe.Known.resolved at h
  iterate 14 obtain ⟨_, hcall, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [knownTexts, List.map_cons, List.map_nil, knownOptions, nbe.EAGER_REDUCE_NAME] at *
  iterate 14 refine List.Forall₂.cons (by assumption) ?_
  exact .nil

private theorem call_at {R : Str → Option U32 → Prop} {xs ys} (calls : List.Forall₂ R xs ys)
    {i : Nat} {text o} (ht : xs[i]? = some text) (ho : ys[i]? = some o) : R text o := by
  induction calls generalizing i with
  | nil => simp at ht
  | cons h _ ih =>
    cases i with
    | zero => simp_all
    | succ i => exact ih ht ho

/-- A captured key records all fourteen resolutions in the constructed context. -/
theorem knownResolutions_of_context_new {ev : env.Environment} {gen names ctx}
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new gen names mask = Result.ok ctx) : KnownResolutions ev ctx ctx.known := by
  unfold synthetic.Context.new at hc
  obtain ⟨k, hk, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  intro i text o ht ho
  rw [synthetic_resolve_eq_context_new_call_framing]
  exact call_at (resolved_calls _ hk) ht ho


/-- A query resolves its live key in the input returned by its flush and guard. -/
theorem knownResolutions_of_live_known {inp : parse.Input} {k : nbe.Known}
    (hk : parse.Input.live_known inp = Result.ok k) : KnownResolutions inp.env synthetic.Context.LIVE k := by
  simp only [parse.Input.live_known, nbe.Known.new, synthetic.known, synthetic.Context.LIVE, ↓reduceIte] at hk
  intro i text o ht ho
  obtain ⟨idx, hi, _⟩ := synthetic_position_total_framing text
  unfold synthetic.resolve
  rw [hi, bind_ok]
  simp only [synthetic.Context.LIVE, ↓reduceIte]
  exact call_at (resolved_calls _ hk) ht ho

/-- Reading the context returns the input's current context. -/
theorem input_context_eq {inp : parse.Input} {ctx : alloc.sync.Arc synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok ctx) : ctx = inp.context := by
  unfold parse.views.Input.context at h
  exact (Result.ok_injective h).symm

private theorem u64_checked_add_expect {a b z : U64} {m : Str}
    (h : core.option.Option.expect (U64.checked_add a b) m = Result.ok z) : z.val = a.val + b.val := by
  have hadd := U64.checked_add_bv_spec a b
  cases hca : U64.checked_add a b with
  | none => rw [hca] at h; simp [core.option.Option.expect] at h
  | some z' =>
    rw [hca] at h hadd
    simp [core.option.Option.expect] at h
    subst h
    exact hadd.2.1

private theorem context_new_generation {gen : U64} {names : Array (Option U32) 25#usize}
    {c : synthetic.Context} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new gen names mask = Result.ok c) : c.generation = gen := by
  unfold synthetic.Context.new at hc
  obtain ⟨_, _, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  rfl

theorem clone_opaque_mask (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) :
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArc synthetic.OpaqueMask) mask =
      Result.ok mask := by
  cases mask <;> simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.clone]

theorem refreshed_mask_eq (ctx : synthetic.Context) (force : Bool)
    (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) :
    synthetic.Context.refreshed_mask ctx force mask = .ok (if force then mask else ctx.«opaque») := by
  cases force <;> simp only [synthetic.Context.refreshed_mask, clone_opaque_mask, Bool.false_eq_true, ↓reduceIte]

/-- Direct queries and quotient checks use live names and the entered module's visibility. -/
def liveContext (mask : Option (alloc.sync.Arc synthetic.OpaqueMask)) : synthetic.Context :=
  { synthetic.Context.LIVE with «opaque» := mask }

theorem input_live_context (s : parse.Input) :
    parse.views.Input.live_context s = .ok (liveContext s.views.current_opaque) := by
  unfold parse.views.Input.live_context
  rw [clone_opaque_mask, bind_ok]
  unfold liveContext synthetic.Context.LIVE
  rfl

/-- A context refresh that constructs a context does so at the incremented generation, above the earlier
counter, and the new context's resolutions follow from the constructor. -/
private theorem refresh_context_fresh {inp out : parse.Input} {names : Array (Option U32) 25#usize}
    {i1 : U64} {c : synthetic.Context}
    (hi1 : core.option.Option.expect (U64.checked_add inp.generations 1#u64)
      (toStr "spelling context generation overflow") = Result.ok i1)
    {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    (hc : synthetic.Context.new i1 names mask = Result.ok c)
    (hout : out = { inp with context := alloc.sync.Arc.new c, generations := i1 }) :
    out = { inp with context := out.context, generations := out.generations } ∧
    (KnownResolutions inp.env inp.context inp.context.known →
      KnownResolutions out.env out.context out.context.known) ∧
    inp.generations.val ≤ out.generations.val ∧
    inp.generations.val < out.context.generation.val := by
  subst hout
  have hv := u64_checked_add_expect hi1
  have hg := context_new_generation hc
  have : (1#u64 : U64).val = 1 := rfl
  refine ⟨rfl, fun _ => knownResolutions_of_context_new hc, ?_, ?_⟩
  · change inp.generations.val ≤ i1.val
    omega
  · change inp.generations.val < c.generation.val
    rw [hg]
    omega

/-- A context refresh changes only the context and the generation counter. It either keeps the
context or constructs one at the incremented generation, whose fourteen resolutions follow from the
constructor. -/
theorem refresh_context_progress {inp out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context inp force = Result.ok out) :
    out = { inp with context := out.context, generations := out.generations } ∧
    (KnownResolutions inp.env inp.context inp.context.known →
      KnownResolutions out.env out.context out.context.known) ∧
    inp.generations.val ≤ out.generations.val ∧
    (out.context = inp.context ∨ inp.generations.val < out.context.generation.val) := by
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, refreshed_mask_eq] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨names1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨fields, key, le, lt⟩ := refresh_context_fresh hi1 hc (Result.ok_injective h).symm
    exact ⟨fields, key, le, .inr lt⟩
  · obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact ⟨rfl, id, le_refl _, .inl rfl⟩
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨fields, key, le, lt⟩ := refresh_context_fresh hi1 hc (Result.ok_injective h).symm
      exact ⟨fields, key, le, .inr lt⟩

/-- A forced context refresh (`refresh_context(true)`, as rollback and mask changes call it) always builds a
context at a generation above the earlier counter. -/
theorem refresh_context_forced {inp out : parse.Input}
    (h : parse.views.Input.refresh_context inp true = Result.ok out) :
    inp.generations.val < out.context.generation.val := by
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, refreshed_mask_eq] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  obtain ⟨names1, -, h⟩ := bind_eq_ok h
  simp only [↓reduceIte] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  exact (refresh_context_fresh hi1 hc (Result.ok_injective h).symm).2.2.2



theorem KnownResolutions.knownOK {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (h : KnownResolutions ev ctx kn) : KnownOK ev ctx kn := by
  intro o s mem
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h 0 _ _ rfl rfl
  · exact h 1 _ _ rfl rfl
  · exact h 2 _ _ rfl rfl
  · exact h 3 _ _ rfl rfl
  · exact h 4 _ _ rfl rfl
  · exact h 5 _ _ rfl rfl
  · exact h 6 _ _ rfl rfl
  · exact h 7 _ _ rfl rfl
  · exact h 8 _ _ rfl rfl
  · exact h 9 _ _ rfl rfl
  · exact h 10 _ _ rfl rfl
  · exact h 11 _ _ rfl rfl

/-- An accepted `Input::insert_decl` is an accepted `Environment::insert` of the same row: both wrap the row in an `Arc`
and call `insert_arc`, and the refresh after a spelling does not change the environment. Route: unfold both sides to
`insert_arc`; `refresh_context_progress` for the spelling branch's record. -/
theorem insert_decl_env {inp out : parse.Input} {d : env.Decl}
    (h : parse.Input.insert_decl inp d = Result.ok (.Ok (), out)) :
    env.Environment.insert inp.env d = Result.ok (.Ok (), out.env) := by
  unfold parse.Input.insert_decl at h
  unfold env.Environment.insert
  simp only [lift, bind_ok] at h ⊢
  unfold parse.Input.insert_decl_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨r, e⟩, hins, h⟩ := bind_eq_ok h
  rw [hins]
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b
    · cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    · simp only [↓reduceIte] at h
      obtain ⟨self1, hr, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      obtain ⟨hrec, -⟩ := refresh_context_progress hr
      rw [hrec]

end Layered.Check
