import Layered.Nbe.Physical.RegionPlan
import Layered.Nbe.AllocationBE

/-! # Copy-plan dependency indices

The three index maps share one sequence of old handles. A substitution
item provides both the substitution and its root environment. Each map
entry therefore selects an earlier item of the required kind. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

inductive Source where
  | value (v : nbe.V)
  | environment (e : nbe.EnvId)
  | substitution (id : U32) (root : nbe.EnvId)

def ValueAt (xs : List Source) (v : nbe.V) (i : Usize) : Prop :=
  xs[i.val]? = some (.value v)

def EnvAt (xs : List Source) (e : nbe.EnvId) (i : Usize) : Prop :=
  xs[i.val]? = some (.environment e) ∨ ∃ k, xs[i.val]? = some (.substitution k e)

def SubstAt (xs : List Source) (k : U32) (i : Usize) : Prop :=
  ∃ e, xs[i.val]? = some (.substitution k e)

def Indexed (known : U32 → Usize → Prop) (index : Index) : Prop :=
  ∀ x i, (x, i) ∈ index.contents.entries → known x i

theorem Indexed.mono {a b : U32 → Usize → Prop} {m : Index}
    (indexed : Indexed a m) (step : ∀ x i, a x i → b x i) : Indexed b m :=
  fun x i mem => step x i (indexed x i mem)

theorem Indexed.insert {m m' : Index} {old key i} {known : U32 → Usize → Prop}
    (indexed : Indexed known m) (fresh : known key i)
    (call : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m key i = ok (old, m')) :
    Indexed known m' := by
  intro x j mem
  rcases Layered.Nbe.hashmap_insert_entries_mem Leap.Refinement.Models.eqSpec_u32 call x j mem with
    ⟨rfl, rfl⟩ | prior
  · exact fresh
  · exact indexed _ _ prior

private theorem earlier {xs : List Source} {x : Source} {i : Usize}
    (hit : xs[i.val]? = some x) (next : Source) : (xs ++ [next])[i.val]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
  exact hit

/-- Extending the plan never invalidates an issued index, including both
interpretations of the same substitution item. -/
theorem append_indices {xs : List Source} {values envs substs : Index}
    (v : Indexed (ValueAt xs) values) (e : Indexed (EnvAt xs) envs)
    (s : Indexed (SubstAt xs) substs) (next : Source) :
    Indexed (ValueAt (xs ++ [next])) values ∧ Indexed (EnvAt (xs ++ [next])) envs ∧
    Indexed (SubstAt (xs ++ [next])) substs := by
  refine ⟨v.mono (fun _ _ h => earlier h next), e.mono ?_, s.mono ?_⟩
  · intro _ _ hit
    rcases hit with direct | ⟨k, root⟩
    · exact .inl (earlier direct next)
    · exact .inr ⟨k, earlier root next⟩
  · intro _ _ hit
    obtain ⟨root, old⟩ := hit
    exact ⟨root, earlier old next⟩

theorem last_source {xs : List Source} {i : Usize} (eq : i.val = xs.length) (x : Source) :
    (xs ++ [x])[i.val]? = some x := by simp [eq]

def PlannedEnv (mark : Usize) (xs : List Source) (e : nbe.EnvId) : nbe.region.EnvRef → Prop
  | .Pre f => UScalar.cast .Usize e < mark ∧ e = f
  | .Plan i => EnvAt xs e i

def PlannedSubst (mark : Usize) (xs : List Source) (k : U32) : nbe.region.SubstRef → Prop
  | .None => k = nbe.NONE
  | .Pre t => UScalar.cast .Usize k < mark ∧ k = t
  | .Plan i => SubstAt xs k i

theorem plan_val_ref {mark : Usize} {xs : List Source} {m : Index} {v ref}
    (known : Indexed (ValueAt xs) m)
    (call : nbe.region.Engine.evacuate.closure.Insts.CoreOpsFunctionFnTupleVValRef.call
      (mark, m) v = ok ref) : Planned mark (ValueAt xs) v ref := by
  unfold nbe.region.Engine.evacuate.closure.Insts.CoreOpsFunctionFnTupleVValRef.call at call
  obtain ⟨_, cast, call⟩ := bind_eq_ok call
  cases Result.ok_injective cast
  split at call
  · cases Result.ok_injective call
    exact ⟨by assumption, rfl⟩
  · obtain ⟨_, hit, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact known _ _ (plan_index_mem hit)

theorem plan_env_ref {mark : Usize} {xs : List Source} {m : Index} {e ref}
    (known : Indexed (EnvAt xs) m)
    (call : nbe.region.Engine.evacuate.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdEnvRef.call
      (mark, m) e = ok ref) : PlannedEnv mark xs e ref := by
  unfold nbe.region.Engine.evacuate.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdEnvRef.call at call
  obtain ⟨_, cast, call⟩ := bind_eq_ok call
  cases Result.ok_injective cast
  split at call
  · cases Result.ok_injective call
    exact ⟨by assumption, rfl⟩
  · obtain ⟨_, hit, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact known _ _ (plan_index_mem hit)

theorem plan_val_child {mark : Usize} {xs : List Source} {m : Index} {v ref}
    (known : Indexed (ValueAt xs) m)
    (call : nbe.region.Engine.evacuate.closure_3.Insts.CoreOpsFunctionFnTupleVValRef.call
      (mark, m) v = ok ref) : Planned mark (ValueAt xs) v ref :=
  plan_val_ref known call

theorem plan_env_child {mark : Usize} {xs : List Source} {m : Index} {e ref}
    (known : Indexed (EnvAt xs) m)
    (call : nbe.region.Engine.evacuate.closure_4.Insts.CoreOpsFunctionFnTupleEnvIdEnvRef.call
      (mark, m) e = ok ref) : PlannedEnv mark xs e ref :=
  plan_env_ref known call

/-- The entry at the current enumeration index can be replaced without
changing a single reference that was available earlier. -/
theorem install_slot {out : alloc.vec.Vec U32} {i : Usize} {old back}
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) out i =
      ok (old, back)) (x : U32) :
    (back x).val[i.val]? = some x ∧
    ∀ j : Usize, j.val < i.val → (back x).val[j.val]? = out.val[j.val]? := by
  obtain ⟨hit, set⟩ := vec_index_mut_val write
  rw [set]
  constructor
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).1
  · intro j lt
    exact List.getElem?_set_ne (Nat.ne_of_lt lt).symm

/-- At each prefix of the enumeration, only the vector corresponding to
an item's kind can be read. The initial dummy slots have no meaning. -/
def Installed (xs : List Source) (select : List Source → U32 → Usize → Prop)
    (copy : U32 → U32 → Prop) (out : alloc.vec.Vec U32) : Prop :=
  ∀ x i, select xs x i → ∃ y, out.val[i.val]? = some y ∧ copy x y

theorem Installed.read {xs select copy out}
    (installed : Installed xs select copy out) {x i y}
    (source : select xs x i) (hit : out.val[i.val]? = some y) : copy x y := by
  obtain ⟨_, other, copied⟩ := installed x i source
  rw [hit] at other
  cases other
  exact copied

theorem Installed.mono {xs select a b out}
    (installed : Installed xs select a out) (preserve : ∀ x y, a x y → b x y) :
    Installed xs select b out := by
  intro x i source
  obtain ⟨y, hit, copied⟩ := installed x i source
  exact ⟨y, hit, preserve _ _ copied⟩

/-- Extending the sequence adds exactly the associations of the final item.
The preceding indices still name their old sources. -/
theorem source_split {xs : List Source} {new old : Source} {i : Usize}
    (hit : (xs ++ [new])[i.val]? = some old) :
    (i.val < xs.length ∧ xs[i.val]? = some old) ∨ (i.val = xs.length ∧ old = new) := by
  by_cases lt : i.val < xs.length
  · rw [List.getElem?_append_left lt] at hit
    exact .inl ⟨lt, hit⟩
  · have bound := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.length_append, List.length_singleton] at bound
    have eq : i.val = xs.length := by omega
    rw [last_source eq] at hit
    exact .inr ⟨eq, (Option.some.inj hit).symm⟩

def ProvidesValue (next : Source) (v : U32) : Prop := next = .value v
def ProvidesEnv (next : Source) (e : U32) : Prop :=
  next = .environment e ∨ ∃ k, next = .substitution k e
def ProvidesSubst (next : Source) (k : U32) : Prop := ∃ e, next = .substitution k e

def Split (select : List Source → U32 → Usize → Prop) (provides : Source → U32 → Prop) : Prop :=
  ∀ {xs next x i}, select (xs ++ [next]) x i →
    (i.val < xs.length ∧ select xs x i) ∨ (i.val = xs.length ∧ provides next x)

theorem value_split : Split ValueAt ProvidesValue := by
  intro xs next x i hit
  rcases source_split hit with earlier | ⟨eq, h⟩
  · exact .inl earlier
  · exact .inr ⟨eq, h.symm⟩

theorem env_split : Split EnvAt ProvidesEnv := by
  intro xs next x i hit
  rcases hit with direct | ⟨k, root⟩
  · rcases source_split direct with ⟨lt, old⟩ | ⟨eq, h⟩
    · exact .inl ⟨lt, .inl old⟩
    · exact .inr ⟨eq, .inl h.symm⟩
  · rcases source_split root with ⟨lt, old⟩ | ⟨eq, h⟩
    · exact .inl ⟨lt, .inr ⟨k, old⟩⟩
    · exact .inr ⟨eq, .inr ⟨k, h.symm⟩⟩

theorem subst_split : Split SubstAt ProvidesSubst := by
  intro xs next x i hit
  obtain ⟨e, root⟩ := hit
  rcases source_split root with ⟨lt, old⟩ | ⟨eq, h⟩
  · exact .inl ⟨lt, e, old⟩
  · exact .inr ⟨eq, e, h.symm⟩

theorem Installed.write {xs select provides copy out} {next : Source}
    {i : Usize} {old back} {y : U32}
    (installed : Installed xs select copy out) (cases' : Split select provides)
    (position : i.val = xs.length)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) out i =
      ok (old, back)) (fresh : ∀ x, provides next x → copy x y) :
    Installed (xs ++ [next]) select copy (back y) := by
  intro x j hit
  obtain ⟨now, prior⟩ := install_slot write y
  rcases cases' hit with ⟨lt, before⟩ | ⟨eq, current⟩
  · obtain ⟨z, read, rel⟩ := installed x j before
    exact ⟨z, (prior j (position.symm ▸ lt)).trans read, rel⟩
  · have same : j = i := UScalar.eq_of_val_eq (eq.trans position.symm)
    exact ⟨y, same.symm ▸ now, fresh x current⟩

theorem Installed.skip {xs select provides copy out} {next : Source}
    (installed : Installed xs select copy out) (cases' : Split select provides)
    (unrelated : ∀ x, ¬ provides next x) : Installed (xs ++ [next]) select copy out := by
  intro x j hit
  rcases cases' hit with ⟨_, before⟩ | ⟨_, current⟩
  · exact installed x j before
  · exact absurd current (unrelated x)

theorem Installed.resolve_env {xs copy out} {e f mark ref}
    (installed : Installed xs EnvAt copy out)
    (pre : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (plan : PlannedEnv mark xs e ref)
    (read : (match ref with
      | .Pre x => ok x
      | .Plan i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvId) out i) =
      ok f) : copy e f := by
  cases ref with
  | Pre x =>
    obtain ⟨lt, rfl⟩ := plan
    cases Result.ok_injective read
    exact pre e lt
  | Plan i => exact installed.read plan (vec_index read)

theorem Installed.resolve_subst {xs copy out} {k l mark ref}
    (installed : Installed xs SubstAt copy out)
    (none : copy nbe.NONE nbe.NONE)
    (pre : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (plan : PlannedSubst mark xs k ref)
    (read : (match ref with
      | .None => ok nbe.NONE
      | .Pre x => ok x
      | .Plan i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) out i) =
      ok l) : copy k l := by
  cases ref with
  | None =>
    cases Result.ok_injective read
    exact (show k = nbe.NONE from plan).symm ▸ none
  | Pre x =>
    obtain ⟨lt, rfl⟩ := plan
    cases Result.ok_injective read
    exact pre k lt
  | Plan i => exact installed.read plan (vec_index read)

end Layered.Nbe.Physical.Region
