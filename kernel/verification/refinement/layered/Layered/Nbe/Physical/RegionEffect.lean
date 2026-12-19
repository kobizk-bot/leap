import Layered.Nbe.Physical.RegionScratch
import Layered.Nbe.Physical.RegionFrame

/-! # What a suspended walk can rely on

The active owner can roll back all seven arenas. A nested call must preserve
the saved lengths, the exact prefix (including cache slots), and every base
table whose keys or values mention the suffix. A scoped trial has a distinct
rollback protocol and cannot publish new closures into the base table. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

/-- The projections that can refer to an arena ID across a reset. Closedness is
truncated separately. Local IDs are published only when the locals vector grows. -/
def frozen (e : nbe.Engine) : nbe.Engine → nbe.Engine := fun t =>
  { t with
    s := { t.s with
      frame_ids := e.s.frame_ids, pruned_cache := e.s.pruned_cache
      sparse_envs := e.s.sparse_envs, sparse_keys := e.s.sparse_keys
      complete_envs := e.s.complete_envs, nat_ids := e.s.nat_ids
      neus := e.s.neus, heads := e.s.heads, vars := e.s.vars, insts := e.s.insts
      sorts := e.s.sorts, prop_val := e.s.prop_val, extended := e.s.extended
      subst_ids := e.s.subst_ids, literals := e.s.literals, subst_levels := e.s.subst_levels
      subst_lists := e.s.subst_lists, eval := e.s.eval, consts := e.s.consts
      const_infer := e.s.const_infer, const_subst_lists := e.s.const_subst_lists
      const_types := e.s.const_types, unfolded := e.s.unfolded, rules := e.s.rules
      infer := e.s.infer, types := e.s.types, checked := e.s.checked, props := e.s.props
      equal := e.s.equal, unequal := e.s.unequal, incongruent := e.s.incongruent }
    local_infer := e.local_infer, local_eval := e.local_eval, local_values := e.local_values
    trial_evals := e.trial_evals, closures := e.closures }

def Scalar : nbe.Val → Prop
  | .Sort _ | .Nat _ | .Str _ => True
  | _ => False

/-- Only new slots need exact origins for re-interning. Scalars are closed.
Older binders can belong to a different context. -/
def Fresh (W : World) (ctx : Nat) (G : Ghost) (r s : Rd) : Prop :=
  ∀ v val, s.slotVal v = some val → r.slotVal v = some val ∨
    (Scalar val → G.handles.val v = .independent) ∧
    ∀ (pi : Bool) d env body, val = (if pi then .Pi d env body else .Lam d env body) →
      BinderEntry W G ctx s (pi, d, env, body) v

theorem Fresh.same {W ctx G r s} (eq : ∀ v, Rd.slotVal s v = Rd.slotVal r v) :
    Fresh W ctx G r s := fun v _ hit => .inl ((eq v).symm.trans hit)

theorem Fresh.trans {W ctx G G' r s t} (a : Fresh W ctx G r s) (b : Fresh W ctx G' s t)
    (hx : StoreExtends s t) (hg : GhostExtends G G' s) : Fresh W ctx G' r t := by
  intro v val hit
  rcases b v val hit with old | new
  · rcases a v val old with kept | ⟨scalar, binder⟩
    · exact .inl kept
    · exact .inr ⟨fun h => (hg.vals _ _ old).trans (scalar h),
        fun pi d env body h => (binder pi d env body h).mono hx hg⟩
  · exact .inr new

theorem Fresh.push {W ctx G r s} {slot : nbe.Slot}
    (slots : s.s.vals.val = r.s.vals.val ++ [slot])
    (scalar : ∀ (v : nbe.V), v.val = r.s.vals.val.length → Scalar slot.val →
      G.handles.val v = .independent)
    (new : ∀ (v : nbe.V) (pi : Bool) d env body, v.val = r.s.vals.val.length →
      slot.val = (if pi then .Pi d env body else .Lam d env body) →
      BinderEntry W G ctx s (pi, d, env, body) v) : Fresh W ctx G r s := by
  intro v val hit
  unfold Rd.slotVal at hit
  rw [slots] at hit
  by_cases lt : v.val < r.s.vals.val.length
  · rw [List.getElem?_append_left lt] at hit
    exact .inl hit
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at hit
  cases h : v.val - r.s.vals.val.length with
  | zero =>
    rw [h] at hit
    have eq : slot.val = val := Option.some.inj hit
    subst val
    exact .inr ⟨scalar v (by omega), fun pi d env body => new v pi d env body (by omega)⟩
  | succ i => simp [h] at hit

theorem Fresh.other {W ctx G} {r s : Rd} {slot : nbe.Slot}
    (slots : s.s.vals.val = r.s.vals.val ++ [slot])
    (lam : ∀ d e b, slot.val ≠ .Lam d e b) (pi : ∀ d e b, slot.val ≠ .Pi d e b)
    (scalar : ∀ (v : nbe.V), v.val = r.s.vals.val.length → Scalar slot.val →
      G.handles.val v = .independent := by exact fun _ _ h => False.elim h) :
    Fresh W ctx G r s := by
  apply Fresh.push slots scalar
  intro v isPi d e b _ eq
  cases isPi
  · exact absurd eq (lam d e b)
  · exact absurd eq (pi d e b)

theorem Fresh.scalar {W ctx G} {r s : Rd} {slot : nbe.Slot} {v : nbe.V}
    (slots : s.s.vals.val = r.s.vals.val ++ [slot]) (idx : v.val = r.s.vals.val.length)
    (origin : G.handles.val v = .independent) (scalar : Scalar slot.val) :
    Fresh W ctx G r s := by
  apply Fresh.push slots
  · intro w hw _
    cases UScalar.eq_of_val_eq (hw.trans idx.symm)
    exact origin
  · intro w pi d e b _ eq
    rw [eq] at scalar
    cases pi <;> cases scalar

def Trial (e out : nbe.Engine) : Prop :=
  e.in_whnf = true → e.first_trial_env ≠ nbe.NONE →
    out.in_whnf = true ∧ out.first_trial_env = e.first_trial_env ∧ out.closures = e.closures

def Active (e out : nbe.Engine) : Prop :=
  ∀ base f, e.region = some f → e.first_trial_env = nbe.NONE →
    Marks base f → Prefix base e.s →
    ∃ g, out.region = some g ∧ out.first_trial_env = nbe.NONE ∧
      Marks base g ∧ Prefix base out.s ∧ frozen out = frozen e ∧
      (out.s.locals.val.length = e.s.locals.val.length → out.s.local_ids = e.s.local_ids)

/-- Applies to a complete call, including one that opens and closes its own frame.
It does not constrain the number of checkpoints a walk may take. -/
structure Effect (W : World) (ctx : Nat) (G : Ghost) (e out : nbe.Engine) : Prop where
  idle : e.region = none → out.region = none
  wasIdle : out.region = none → e.region = none
  trial : Trial e out
  active : Active e out
  fresh : Fresh W ctx G (EngineRd e) (EngineRd out)

theorem Effect.refl {W ctx G e} : Effect W ctx G e e :=
  ⟨id, id, fun h _ => ⟨h, rfl, rfl⟩, fun _ _ hf ht hm hp =>
    ⟨_, hf, ht, hm, hp, rfl, fun _ => rfl⟩, .same fun _ => rfl⟩

theorem prefix_of_reads {α : Type} {xs ys : List α}
    (pres : ∀ (i : Nat) x, xs[i]? = some x → ys[i]? = some x) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    have head := pres 0 x rfl
    cases ys with
    | nil => cases head
    | cons y ys =>
      cases Option.some.inj head
      obtain ⟨zs, rfl⟩ := ih (ys := ys) fun i v eq => pres (i + 1) v eq
      exact ⟨zs, rfl⟩

theorem Effect.trans {W ctx G G' e mid out}
    (a : Effect W ctx G e mid) (b : Effect W ctx G' mid out)
    (h₁ : StoreExtends (EngineRd e) (EngineRd mid))
    (h₂ : StoreExtends (EngineRd mid) (EngineRd out))
    (hg : GhostExtends G G' (EngineRd mid)) : Effect W ctx G' e out where
  idle h := b.idle (a.idle h)
  wasIdle h := a.wasIdle (b.wasIdle h)
  trial := by
    intro walk live
    obtain ⟨walk', first, binders⟩ := a.trial walk live
    obtain ⟨last, next, eq⟩ := b.trial walk' (by rwa [first])
    exact ⟨last, next.trans first, eq.trans binders⟩
  active := by
    intro base f active first marks pre
    obtain ⟨g, active', first', marks', pre', eq, ids⟩ := a.active base f active first marks pre
    obtain ⟨k, active'', first'', marks'', pre'', eq', ids'⟩ := b.active base g active' first' marks' pre'
    refine ⟨k, active'', first'', marks'', pre'', eq'.trans eq, ?_⟩
    intro len
    have le : e.s.locals.val.length ≤ mid.s.locals.val.length := (prefix_of_reads h₁.locals).length_le
    have le' : mid.s.locals.val.length ≤ out.s.locals.val.length := (prefix_of_reads h₂.locals).length_le
    exact (ids' (by omega)).trans (ids (by omega))
  fresh := a.fresh.trans b.fresh h₂ hg

def SameMarks (a b : Option nbe.region.RegionFrame) : Prop :=
  (a = none → b = none) ∧
  ∀ f, a = some f → ∃ g, b = some g ∧ ∀ base, Marks base f → Marks base g

theorem SameMarks.refl {a} : SameMarks a a :=
  ⟨id, fun _ h => ⟨_, h, fun _ h => h⟩⟩

theorem SameMarks.edit {a b change} (edit : ScratchEdit a b change) : SameMarks a b := by
  cases a with
  | none => exact ⟨fun _ => edit, fun _ h => nomatch h⟩
  | some f =>
    obtain ⟨_, rfl, _⟩ := edit
    refine ⟨(fun h => nomatch h), ?_⟩
    rintro _ ⟨⟩
    exact ⟨_, rfl, fun _ m => ⟨m.vals, m.spines, m.args, m.envs, m.cells, m.nats, m.substs, m.locals⟩⟩

theorem Effect.base {W ctx G} {e out : nbe.Engine} (idle : e.region = none)
    (after : out.region = none := by assumption)
    (trial : Trial e out := by exact fun h _ => ⟨h, rfl, rfl⟩)
    (fresh : Fresh W ctx G (EngineRd e) (EngineRd out) := by exact .same fun _ => rfl) :
    Effect W ctx G e out :=
  ⟨fun _ => after, fun _ => idle, trial, (fun _ _ h => nomatch idle.symm.trans h), fresh⟩

theorem Effect.growth {W ctx G} {e out : nbe.Engine}
    (hx : StoreExtends (EngineRd e) (EngineRd out))
    (route : SameMarks e.region out.region := by exact .refl)
    (first : out.first_trial_env = e.first_trial_env := by rfl)
    (trial : Trial e out := by exact fun h _ => ⟨h, rfl, rfl⟩)
    (vals : ∀ base f, e.region = some f → Marks base f → Prefix base e.s →
      base.vals.val <+: out.s.vals.val := by exact fun _ _ _ _ h => h.vals)
    (envs : ∀ base f, e.region = some f → Marks base f → Prefix base e.s →
      base.envs.val <+: out.s.envs.val := by exact fun _ _ _ _ h => h.envs)
    (tables : ∀ f, e.region = some f → e.first_trial_env = nbe.NONE →
      frozen out = frozen e := by exact fun _ _ _ => rfl)
    (localIds : out.s.locals.val.length = e.s.locals.val.length →
      out.s.local_ids = e.s.local_ids := by exact fun _ => rfl)
    (fresh : Fresh W ctx G (EngineRd e) (EngineRd out) := by exact .same fun _ => rfl) :
    Effect W ctx G e out := by
  refine ⟨route.1, ?_, trial, ?_, fresh⟩
  · intro idle
    cases eq : e.region with
    | none => rfl
    | some f =>
      obtain ⟨_, hit, _⟩ := route.2 _ eq
      rw [idle] at hit
      cases hit
  intro base f active live marks pre
  obtain ⟨g, after, same⟩ := route.2 _ active
  exact ⟨g, after, first.trans live, same base marks,
    ⟨vals base f active marks pre, pre.spines.trans (prefix_of_reads hx.spines),
      pre.args.trans (prefix_of_reads hx.spine_args), envs base f active marks pre,
      pre.cells.trans (prefix_of_reads hx.frame_values), pre.nats.trans (prefix_of_reads hx.nats),
      pre.substs.trans (prefix_of_reads hx.substs)⟩, tables _ active live, localIds⟩

theorem write_suffix {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    {xs : List α} (pre : xs <+: v.val) (le : xs.length ≤ i.val) :
    xs <+: (v.set i x).val := by
  obtain ⟨suffix, he⟩ := pre
  rw [alloc.vec.Vec.set_val_eq, ← he, List.set_append_right _ _ le]
  exact ⟨_, rfl⟩

theorem write_slot {e : nbe.Engine} {i : Usize} {slot : nbe.Slot}
    (guard : ∀ f, e.region = some f → ¬ i < f.vals_mark)
    (base : nbe.Store) (f : nbe.region.RegionFrame) (active : e.region = some f)
    (m : Marks base f) (p : Prefix base e.s) :
    base.vals.val <+: (e.s.vals.set i slot).val := by
  apply write_suffix p.vals
  have h := guard f active
  rw [m.vals] at h
  exact Nat.le_of_not_gt h

theorem edited_table {a b : Option nbe.region.RegionFrame} {P : Prop}
    {Q : nbe.region.ScratchTables → nbe.region.ScratchTables → Prop}
    (edit : ScratchEdit a b (fun t u => P ∧ Q t u)) {f} (active : a = some f) : P := by
  rw [active] at edit
  obtain ⟨_, _, h, _⟩ := edit
  exact h

theorem ext_route {e out} (edit : ExtUpdate e out) :
    SameMarks e.region out.region ∧ ∀ f, e.region = some f → out.s.extended = e.s.extended := by
  obtain ⟨i, _, he, hr⟩ := edit
  change out.s.extended = (if e.region.isSome then e.s.extended else i) at he
  change out.region = e.region.map (fun f => { f with scratch := { f.scratch with extended := i } }) at hr
  refine ⟨SameMarks.edit (change := fun _ _ => True) ?_, ?_⟩
  · rw [hr]; cases e.region
    · rfl
    · exact ⟨_, rfl, trivial⟩
  · intro f active; rw [active] at he; exact he

theorem neus_route {e out} (edit : NeusUpdate e out) :
    SameMarks e.region out.region ∧ ∀ f, e.region = some f → out.s.neus = e.s.neus := by
  obtain ⟨i, _, he, hr⟩ := edit
  change out.s.neus = (if e.region.isSome then e.s.neus else i) at he
  change out.region = e.region.map (fun f => { f with scratch := { f.scratch with neus := i } }) at hr
  refine ⟨SameMarks.edit (change := fun _ _ => True) ?_, ?_⟩
  · rw [hr]; cases e.region
    · rfl
    · exact ⟨_, rfl, trivial⟩
  · intro f active; rw [active] at he; exact he

end Layered.Nbe.Physical.Region
