import Layered.Nbe.IdIndex
import Layered.Nbe.SpineNeutralBE
import Layered.Nbe.LevelPrimitiveBE
import Layered.Nbe.Judgments
import LeapRefinement.Host.Twin.Aliases
import LeapRefinement.Host.PureRun

/-!
# Environment Extension, View Helpers, and Control Primitives (`EnvPrimitiveBE`)

Proves backend specifications for the outside-`Core` helpers used by the six
physical-gate evaluator functions (`eval_leaf`, `eval_memo`, `apply`, `project`,
`step`, `whnf` / `scoped_whnf`):
- `nbe.Engine.extend` (both `cons` and dense-collapsed frame branches of pin `9f5a5d8b4d`),
- `nbe.View.{val, node, meta, free, has_free, root_of, reducible}`,
- `nbe.Engine.{heartbeat, charge_probe, guarded, can_reclaim, projection_error}`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models
open Leap.Host Leap.Host.Occurrence Leap.Statement Leap.EndStatement
open Leap.Host.PureRun

namespace Layered.Nbe

private theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-! ### 1. Environment invariants: `EnvChainOK`, `ExtendedOK`, `SubstRootsOK` -/

/-- Structural invariant on `cons`-chain environment nodes: every non-root,
non-frame (`frame_start = NONE`, `len ≠ 0`) node points via `base` to an
ancestor of strictly smaller length that is either a root (`len = 0`) or a
frame (`frame_start ≠ NONE`), and its `parent` is either `base` itself (at
length `bn.len + 1`) or a `cons`-chain node with `bn.len < pn.len`,
`pn.len + 1 = node.len`, and the same `base`. -/
def EnvChainOK (R : Rd) : Prop :=
  ∀ e node, R.envAt e = some node →
    node.frame_start = nbe.NONE → node.len ≠ 0#u32 →
    ∃ bn, R.envAt node.base = some bn ∧
      bn.len.val < node.len.val ∧
      (bn.len = 0#u32 ∨ bn.frame_start ≠ nbe.NONE) ∧
      ((node.parent = node.base ∧ bn.len.val + 1 = node.len.val) ∨
        ∃ pn, R.envAt node.parent = some pn ∧ pn.frame_start = nbe.NONE ∧
          bn.len.val < pn.len.val ∧ pn.len.val + 1 = node.len.val ∧ pn.base = node.base)

/-- Semantic invariant on the `s.extended` open-addressing index: every indexed
environment handle exists in `s.envs` and represents `σ.push a` in any future
extension `R'` whenever its stored `(parent, value)` represent `(σ, a)`. Covers
both `cons` and dense-frame nodes created by `extend`. -/
def ExtendedOK (R : Rd) : Prop :=
  ∀ e, EnvIndexHas R.s.extended e →
    ∃ node, R.envAt e = some node ∧
      ∀ R' : Rd, StoreExtends R R' →
        ∀ σ a, EnvRep R' node.parent σ → ReadsVal R' node.value a → EnvRep R' e (σ.push a)

/-- Structural invariant for `nbe.ROOT` and every substitution root `sb.root`:
each is a length-0 non-frame root carrying its corresponding substitution handle. -/
def SubstRootsOK (R : Rd) : Prop :=
  (∃ rn, R.envAt nbe.ROOT = some rn ∧ rn.frame_start = nbe.NONE ∧
    rn.len = 0#u32 ∧ rn.subst = nbe.NONE) ∧
  ∀ idx sb, R.s.substs.val[idx]? = some sb →
    ∃ rn, R.envAt sb.root = some rn ∧ rn.frame_start = nbe.NONE ∧
      rn.len = 0#u32 ∧ rn.subst.val = idx

theorem EnvChainOK.mono_same_envs {R R' : Rd}
    (henvs : R'.s.envs = R.s.envs) (hok : EnvChainOK R) : EnvChainOK R' := by
  intro e node he hf hl
  have he' : R.envAt e = some node := by simpa [Rd.envAt, henvs] using he
  obtain ⟨bn, hbn, hlt, hbf, hpar⟩ := hok e node he' hf hl
  refine ⟨bn, by simpa [Rd.envAt, henvs] using hbn, hlt, hbf, ?_⟩
  rcases hpar with ⟨h1, h2⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨pn, by simpa [Rd.envAt, henvs] using hpn, hpf, hltp, hpl, hpb⟩

theorem ExtendedOK.mono {R R1 : Rd} (hx : StoreExtends R R1)
    (hidx : ∀ e, EnvIndexHas R1.s.extended e → EnvIndexHas R.s.extended e)
    (hok : ExtendedOK R) : ExtendedOK R1 := by
  intro e he
  obtain ⟨node, hnode, hpush⟩ := hok e (hidx e he)
  exact ⟨node, hx.envs _ _ hnode, fun R' hx' => hpush R' (hx.trans hx')⟩

theorem SubstRootsOK.mono {R R' : Rd} (hx : StoreExtends R R')
    (hsubsts : R'.s.substs = R.s.substs)
    (hok : SubstRootsOK R) : SubstRootsOK R' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨rn, hrn, hf, hl, hs⟩ := hok.1
    exact ⟨rn, hx.envs _ _ hrn, hf, hl, hs⟩
  · intro idx sb hsb
    rw [hsubsts] at hsb
    obtain ⟨rn, hrn, hf, hl, hs⟩ := hok.2 idx sb hsb
    exact ⟨rn, hx.envs _ _ hrn, hf, hl, hs⟩

/-- Physical cell-membership relation on an environment store: `EnvHasCell R e i v`
holds when looking up de Bruijn index `i` in environment handle `e` reaches the
value handle `v` (via `cons`, `dense`, `frame`, or `chain` nodes). -/
inductive EnvHasCell (R : Rd) : nbe.EnvId → Nat → nbe.V → Prop where
  | consZero {e : nbe.EnvId} {node : Rd.EnvCore} :
      R.envAt e = some node →
      node.frame_start = nbe.NONE →
      node.len ≠ 0#u32 →
      EnvHasCell R e 0 node.value
  | consSucc {e : nbe.EnvId} {node : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start = nbe.NONE →
      node.len ≠ 0#u32 →
      EnvHasCell R node.parent i v →
      EnvHasCell R e (i + 1) v
  | dense {e : nbe.EnvId} {node : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = true →
      i < node.len.val →
      denseFrameValue R.s node.frame_start i = some v →
      EnvHasCell R e i v
  | frame {e : nbe.EnvId} {node : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = false →
      i < 64 →
      i < node.len.val →
      node.presence.val.testBit i = true →
      frameValue R.s node.region i = some v →
      EnvHasCell R e i v
  | chain {e : nbe.EnvId} {node pnode : Rd.EnvCore} {i : Nat} {v : nbe.V} :
      R.envAt e = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = false →
      R.envAt node.parent = some pnode →
      0 < pnode.len.val →
      64 + pnode.len.val ≤ node.len.val →
      EnvHasCell R node.parent i v →
      EnvHasCell R e (i + (node.len.val - pnode.len.val)) v

theorem EnvHasCell.mono {R R' : Rd} (hx : StoreExtends R R')
    {e : nbe.EnvId} {i : Nat} {v : nbe.V} (h : EnvHasCell R e i v) :
    EnvHasCell R' e i v := by
  induction h with
  | consZero he hf hl => exact .consZero (hx.envs _ _ he) hf hl
  | consSucc he hf hl _ ih => exact .consSucc (hx.envs _ _ he) hf hl ih
  | dense he hf hd hlt hfv => exact .dense (hx.envs _ _ he) hf hd hlt (hx.frame_values _ _ hfv)
  | frame he hf hd hi64 hlt htb hfv =>
    exact .frame (hx.envs _ _ he) hf hd hi64 hlt htb (hx.frameValue hfv)
  | chain he hf hd hp hpos hge _ ih =>
    exact .chain (hx.envs _ _ he) hf hd (hx.envs _ _ hp) hpos hge ih

theorem EnvHasCell.reads {R : Rd} {e : nbe.EnvId} {i : Nat} {v : nbe.V}
    (h : EnvHasCell R e i v) :
    ∀ {σ : CEnv}, EnvRep R e σ → ∃ a, σ.cell i = some a ∧ ReadsVal R v a := by
  induction h with
  | @consZero e node he hf hl =>
    intro σ hσ
    cases hσ with
    | root he0 _ hl0 _ => rw [he] at he0; cases he0; exact absurd hl0 hl
    | cons he0 _ _ _ ha _ =>
      rw [he] at he0; cases he0
      exact ⟨_, rfl, ha⟩
    | dense he0 hf0 _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
  | @consSucc e node i v he hf hl _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 _ hl0 _ => rw [he] at he0; cases he0; exact absurd hl0 hl
    | cons he0 _ _ _ _ hpar =>
      rw [he] at he0; cases he0
      obtain ⟨a, hcell, ha⟩ := ih hpar
      exact ⟨a, hcell, ha⟩
    | dense he0 hf0 _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
  | @dense e node i v he hf hd hlt hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | frame he0 _ hd0 _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | chain he0 _ hd0 _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | @dense _ _ f vs vals he0 _ _ _ _ hvsLen hvalsLen hfv0 hreads =>
      rw [he] at he0; cases he0
      have hiVs : i < vs.length := by omega
      have hfv1 := hfv0 i hiVs
      rw [hfv] at hfv1; cases hfv1
      refine ⟨vals[i]'(hvalsLen ▸ hiVs), ?_, hreads i hiVs⟩
      simp only [CEnv.cell, CEnv.cells, List.getElem?_map, List.getElem?_eq_getElem (hvalsLen ▸ hiVs),
        Option.map_some, Option.join_some]
  | @frame e node i v he hf hd hi64 hlt htb hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | @frame _ _ fr f cells he0 _ _ hreg _ _ hclen hnone _ hreads _ =>
      rw [he] at he0; cases he0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none =>
        rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          exact ⟨a, by simp [CEnv.cell, CEnv.cells, hci], hreads i a hci v hfv⟩
    | @chain _ _ fr f g cells tail width he0 _ _ hreg h64 _ _ _ hclen _ hnone _ hreads =>
      rw [he] at he0; cases he0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none =>
        rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          refine ⟨a, ?_, hreads i a hci v hfv⟩
          simp [CEnv.cell, CEnv.cells, List.getElem?_append_left hiC, hci]
  | @chain e node pnode i v he hf hd hp hpos hge _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hd] at hd0; cases hd0
    | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
      rw [he] at he0; cases he0; omega
    | @chain _ _ fr f g cells tail width he0 _ _ _ _ _ hpar _ hclen hlen _ _ _ =>
      rw [he] at he0; cases he0
      obtain ⟨pn0, hpn0, _, hpLen⟩ := EnvRep.node hpar
      rw [hp] at hpn0; cases hpn0
      have hw : node.len.val - pnode.len.val = cells.length := by
        simp only [CEnv.cells] at hpLen; omega
      obtain ⟨a, hcell, ha⟩ := ih hpar
      refine ⟨a, ?_, ha⟩
      simp only [CEnv.cell, CEnv.cells] at hcell ⊢
      rw [hw, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact hcell

theorem EnvHasCell.back_of_envRep {R R' : Rd} (hx : StoreExtends R R')
    {e : nbe.EnvId} {i : Nat} {v : nbe.V} (h : EnvHasCell R' e i v) :
    ∀ {σ : CEnv}, EnvRep R e σ → EnvHasCell R e i v := by
  induction h with
  | @consZero e node he hf hl =>
    intro σ hσ
    obtain ⟨nd, hnd, _, _⟩ := hσ.node
    have hnd' := hx.envs _ _ hnd
    rw [he] at hnd'; cases hnd'
    exact .consZero hnd hf hl
  | @consSucc e node i v he hf hl _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 _ hl0 _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hl0 hl
    | cons he0 _ _ _ _ hpar =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      exact .consSucc he0 hf hl (ih hpar)
    | dense he0 hf0 _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf hf0
  | @dense e node i v he hf hd hlt hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | frame he0 _ hd0 _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | chain he0 _ hd0 _ _ _ _ _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | @dense _ _ f vs vals he0 _ _ _ _ hvsLen _ hfv0 _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      have hiVs : i < vs.length := by omega
      have hfvR := hfv0 i hiVs
      have hfvR' : denseFrameValue R'.s node.frame_start i = some (vs[i]'hiVs) :=
        hx.denseFrameValue hfvR
      rw [hfv] at hfvR'; cases hfvR'
      exact .dense he0 hf hd hlt hfvR
  | @frame e node i v he hf hd hi64 hlt htb hfv =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | @frame _ _ fr f cells he0 _ _ hreg _ _ hclen hnone hsome _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none => rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          have hfvIs := hsome i a hci
          cases hfvR : frameValue R.s node.region i with
          | none => rw [hfvR] at hfvIs; cases hfvIs
          | some v0 =>
            have hfvR' : frameValue R'.s node.region i = some v0 := hx.frameValue hfvR
            rw [hfv] at hfvR'; cases hfvR'
            exact .frame he0 hf hd hi64 hlt htb hfvR
    | @chain _ _ fr f g cells tail width he0 _ _ hreg h64 _ _ _ hclen _ hnone hsome _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      subst hreg
      have hiC : i < cells.length := by omega
      cases hci : cells[i]? with
      | none => rw [List.getElem?_eq_getElem hiC] at hci; cases hci
      | some oc =>
        cases oc with
        | none =>
          have htbF := (hnone i hiC).mp hci
          change node.presence.val.testBit i = false at htbF
          rw [htb] at htbF; cases htbF
        | some a =>
          have hfvIs := hsome i a hci
          cases hfvR : frameValue R.s node.region i with
          | none => rw [hfvR] at hfvIs; cases hfvIs
          | some v0 =>
            have hfvR' : frameValue R'.s node.region i = some v0 := hx.frameValue hfvR
            rw [hfv] at hfvR'; cases hfvR'
            exact .frame he0 hf hd hi64 hlt htb hfvR
  | @chain e node pnode i v he hf hd hp hpos hge _ ih =>
    intro σ hσ
    cases hσ with
    | root he0 hf0 _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | cons he0 hf0 _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; exact absurd hf0 hf
    | dense he0 _ hd0 _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; rw [hd] at hd0; cases hd0
    | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0; omega
    | @chain _ _ _ _ _ _ _ _ he0 _ _ _ _ _ hpar _ _ _ _ _ _ =>
      have h0 := hx.envs _ _ he0; rw [he] at h0; cases h0
      obtain ⟨pn0, hpn0, _, _⟩ := EnvRep.node hpar
      have hpn0' := hx.envs _ _ hpn0
      rw [hp] at hpn0'; cases hpn0'
      exact .chain he0 hf hd hpn0 hpos hge (ih hpar)

/-- Walking a `cons` chain from `e` down to `node.base` via `EnvChainOK`: gives
both `EnvRep` on `node.base` (with `σ.cells.drop (node.len - bn.len)`) and lifts
any `EnvHasCell` on `node.base` back up to `e` shifted by `node.len - bn.len`. -/
theorem envChain_base_walk {R : Rd} (hch : EnvChainOK R) :
    ∀ (k : Nat) {e : nbe.EnvId} {node bn : Rd.EnvCore} {σ : CEnv},
      R.envAt e = some node →
      node.frame_start = nbe.NONE →
      node.len ≠ 0#u32 →
      R.envAt node.base = some bn →
      node.len.val - bn.len.val = k →
      EnvRep R e σ →
      (∃ g', EnvRep R node.base (.mk g' (σ.cells.drop k))) ∧
      (∀ i v, EnvHasCell R node.base i v → EnvHasCell R e (i + k) v) := by
  intro k
  induction k with
  | zero =>
    intro e node bn σ he hf hl hbn hk _
    obtain ⟨bn0, hbn0, hlt, _, _⟩ := hch e node he hf hl
    rw [hbn] at hbn0; cases hbn0; omega
  | succ k ih =>
    intro e node bn σ he hf hl hbn hk hrep
    obtain ⟨bn0, hbn0, hlt, _, hpar⟩ := hch e node he hf hl
    rw [hbn] at hbn0; cases hbn0
    cases hrep with
    | root he0 _ hl0 _ => rw [he] at he0; cases he0; exact absurd hl0 hl
    | dense he0 hf0 _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf hf0
    | @cons _ _ f g a cells he0 _ _ _ _ hparRep =>
      rw [he] at he0; cases he0
      rcases hpar with ⟨hpb, hlen1⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [hpb] at hparRep
        refine ⟨⟨g, by simpa [CEnv.cells] using hparRep⟩, fun i v hv => ?_⟩
        exact .consSucc he hf hl (hpb ▸ hv)
      · have hpne0 : pn.len ≠ 0#u32 := by
          intro h0; rw [h0] at hltp; exact Nat.not_lt_zero _ hltp
        have hbnP : R.envAt pn.base = some bn := hpb ▸ hbn
        obtain ⟨⟨g', hbaseRep⟩, hlift⟩ :=
          ih hpn hpf hpne0 hbnP (by omega) hparRep
        rw [hpb] at hbaseRep
        refine ⟨⟨g', by simpa [CEnv.cells, List.drop_succ_cons] using hbaseRep⟩, fun i v hv => ?_⟩
        have hparCell : EnvHasCell R node.parent (i + k) v := hlift i v (hpb ▸ hv)
        exact .consSucc he hf hl hparCell

/-! ### 2. `nbe.Engine.extend` helpers (bit ops, `extend_loop`, `cons`, `dense`) -/

private theorem nbe_none_eq : nbe.NONE = 4294967295#u32 := by
  unfold nbe.NONE; decide

theorem env_dense_val : nbe.ENV_DENSE = ok DENSE_FRAME_MASK := by
  unfold nbe.ENV_DENSE DENSE_FRAME_MASK
  rfl

theorem env_link_limit_val : nbe.ENV_LINK_LIMIT = ok 1073741824#u32 := by
  unfold nbe.ENV_LINK_LIMIT
  rfl

theorem env_pruned_val : nbe.ENV_PRUNED = ok 1073741824#u32 := by
  unfold nbe.ENV_PRUNED
  rfl

theorem env_link_mask_val : nbe.ENV_LINK_MASK = ok 1073741823#u32 := by
  unfold nbe.ENV_LINK_MASK
  rw [env_link_limit_val, bind_ok]
  rfl

private theorem u32_eq_of_bv_eq {a b : U32} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

private theorem le_u32_max_of_lt_2_30 {n : Nat} (h : n < 2 ^ 30) : n + 1 ≤ U32.max := by
  scalar_tac

theorem frameWord_of_lt {x : U32} (h : x.val < 2 ^ 30) : frameWord x = nbe.NONE := by
  unfold frameWord; split_ifs; rfl

theorem frameWord_dense_or {start : U32} (hlt : start.val < 2 ^ 30) :
    frameWord (start ||| DENSE_FRAME_MASK) = start ||| DENSE_FRAME_MASK := by
  have hge : ¬ (start ||| DENSE_FRAME_MASK).val < 2 ^ 30 := by
    have htb : (start ||| DENSE_FRAME_MASK).val.testBit 31 = true := by
      have : (start ||| DENSE_FRAME_MASK).bv.getLsbD 31 = true := by simp [DENSE_FRAME_MASK]
      simpa [BitVec.getLsbD] using this
    intro hsmall
    have hf := Nat.testBit_lt_two_pow (by omega : (start ||| DENSE_FRAME_MASK).val < 2 ^ 31)
    rw [hf] at htb; cases htb
  have hand : (start ||| DENSE_FRAME_MASK) &&& DENSE_FRAME_MASK ≠ 0#u32 := by
    intro hz
    have h0 := congrArg (fun x : U32 => x.bv.getLsbD 31) hz
    simp [DENSE_FRAME_MASK] at h0
  unfold frameWord
  split_ifs
  apply u32_eq_of_bv_eq
  ext i hi
  by_cases h30 : i < 30
  · have hmask : Nat.testBit 1073741823 i = true := by
      have h1 : (1073741823 : Nat) = 2 ^ 30 - 1 := by decide
      rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h30
    have hdm : DENSE_FRAME_MASK.val.testBit i = false := by
      have h1 : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
      rw [h1, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    simp [BitVec.getElem_eq_testBit_toNat, hmask, hdm]
  · have hi30 : i = 30 ∨ i = 31 := by omega
    rcases hi30 with rfl | rfl
    · have hs30 : start.val.testBit 30 = false := Nat.testBit_lt_two_pow (by omega)
      simp [BitVec.getElem_eq_testBit_toNat, DENSE_FRAME_MASK, hs30]
      decide
    · simp [BitVec.getElem_eq_testBit_toNat, DENSE_FRAME_MASK]
      have : Nat.testBit 2147483648 31 = true := by decide
      simp [this]

theorem env_node_is_frame_spec {n : nbe.EnvNode} {b : Bool}
    (h : nbe.EnvNode.is_frame n = ok b) :
    b = decide (frameWord n.link ≠ nbe.NONE) := by
  unfold nbe.EnvNode.is_frame at h
  rw [env_pruned_val, bind_ok] at h
  cases Result.ok_injective h
  by_cases hlt : n.link.val < 2 ^ 30
  · have hge : ¬ (n.link ≥ 1073741824#u32) := by
      change ¬ (1073741824 ≤ n.link.val); omega
    simp [hge, frameWord_of_lt hlt]
  · have hge : n.link ≥ 1073741824#u32 := by
      change 1073741824 ≤ n.link.val; omega
    have hne : frameWord n.link ≠ nbe.NONE := by
      unfold frameWord
      split_ifs
      · intro heq
        rw [nbe_none_eq] at heq
        have h30 := congrArg (fun x : U32 => x.bv.getLsbD 30) heq
        simp [DENSE_FRAME_MASK] at h30
      · intro heq
        rw [nbe_none_eq] at heq
        have h30 := congrArg (fun x : U32 => x.bv.getLsbD 30) heq
        simp at h30
    simp [hge, hne]

theorem env_node_is_dense_spec {n : nbe.EnvNode} {b : Bool}
    (h : nbe.EnvNode.is_dense n = ok b) :
    b = isDenseFrameWord (frameWord n.link) := by
  unfold nbe.EnvNode.is_dense at h
  rw [env_dense_val, bind_ok] at h
  simp only [lift, bind_ok] at h
  cases Result.ok_injective h
  by_cases hlt : n.link.val < 2 ^ 30
  · have hz : n.link &&& DENSE_FRAME_MASK = 0#u32 := by
      apply u32_eq_of_bv_eq
      ext i hi
      by_cases h31 : i = 31
      · subst h31
        have hs : n.link.val.testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
        simp [BitVec.getElem_eq_testBit_toNat, DENSE_FRAME_MASK, hs]
      · have hd : DENSE_FRAME_MASK.val.testBit i = false := by
          have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
        simp [BitVec.getElem_eq_testBit_toNat, hd]
    simp [hz, frameWord_of_lt hlt, isDenseFrameWord]
  · unfold frameWord
    split_ifs with hd
    · have hne : DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32) ≠ nbe.NONE := by
        intro heq
        rw [nbe_none_eq] at heq
        have h30 := congrArg (fun x : U32 => x.bv.getLsbD 30) heq
        simp [DENSE_FRAME_MASK] at h30
      have hbit : (DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32)) &&& DENSE_FRAME_MASK ≠ 0#u32 := by
        intro hz
        have h31 := congrArg (fun x : U32 => x.bv.getLsbD 31) hz
        simp [DENSE_FRAME_MASK] at h31
      have h1 : (n.link &&& DENSE_FRAME_MASK != 0#u32) = true := bne_iff_ne.mpr hd
      have h2 : (DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32) != nbe.NONE) = true := bne_iff_ne.mpr hne
      have h3 : ((DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32)) &&& DENSE_FRAME_MASK != 0#u32) = true := bne_iff_ne.mpr hbit
      simp [isDenseFrameWord, h1, h2, h3]
    · push Not at hd
      have hbit : (n.link &&& 0x3fffffff#u32) &&& DENSE_FRAME_MASK = 0#u32 := by
        apply u32_eq_of_bv_eq
        ext i hi
        by_cases h31 : i = 31
        · subst h31
          have : Nat.testBit 1073741823 31 = false := by decide
          simp [BitVec.getElem_eq_testBit_toNat, DENSE_FRAME_MASK, this]
        · have hdm : DENSE_FRAME_MASK.val.testBit i = false := by
            have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
            rw [this, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
          simp [BitVec.getElem_eq_testBit_toNat, hdm]
      simp [isDenseFrameWord, hd, hbit]

theorem env_node_frame_start_spec {n : nbe.EnvNode} {s : U32}
    (h : nbe.EnvNode.frame_start n = ok s)
    (hd : isDenseFrameWord (frameWord n.link) = true) :
    s = frameWord n.link &&& ~~~DENSE_FRAME_MASK := by
  unfold nbe.EnvNode.frame_start at h
  rw [env_link_mask_val, bind_ok] at h
  cases Result.ok_injective h
  have hge : ¬ n.link.val < 2 ^ 30 := by
    intro hlt
    rw [frameWord_of_lt hlt] at hd
    simp [isDenseFrameWord] at hd
  have hne0 : (n.link &&& DENSE_FRAME_MASK) ≠ 0#u32 := by
    intro hz
    unfold frameWord at hd
    split_ifs at hd with h2
    · exact absurd hz h2
    have hbit : (n.link &&& 0x3fffffff#u32) &&& DENSE_FRAME_MASK = 0#u32 := by
      apply u32_eq_of_bv_eq; ext i hi
      by_cases h31 : i = 31
      · subst h31
        have : Nat.testBit 1073741823 31 = false := by decide
        simp [BitVec.getElem_eq_testBit_toNat, DENSE_FRAME_MASK, this]
      · have hdm : DENSE_FRAME_MASK.val.testBit i = false := by
          have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
        simp [BitVec.getElem_eq_testBit_toNat, hdm]
    simp [isDenseFrameWord, hbit] at hd
  unfold frameWord
  split_ifs
  apply u32_eq_of_bv_eq
  ext i hi
  by_cases h31 : i = 31
  · subst h31
    simp [BitVec.getElem_eq_testBit_toNat, DENSE_FRAME_MASK]
    have h1 : Nat.testBit 1073741823 31 = false := by decide
    have h2 : Nat.testBit 2147483647 31 = false := by decide
    simp [h1, h2]
  · have hdm : DENSE_FRAME_MASK.val.testBit i = false := by
      have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
    have hnot : (4294967295 - DENSE_FRAME_MASK.val).testBit i = true := by
      have h1 : 4294967295 - DENSE_FRAME_MASK.val = 2 ^ 31 - 1 := by decide
      rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    simp [BitVec.getElem_eq_testBit_toNat, hdm, hnot]

theorem env_id_spec {n : Usize} {r : nbe.EnvId} (h : nbe.env_id n = ok r) :
    r.val = n.val ∧ r.val < 2 ^ 30 := by
  unfold nbe.env_id at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok h
  cases res with
  | Err _ => simp at h
  | Ok i =>
    dsimp only at h
    rw [env_link_limit_val, bind_ok] at h
    unfold massert at h
    split at h
    · rename_i hlt
      simp only [bind_ok] at h
      cases Result.ok_injective h
      have hr : r.val = n.val := by
        unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at hres
        split at hres
        · cases Result.ok_injective hres; scalar_tac
        · cases Result.ok_injective hres
      exact ⟨hr, hlt⟩
    · simp at h

private theorem nat_or_two_pow_eq_add {a k : Nat} (hlt : a < 2 ^ k) :
    a ||| 2 ^ k = a + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < k
  · have hne : ¬ (k = i) := by omega
    simp only [hne, decide_false, Bool.or_false]
    simp only [Nat.testBit]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      conv_lhs => rw [show k - i = (k - i - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), heven]
    rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mul_mod_self_left]
  · by_cases heq : i = k
    · subst heq
      simp only [decide_true, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
      rw [hdiv]; rfl
    · have hgt : k < i := by omega
      have hne : ¬ (k = i) := by omega
      have haLt : a < 2 ^ i := Nat.lt_trans hlt (Nat.pow_lt_pow_right (by omega) hgt)
      have hsumLt : a + 2 ^ k < 2 ^ i := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at h1; omega
      simp [hne, Nat.testBit_lt_two_pow haLt, Nat.testBit_lt_two_pow hsumLt]

theorem dense_word_or_props {start : U32} (hlt : start.val + 1 < DENSE_FRAME_MASK.val) :
    let w := start ||| DENSE_FRAME_MASK
    w ≠ nbe.NONE ∧
    isDenseFrameWord w = true ∧
    DENSE_FRAME_MASK.val ≤ w.val ∧
    w.val - DENSE_FRAME_MASK.val = start.val := by
  have hmask : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  have hnone : nbe.NONE.val = 2 ^ 32 - 1 := by rw [nbe_none_eq]; decide
  have hlt2 : start.val < 2 ^ 31 := by omega
  have hwval : (start ||| DENSE_FRAME_MASK).val = start.val + DENSE_FRAME_MASK.val := by
    rw [UScalar.val_or, hmask, nat_or_two_pow_eq_add hlt2]
  have hne : (start ||| DENSE_FRAME_MASK) ≠ nbe.NONE := by
    intro heq
    have := congrArg UScalar.val heq
    omega
  have hand : ((start ||| DENSE_FRAME_MASK) &&& DENSE_FRAME_MASK).val = DENSE_FRAME_MASK.val := by
    rw [UScalar.val_and, UScalar.val_or]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or]
    cases (DENSE_FRAME_MASK.val.testBit i) <;> simp
  have handNe : (start ||| DENSE_FRAME_MASK) &&& DENSE_FRAME_MASK ≠ 0#u32 := by
    intro h0
    have := congrArg UScalar.val h0
    rw [hand, hmask] at this
    change 2 ^ 31 = 0 at this
    omega
  refine ⟨hne, ?_, by omega, by omega⟩
  simp [isDenseFrameWord, hne, handNe]

theorem dense_word_ge_mask {fs : U32} (h : isDenseFrameWord fs = true) :
    DENSE_FRAME_MASK.val ≤ fs.val := by
  unfold isDenseFrameWord at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hne : (fs &&& DENSE_FRAME_MASK).val ≠ 0 := fun hz => h.2 (UScalar.eq_of_val_eq hz)
  have htb : (fs &&& DENSE_FRAME_MASK).val.testBit 31 = true := by
    by_contra hf
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk; exact Bool.eq_false_iff.mpr hf
    · change (fs.val &&& (2147483648 : Nat)).testBit k = false
      rw [Nat.testBit_and]
      have hdm : (2147483648 : Nat).testBit k = false := by
        rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
      rw [hdm, Bool.and_false]
  change (fs.val &&& (2147483648 : Nat)).testBit 31 = true at htb
  rw [Nat.testBit_and, Bool.and_eq_true] at htb
  have h1 := htb.1
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h1
  have hdiv : (fs.val / 2 ^ 31) % 2 = 1 := by simpa [Nat.and_one_is_mod] using h1
  by_contra hlt
  have h0 : fs.val / 2 ^ 31 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
  rw [h0] at hdiv; simp at hdiv

theorem sparse_word_lt_mask {fs : U32} (live : fs ≠ nbe.NONE)
    (sparse : isDenseFrameWord fs = false) : fs.val < DENSE_FRAME_MASK.val := by
  have zero : fs &&& DENSE_FRAME_MASK = 0#u32 := by
    by_contra nonzero
    simp [isDenseFrameWord, live, nonzero] at sparse
  have bit := congrArg (fun x : U32 => x.val.testBit 31) zero
  change (fs.val &&& (2 ^ 31)).testBit 31 = false at bit
  rw [Nat.testBit_and, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true] at bit
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at bit
  have fit : fs.val < 2 ^ 32 := fs.hBounds
  change fs.val < 2 ^ 31
  simp at bit
  omega

theorem dense_word_clear_mask {fs : U32} (hge : DENSE_FRAME_MASK.val ≤ fs.val) :
    (fs &&& ~~~DENSE_FRAME_MASK).val = fs.val - DENSE_FRAME_MASK.val := by
  have hmask : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  have hlt : fs.val < 2 ^ 32 := fs.hBounds
  have hnot : (~~~DENSE_FRAME_MASK).val = 2 ^ 31 - 1 := rfl
  rw [UScalar.val_and, hnot, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem frame_id_spec {n : Usize} {r : U32} (h : nbe.frame_id n = ok r) :
    r.val = n.val ∧ r.val < 2 ^ 30 := by
  unfold nbe.frame_id at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | Err _ => simp at h
  | Ok i =>
    dsimp only at h
    rw [env_link_limit_val, bind_ok] at h
    simp only [massert] at h
    split at h
    · rename_i hlt
      simp only [bind_ok] at h
      cases Result.ok_injective h
      have hr : r.val = n.val := by
        unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at ho
        split at ho
        · cases Result.ok_injective ho; scalar_tac
        · cases Result.ok_injective ho
      exact ⟨hr, hlt⟩
    · simp at h

private theorem range_next_u32_ge {iter : core.ops.range.Range U32}
    (hge : iter.«end».val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (none, iter) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.cmp.impls.PartialOrdU32.lt
  simp [Nat.not_lt.mpr hge]

private theorem range_next_u32_lt {iter iter1 : core.ops.range.Range U32} {o : Option U32}
    (hlt : iter.start.val < iter.«end».val)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (o, iter1)) :
    ∃ nxt : U32, o = some iter.start ∧ iter1 = { start := nxt, «end» := iter.«end» } ∧
      nxt.val = iter.start.val + 1 := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.cmp.impls.PartialOrdU32.lt
    core.clone.CloneU32 core.clone.impls.CloneU32.clone at h
  simp only [hlt, decide_true, ↓reduceIte, bind_ok] at h
  obtain ⟨nxtOpt, hnxtOpt, h⟩ := bind_eq_ok h
  cases nxtOpt with
  | none => simp at h
  | some nxt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨nxt, rfl, rfl, ?_⟩
    unfold core.iter.range.UScalarStep.forward_checked at hnxtOpt
    split at hnxtOpt
    · have heq := Option.some.inj (Result.ok_injective hnxtOpt)
      subst heq
      rfl
    · cases Option.some_ne_none _ (Result.ok_injective hnxtOpt).symm


/-- The compiler passes the untouched engine fields through each iteration.
Only the store, cursor and range change in the chain traversal. -/
private abbrev copyChain (e : nbe.Engine) (scratch : Bool)
    (parent : nbe.EnvId) (value : nbe.V) (hash : U32) (slot : Usize)
    (p : nbe.EnvNode) (len : U32) (base : nbe.EnvId) (bn : nbe.EnvNode)
    (run : U32) (id : nbe.EnvId) (start limit : U32)
    (iter : core.ops.range.Range U32) (s : nbe.Store) (cur : nbe.EnvId) :=
  nbe.Engine.extend_inner_loop iter e.t e.env e.context s e.params e.locals
    e.local_binders e.local_infer e.local_eval e.local_values e.scope e.unsafe_
    e.known e.config e.string_expansion_supported e.eager e.native e.wanted e.d e.depth
    e.depth_limit e.budget e.admission e.in_whnf e.first_trial_env e.trial_evals
    e.region_at e.region e.dropped_whnf_fps e.region_subst_keys e.closures e.probe
    e.aborted e.failure scratch parent value hash slot slot p len base bn run id
    start cur (toStr "environment length overflow") limit

/-- `extend_inner_loop` walks `k` steps along a `cons`-chain from `cur` to `baseId`,
appending the `k` encountered `n.value` handles to `s.frame_values`.
In any reader `R'` whose `envs` extends `s.envs`, whenever `cur` reads as `σ`,
those `k` handles read as the top `k` cells of `σ` and `baseId` reads as the tail. -/
private theorem extend_loop_spec
    {e : nbe.Engine} {scratch : Bool} {parent : nbe.EnvId} {value : nbe.V}
    {hash : U32} {slot : Usize} {p en : nbe.EnvNode} {len : U32} {base : nbe.EnvId}
    {node en1 : nbe.EnvNode} {run : U32} {id : nbe.EnvId} {start limit : U32}
    {baseId : nbe.EnvId} {bn : Rd.EnvCore} {env : env.Environment} :
    ∀ (k : Nat) (iter : core.ops.range.Range U32) (s s' : nbe.Store) (cur : nbe.EnvId)
      (cn : Rd.EnvCore),
      iter.start.val + k = iter.«end».val →
      EnvChainOK ⟨s, env⟩ →
      (⟨s, env⟩ : Rd).envAt baseId = some bn →
      (⟨s, env⟩ : Rd).envAt cur = some cn →
      (k = 0 → cur = baseId) →
      (0 < k → cn.frame_start = nbe.NONE ∧ cn.len.val = bn.len.val + k ∧ cn.base = baseId) →
      copyChain e scratch parent value hash slot p len base node run id start limit
        iter s cur = ok (s', en, en1) →
      en = p ∧ en1 = node ∧
      ∃ vs : List nbe.V,
        vs.length = k ∧
        s' = { s with frame_values := s'.frame_values } ∧
        s'.frame_values.val = s.frame_values.val ++ vs ∧
        ∀ (R' : Rd), (∀ e x, (⟨s, env⟩ : Rd).envAt e = some x → R'.envAt e = some x) →
          (∀ j v, vs[j]? = some v → EnvHasCell R' cur j v) ∧
          (∀ j v, EnvHasCell R' baseId j v → EnvHasCell R' cur (j + k) v) ∧
          ∀ σ, EnvRep R' cur σ →
            ∃ (vals : List CVal) (g : Option (Assign → Assign)) (tail : List (Option CVal)),
              vals.length = k ∧
              σ.cells = vals.map some ++ tail ∧
              (∀ (i : Nat) (hi1 : i < vs.length) (hi2 : i < vals.length),
                ReadsVal R' (vs[i]'hi1) (vals[i]'hi2)) ∧
              EnvRep R' baseId (.mk g tail) := by
  intro k
  induction k with
  | zero =>
    intro iter s s' cur cn hk _ _ _ hcur0 _ h
    rw [copyChain, nbe.Engine.extend_inner_loop.eq_def] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    rw [range_next_u32_ge (by omega)] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    refine ⟨rfl, rfl, [], rfl, rfl, by simp, fun R' _ => ⟨fun _ _ h0 => by simp at h0,
      fun j v hv => by rw [hcur0 rfl]; simpa using hv, fun σ hσ => ?_⟩⟩
    obtain ⟨f, cells⟩ := σ
    rw [hcur0 rfl] at hσ
    exact ⟨[], f, cells, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), hσ⟩
  | succ k ih =>
    intro iter s s' cur cn hk hch hbn hcur _ hpos h
    obtain ⟨hcf, hclen, hcbase⟩ := hpos (Nat.succ_pos k)
    rw [copyChain, nbe.Engine.extend_inner_loop.eq_def] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨nxt, rfl, rfl, hnxtVal⟩ := range_next_u32_lt (by omega) hnext
    obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
    simp only [lift] at hi0
    cases Result.ok_injective hi0
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    rw [alloc.vec.Vec.index_slice_index] at hn
    unfold alloc.vec.Vec.index_usize at hn
    split at hn
    · simp at hn
    · rename_i hnGet
      cases Result.ok_injective hn
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hnGet
      have hcurEq : Rd.EnvCore.ofNode n = cn := by
        have : (⟨s, env⟩ : Rd).envAt cur = some (Rd.EnvCore.ofNode n) := by
          simp [Rd.envAt, hnGet]
        rw [hcur] at this
        exact Option.some.inj this.symm
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      have hv1Val : v1.val = s.frame_values.val ++ [n.value] := vec_push_val hv1
      have hne0 : cn.len ≠ 0#u32 := by
        intro h0; rw [h0] at hclen; change 0 = bn.len.val + (k + 1) at hclen; omega
      obtain ⟨bn', hbn', _, _, hpar⟩ := hch cur cn hcur hcf hne0
      rw [hcbase, hbn] at hbn'
      cases hbn'
      have hnp : n.parent = cn.parent := congrArg Rd.EnvCore.parent hcurEq
      have hnv : n.value = cn.value := congrArg Rd.EnvCore.value hcurEq
      have hparAt : ∃ pn', (⟨s, env⟩ : Rd).envAt n.parent = some pn' ∧
          (k = 0 → n.parent = baseId) ∧
          (0 < k → pn'.frame_start = nbe.NONE ∧ pn'.len.val = bn.len.val + k ∧ pn'.base = baseId) := by
        rw [hnp]
        rcases hpar with ⟨hpb, hlen1⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
        · rw [hpb, hcbase]
          exact ⟨bn, hbn, fun _ => rfl, fun hkp => by omega⟩
        · exact ⟨pn, hpn, fun hk0 => by omega, fun _ => ⟨hpf, by omega, by rw [hpb, hcbase]⟩⟩
      obtain ⟨pn', hpn', hk0, hkpos⟩ := hparAt
      have hs1Ch : EnvChainOK ⟨{ s with frame_values := v1 }, env⟩ :=
        hch.mono_same_envs rfl
      obtain ⟨same, same1, vsRest, hvsLen, hs'Eq, hfv', hrep⟩ :=
        ih { start := nxt, «end» := iter.«end» } { s with frame_values := v1 } s'
          n.parent pn' (by dsimp only; omega) hs1Ch hbn hpn' hk0 hkpos h
      refine ⟨same, same1, n.value :: vsRest, by simp [hvsLen], ?_, ?_, ?_⟩
      · rw [hs'Eq]
      · rw [hfv', hv1Val, List.append_assoc, List.singleton_append]
      · intro R' henvsR'
        have hcurR' : R'.envAt cur = some cn := henvsR' _ _ hcur
        obtain ⟨hcellRest, hliftRest, hrepRest⟩ := hrep R' henvsR'
        refine ⟨fun j v hj => ?_, fun j v hj => ?_, fun σ hσ => ?_⟩
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            rw [← hj, hnv]
            exact .consZero hcurR' hcf hne0
          | succ j =>
            simp only [List.getElem?_cons_succ] at hj
            exact .consSucc hcurR' hcf hne0 (hnp ▸ hcellRest j v hj)
        · exact .consSucc hcurR' hcf hne0 (hnp ▸ hliftRest j v hj)
        · cases hσ with
          | root he _ hl _ =>
            rw [hcurR'] at he; cases he; exact absurd hl hne0
          | dense he hf _ _ _ _ _ _ _ =>
            rw [hcurR'] at he; cases he; exact absurd hcf hf
          | frame he hf _ _ _ _ _ _ _ _ _ =>
            rw [hcurR'] at he; cases he; exact absurd hcf hf
          | chain he hf _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hcurR'] at he; cases he; exact absurd hcf hf
          | @cons _ _ _ g a cells he _ _ _ ha hparRep =>
            rw [hcurR'] at he; cases he
            rw [← hnp] at hparRep
            obtain ⟨valsRest, g0, tail, hvalsLen, hcellsEq, hreadsRest, hbaseRep⟩ :=
              hrepRest (.mk g cells) hparRep
            refine ⟨a :: valsRest, g0, tail, by simp [hvalsLen], ?_, ?_, hbaseRep⟩
            · change some a :: cells = some a :: (valsRest.map some ++ tail)
              exact congrArg (some a :: ·) hcellsEq
            · intro i hi1 hi2
              cases i with
              | zero =>
                change ReadsVal R' n.value a
                rw [hnv]; exact ha
              | succ i =>
                exact hreadsRest i (by simpa using hi1) (by simpa using hi2)

/-- The `extend` index comparison closure extracts `(parent, value)` from a hit node. -/
private theorem extend_index_match {envs parent value handle}
    (compared : nbe.Engine.extend_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (envs, parent, value) handle = ok true) :
    ∃ node, envs.val[handle.val]? = some node ∧ node.parent = parent ∧ node.value = value := by
  unfold nbe.Engine.extend_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call at compared
  simp only [lift, bind_ok] at compared
  obtain ⟨node, selected, compared⟩ := bind_eq_ok compared
  rw [alloc.vec.Vec.index_slice_index] at selected
  unfold alloc.vec.Vec.index_usize at selected
  split at selected
  · simp at selected
  · rename_i hget
    cases Result.ok_injective selected
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
    simp only [nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq, nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at compared
    split at compared
    · rename_i parentEq
      have parentEq' : node.parent = parent := of_decide_eq_true parentEq
      have valueEq := of_decide_eq_true (Result.ok_injective compared)
      exact ⟨node, hget, parentEq', valueEq⟩
    · cases Result.ok_injective compared


/-- Both tables index the same environment arena. Only the selected table
may change. A prefix hit can bypass the scratch probe altogether. -/
def ExtHas (e : nbe.Engine) (id : nbe.EnvId) : Prop :=
  EnvIndexHas e.s.extended id ∨
    ∃ f, e.region = some f ∧ EnvIndexHas f.scratch.extended id

def ExtOK (e : nbe.Engine) : Prop :=
  ∀ id, ExtHas e id →
    ∃ node, (EngineRd e).envAt id = some node ∧
      ∀ R' : Rd, StoreExtends (EngineRd e) R' →
        ∀ σ a, EnvRep R' node.parent σ → ReadsVal R' node.value a → EnvRep R' id (σ.push a)

theorem ExtOK.base {e} (h : ExtOK e) : ExtendedOK (EngineRd e) :=
  fun id mem => h id (.inl mem)

private abbrev ExtIndex := nbe.env_index.IdIndex nbe.EnvId

private def baseExt (e : nbe.Engine) (i : ExtIndex) :=
  if e.region.isSome then e.s.extended else i

private def frameExt (e : nbe.Engine) (i : ExtIndex) :=
  e.region.map fun f => { f with scratch := { f.scratch with extended := i } }

def ExtUpdate (e e' : nbe.Engine) : Prop :=
  ∃ i, IdIndexReady i ∧ e'.s.extended = baseExt e i ∧ e'.region = frameExt e i

theorem ExtUpdate.base {e e'} (h : ExtUpdate e e') (ready : IdIndexReady e.s.extended) :
    IdIndexReady e'.s.extended := by
  obtain ⟨i, hi, eq, _⟩ := h
  rw [eq, baseExt]
  split <;> assumption

theorem ExtUpdate.scratch {e e'} (h : ExtUpdate e e') :
    ∀ f, e'.region = some f → IdIndexReady f.scratch.extended := by
  obtain ⟨i, hi, _, eq⟩ := h
  intro f active
  rw [eq] at active
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp active
  exact hi

private theorem extHas_update {e e' : nbe.Engine} {i : ExtIndex}
    (stored : e'.s.extended = baseExt e i) (frame : e'.region = frameExt e i)
    (x : nbe.EnvId) (mem : ExtHas e' x) : ExtHas e x ∨ EnvIndexHas i x := by
  rcases mem with mem | ⟨f, active, mem⟩
  · rw [stored, baseExt] at mem
    split at mem
    · exact .inl (.inl mem)
    · exact .inr mem
  · rw [frame] at active
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp active
    exact .inr mem

private theorem ext_insert {e : nbe.Engine} {i i' : ExtIndex} {r : nbe.EnvId}
    (sub : ∀ x, EnvIndexHas i x → ExtHas e x)
    (entries : ∀ x, EnvIndexHas i' x → EnvIndexHas i x ∨ x = r)
    {e' : nbe.Engine} (stored : e'.s.extended = baseExt e i')
    (frame : e'.region = frameExt e i') (x : nbe.EnvId) (mem : ExtHas e' x) :
    x = r ∨ ExtHas e x := by
  rcases extHas_update stored frame x mem with old | new
  · exact .inr old
  rcases entries x new with old | same
  · exact .inr (sub x old)
  · exact .inl same

def ExtendPost (e : nbe.Engine) (parent : nbe.EnvId) (value : nbe.V)
    (σ : CEnv) (a : CVal) (r : nbe.EnvId) (e' : nbe.Engine) : Prop :=
  StoreExtends (EngineRd e) (EngineRd e') ∧
  ExtUpdate e e' ∧
  e'.s.envs.val.length ≤ U32.max ∧
  EnvChainOK (EngineRd e') ∧
  ExtOK e' ∧
  EnvRep (EngineRd e') r (σ.push a) ∧
  e' = { e with s := { e.s with envs := e'.s.envs, frame_values := e'.s.frame_values,
                                extended := e'.s.extended }, region := e'.region } ∧
  ((ExtHas e r ∧
    (∀ e0, ExtHas e' e0 → ExtHas e e0) ∧
    e'.s.envs = e.s.envs ∧ e'.s.frame_values = e.s.frame_values ∧
    ∃ nd, (EngineRd e).envAt r = some nd ∧ nd.parent = parent ∧ nd.value = value) ∨
   ((EngineRd e).envAt r = none ∧
    e.s.envs.val <+: e'.s.envs.val ∧
    (∀ e0, ExtHas e' e0 → e0 = r ∨ ExtHas e e0) ∧
    (∀ e0 nd, (EngineRd e').envAt e0 = some nd → e0 = r ∨ (EngineRd e).envAt e0 = some nd) ∧
    (∀ (e0 : nbe.EnvId) raw, e'.s.envs.val[e0.val]? = some raw →
      e.s.envs.val[e0.val]? = some raw ∨
      (raw.pruned = nbe.ROOT ∧
        (frameWord raw.link = nbe.NONE ∨ isDenseFrameWord (frameWord raw.link) = true))) ∧
    (∀ j v, EnvHasCell (EngineRd e') r j v →
      (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v) ∧
    ∃ nd, (EngineRd e').envAt r = some nd ∧ nd.parent = parent ∧ nd.value = value))

/-- Helper for the three `cons`-pushing exit paths of `nbe.Engine.extend`. -/
private theorem extend_cons_finish {e e' : nbe.Engine} {parent base_id i3 : nbe.EnvId}
    {value : nbe.V} {len : U32} {p1 : nbe.EnvNode} {bn : Rd.EnvCore} {σ : CEnv} {a : CVal}
    {ei : nbe.env_index.IdIndex nbe.EnvId} {slot : Usize} {hash : U32} {r : nbe.EnvId}
    (hp1Get : e.s.envs.val[parent.val]? = some p1)
    (hi3Val : i3.val = e.s.envs.val.length)
    (hi3Bound : i3.val < 2 ^ 30)
    (lenVal : len.val = p1.len.val + 1)
    (hbnGet : (EngineRd e).envAt base_id = some bn)
    (hbaseChoice : (base_id = parent ∧ (p1.len = 0#u32 ∨ frameWord p1.link ≠ nbe.NONE)) ∨
      (frameWord p1.link = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.link ∧
       bn.len.val < p1.len.val ∧ (bn.len = 0#u32 ∨ bn.frame_start ≠ nbe.NONE)))
    (hch : EnvChainOK (EngineRd e))
    (hext0 : ExtOK e)
    (hready : IdIndexReady ei)
    (hsub : ∀ handle, EnvIndexHas ei handle → ExtHas e handle)
    (hvac : ei.slots.val[slot.val]? = some 0#u32)
    (henv : EnvRep (EngineRd e) parent σ)
    (ha : ReadsVal (EngineRd e) value a)
    (h : (do
      let i5 := UScalar.wrapping_shl_IScalar p1.presence 1#i32
      let envs ← alloc.vec.Vec.push e.s.envs
        { p1 with parent := parent, value := value, len := len, link := base_id,
                  pruned := nbe.ROOT, presence := i5 ||| 1#u64 }
      let ei1 ← nbe.env_index.IdIndex.insert_at nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId ei slot hash i3
      ok (i3, { e with s := { e.s with envs := envs, extended := baseExt e ei1 }, region := frameExt e ei1 })) = ok (r, e')) :
    ExtendPost e parent value σ a r e' := by
  let i5 := UScalar.wrapping_shl_IScalar p1.presence 1#i32
  obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
  have henvs1Val : envs1.val = e.s.envs.val ++ [_] := vec_push_val henvs1
  obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have live : i3 ≠ 0#u32 := by
    intro eq
    have present := (List.getElem?_eq_some_iff.mp hp1Get).1
    rw [eq] at hi3Val
    change 0 = e.s.envs.val.length at hi3Val
    omega
  obtain ⟨hready1, hentries⟩ := id_index_insert_spec envIdCodec hready hvac live hei1
  have henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
      (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some x := by
    intro e0 x hx
    simp only [Rd.envAt, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨n, hn, rfl⟩ := hx
    have hlt : e0.val < e.s.envs.val.length := (List.getElem?_eq_some_iff.mp hn).1
    refine ⟨n, ?_, rfl⟩
    rw [henvs1Val, List.getElem?_append_left hlt]; exact hn
  have hstExt : StoreExtends (EngineRd e)
      (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) :=
    ⟨fun _ _ h => h, fun _ _ h => h, henvsExt, fun _ _ h => h, fun _ _ h => h,
     fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  have hbaseLt : base_id.val < 2 ^ 30 := by
    simp only [Rd.envAt, Option.map_eq_some_iff] at hbnGet
    obtain ⟨_, hbnRaw, _⟩ := hbnGet
    have hlt := (List.getElem?_eq_some_iff.mp hbnRaw).1
    omega
  have hbaseFw : frameWord base_id = nbe.NONE := frameWord_of_lt hbaseLt
  have hnewAt : (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt i3 =
      some ⟨parent, value, len, p1.subst, nbe.NONE, base_id, i5 ||| 1#u64⟩ := by
    simp only [Rd.envAt, henvs1Val, hi3Val, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Rd.EnvCore.ofNode, hbaseFw]; rfl
  have hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1) := by
    simp [Rd.envAt, hp1Get]
  have hpushAny : ∀ (R' : Rd), StoreExtends
      (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) R' →
      ∀ σ' a', EnvRep R' parent σ' → ReadsVal R' value a' → EnvRep R' i3 (σ'.push a') := by
    intro R' hx' σ' a' hσ' ha'
    obtain ⟨pn, hpn, hsub, hplen⟩ := hσ'.nodeOpt
    have hp1R' : R'.envAt parent = some (Rd.EnvCore.ofNode p1) := hx'.envs _ _ (henvsExt _ _ hp1At)
    rw [hp1R'] at hpn; cases hpn
    obtain ⟨g, cells⟩ := σ'
    simp only [CEnv.cells] at hplen
    change p1.len.val = cells.length at hplen
    exact .cons (hx'.envs _ _ hnewAt) rfl (by change len.val = cells.length + 1; omega) hsub ha' hσ'
  have hch1 : EnvChainOK (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    intro e0 nd he0 hf0 hl0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      obtain ⟨bn0, hbn0, h1, h2, h3⟩ := hch e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw]) hf0 hl0
      refine ⟨bn0, henvsExt _ _ hbn0, h1, h2, ?_⟩
      rcases h3 with h3l | ⟨pn0, hpn0, h4, h5, h6, h7⟩
      · exact .inl h3l
      · exact .inr ⟨pn0, henvsExt _ _ hpn0, h4, h5, h6, h7⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have h0 : e0.val - e.s.envs.val.length = 0 := by
        have hlen := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_singleton] at hlen; omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      refine ⟨bn, henvsExt _ _ hbnGet, ?_, ?_, ?_⟩
      · rcases hbaseChoice with ⟨rfl, _⟩ | ⟨_, _, _, hltp, _⟩
        · rw [hp1At] at hbnGet; cases hbnGet; change p1.len.val < len.val; omega
        · change bn.len.val < len.val; omega
      · rcases hbaseChoice with ⟨rfl, hbr⟩ | ⟨_, _, _, _, hbr⟩
        · rw [hp1At] at hbnGet; cases hbnGet; exact hbr
        · exact hbr
      · rcases hbaseChoice with ⟨rfl, _⟩ | ⟨hpf, _, rfl, hltp, _⟩
        · rw [hp1At] at hbnGet; cases hbnGet
          exact .inl ⟨rfl, by change p1.len.val + 1 = len.val; omega⟩
        · exact .inr ⟨Rd.EnvCore.ofNode p1, henvsExt _ _ hp1At, hpf, hltp,
            by change p1.len.val + 1 = len.val; omega, rfl⟩
  have hext1 : ExtOK ( { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    intro e0 he0
    rcases ext_insert hsub hentries rfl rfl e0 he0 with rfl | hold
    · exact ⟨_, hnewAt, hpushAny⟩
    · obtain ⟨nd, hnd, hp⟩ := hext0 e0 hold
      exact ⟨nd, henvsExt _ _ hnd, fun R' hx' => hp R' (hstExt.trans hx')⟩
  have hnewAtOnly : ∀ e0 nd,
      (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some nd →
      e0 = i3 ∨ (EngineRd e).envAt e0 = some nd := by
    intro e0 nd he0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      exact .inr (by simp [Rd.envAt, hraw])
    · have hlen := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_append, List.length_singleton] at hlen
      exact .inl (UScalar.eq_of_val_eq (by omega))
  have hnewCell : ∀ j v,
      EnvHasCell (EngineRd { e with s := { e.s with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) i3 j v →
      (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v := by
    intro j v hc
    cases hc with
    | consZero he0 _ _ =>
      rw [hnewAt] at he0; cases he0; exact .inl ⟨rfl, rfl⟩
    | consSucc he0 _ _ hpar =>
      rw [hnewAt] at he0; cases he0
      exact .inr ⟨_, rfl, hpar.back_of_envRep hstExt henv⟩
    | dense he0 hf _ _ _ => rw [hnewAt] at he0; cases he0; exact absurd rfl hf
    | frame he0 hf _ _ _ _ _ => rw [hnewAt] at he0; cases he0; exact absurd rfl hf
    | chain he0 hf _ _ _ _ _ => rw [hnewAt] at he0; cases he0; exact absurd rfl hf
  refine ⟨hstExt, ⟨ei1, hready1, rfl, rfl⟩, ?_, hch1, hext1, hpushAny _ (.refl _) σ a (henv.mono hstExt) (ha.mono hstExt), rfl,
    .inr ⟨by simp [Rd.envAt, List.getElem?_eq_none (by omega : e.s.envs.val.length ≤ i3.val)],
      ⟨_, henvs1Val.symm⟩, ext_insert hsub hentries rfl rfl,
      hnewAtOnly,
      fun e0 raw hraw => by
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < e.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlen := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlen
          have h0 : e0.val - e.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw; exact .inr ⟨rfl, .inl hbaseFw⟩,
      hnewCell, _, hnewAt, rfl, rfl⟩⟩
  rw [henvs1Val, List.length_append, List.length_singleton, ← hi3Val]
  exact le_u32_max_of_lt_2_30 hi3Bound

private theorem extend_dense_pos_pushAny {e : nbe.Engine} {s1 : nbe.Store}
    {parent base_id i3 : nbe.EnvId} {value : nbe.V} {len run start : U32}
    {p1 base_node : nbe.EnvNode}
    {ei ei1 : nbe.env_index.IdIndex nbe.EnvId}
    {v1 v2 : alloc.vec.Vec nbe.V} {envs1 : alloc.vec.Vec nbe.EnvNode}
    {vsMid : List nbe.V} {i15 : Usize}
    (hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1))
    (hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node))
    (lenVal : len.val = p1.len.val + 1)
    (hbaseLen : base_node.len.val ≤ p1.len.val)
    (hrunVal : run.val = p1.len.val - base_node.len.val)
    (hstartLen : start.val = e.s.frame_values.val.length)
    (hvsMidLen : vsMid.length = run.val)
    (hbnGt0 : 0 < base_node.len.val)
    (hbnDense : isDenseFrameWord (frameWord base_node.link) = true)
    (hi15Val : i15.val = ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + base_node.len.val)
    (hbound15 : i15.val ≤ s1.frame_values.val.length)
    (hv2Val : v2.val = s1.frame_values.val ++
      (s1.frame_values.val.drop ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
        (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val))
    (hdenseWord : (start ||| DENSE_FRAME_MASK) ≠ nbe.NONE ∧
      isDenseFrameWord (start ||| DENSE_FRAME_MASK) = true ∧
      DENSE_FRAME_MASK.val ≤ (start ||| DENSE_FRAME_MASK).val ∧
      (start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val = start.val)
    (denseFit : (start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val + len.val < DENSE_FRAME_MASK.val ∧
      len.val < 2 ^ 30)
    (hfvTotal : v2.val = e.s.frame_values.val ++ (value :: vsMid) ++
      ((s1.frame_values.val.drop ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
        (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val)))
    (henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
      (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some x)
    (hnewAt : (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt i3 =
      some ⟨parent, value, len, p1.subst, start ||| DENSE_FRAME_MASK, start ||| DENSE_FRAME_MASK, scope_backend.ALL_VARIABLES⟩)
    (hmidRep : ∀ (R : Rd),
      (∀ e0 x, (⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ : Rd).envAt e0 = some x → R.envAt e0 = some x) →
      (∀ j v, vsMid[j]? = some v → EnvHasCell R parent j v) ∧
      (∀ j v, EnvHasCell R base_id j v → EnvHasCell R parent (j + run.val) v) ∧
      (∀ σ0, EnvRep R parent σ0 →
        ∃ (valsMid : List CVal), ∃ g0 tail, valsMid.length = run.val ∧
          σ0.cells = valsMid.map some ++ tail ∧
          (∀ j (hj1 : j < vsMid.length) (hj2 : j < valsMid.length), ReadsVal R (vsMid[j]'hj1) (valsMid[j]'hj2)) ∧
          EnvRep R base_id (.mk g0 tail))) :
    ∀ (R' : Rd), StoreExtends
      (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }) R' →
      ∀ σ' a', EnvRep R' parent σ' → ReadsVal R' value a' → EnvRep R' i3 (σ'.push a') := by
  intro R' hx' σ' a' hσ' ha'
  obtain ⟨pn, hpn, hsub, _⟩ := hσ'.nodeOpt
  have hp1R' : R'.envAt parent = some (Rd.EnvCore.ofNode p1) := hx'.envs _ _ (henvsExt _ _ hp1At)
  rw [hp1R'] at hpn; cases hpn
  have henvsForMid : ∀ e0 x, (⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ : Rd).envAt e0 = some x →
      R'.envAt e0 = some x := fun e0 x hx => hx'.envs _ _ (henvsExt _ _ hx)
  obtain ⟨_, _, hmidRepR'⟩ := hmidRep R' henvsForMid
  obtain ⟨valsMid, g0, tail, hvalsMidLen, hcellsEq, hreadsMid, hbaseRep⟩ :=
    hmidRepR' σ' hσ'
  have hbnR' : R'.envAt base_id = some (Rd.EnvCore.ofNode base_node) :=
    hx'.envs _ _ (henvsExt _ _ hbnAt)
  cases hbaseRep with
  | root he _ hl _ =>
    rw [hbnR'] at he; cases he
    change base_node.len = 0#u32 at hl; rw [hl] at hbnGt0; cases hbnGt0
  | cons he hf _ _ _ _ =>
    rw [hbnR'] at he; cases he
    change (frameWord base_node.link) = nbe.NONE at hf
    simp [isDenseFrameWord, hf] at hbnDense
  | frame he _ hd _ _ _ _ _ _ _ _ =>
    rw [hbnR'] at he; cases he
    change isDenseFrameWord (frameWord base_node.link) = false at hd
    rw [hbnDense] at hd; cases hd
  | chain he _ hd _ _ _ _ _ _ _ _ _ _ =>
    rw [hbnR'] at he; cases he
    change isDenseFrameWord (frameWord base_node.link) = false at hd
    rw [hbnDense] at hd; cases hd
  | @dense _ _ _ vsBase valsBase he _ _ hgeBase _ hvsBaseLen hlenBase hvalsBase hreadsBase =>
    rw [hbnR'] at he; cases he
    change vsBase.length = base_node.len.val at hvsBaseLen
    have hbstartEq : ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val =
        (frameWord base_node.link).val - DENSE_FRAME_MASK.val :=
      dense_word_clear_mask hgeBase
    have hbaseSliceLen : ((s1.frame_values.val.drop
        ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
        (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val)).length = base_node.len.val := by
      rw [List.length_take, List.length_drop]; omega
    have hbaseSliceAt : ∀ (j : Nat) (hj : j < base_node.len.val),
        ((s1.frame_values.val.drop
          ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
          (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val))[j]? =
        some (vsBase[j]'(by omega)) := by
      intro j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
      have hR'val : denseFrameValue R'.s (frameWord base_node.link) j = some (vsBase[j]'(by omega)) :=
        hvalsBase j (by omega)
      have hltS1 : ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j < s1.frame_values.val.length := by
        omega
      have hs1Some : s1.frame_values.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j]? =
          some (s1.frame_values.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j]'hltS1) :=
        List.getElem?_eq_getElem hltS1
      have hv2At : v2.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j]? =
          some (s1.frame_values.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j]'hltS1) := by
        rw [hv2Val, List.getElem?_append_left hltS1]; exact hs1Some
      have hR'At : R'.s.frame_values.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j]? =
          some (s1.frame_values.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + j]'hltS1) :=
        hx'.frame_values _ _ hv2At
      simp only [denseFrameValue] at hR'val
      rw [← hbstartEq] at hR'val
      rw [hR'val] at hR'At
      exact congrArg some (Option.some.inj hR'At).symm
    let vsAll : List nbe.V := (value :: vsMid) ++ vsBase
    let valsAll : List CVal := (a' :: valsMid) ++ valsBase
    have hvsAllLen : vsAll.length = len.val := by
      simp only [vsAll, List.length_append, List.length_cons, hvsMidLen, hvsBaseLen]; omega
    have hvalsAllLen : vsAll.length = valsAll.length := by
      simp only [vsAll, valsAll, List.length_append, List.length_cons, hvsMidLen, hvalsMidLen, hlenBase]
    have hσPushEq : σ'.push a' = .mk σ'.substOpt (valsAll.map some) := by
      obtain ⟨fσ, cellsσ⟩ := σ'
      change CEnv.mk fσ (some a' :: cellsσ) = CEnv.mk fσ (((a' :: valsMid) ++ valsBase).map some)
      simp only [CEnv.cells] at hcellsEq
      rw [hcellsEq, List.map_append, List.map_cons, List.cons_append]
    rw [hσPushEq]
    refine .dense (hx'.envs _ _ hnewAt) hdenseWord.1 hdenseWord.2.1 hdenseWord.2.2.1
      hsub hvsAllLen hvalsAllLen ?_ ?_ denseFit
    · intro j hj
      apply hx'.frame_values
      change v2.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? = some (vsAll[j]'hj)
      rw [hdenseWord.2.2.2, hstartLen, hfvTotal, List.append_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      by_cases hjMid : j < (value :: vsMid).length
      · rw [List.getElem?_append_left hjMid]
        have hj1 : j < (value :: vsMid).length := hjMid
        rw [List.getElem?_eq_getElem hj1]
        congr 1
        exact (List.getElem_append_left hj1).symm
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hjMid)]
        have hj2 : j - (value :: vsMid).length < base_node.len.val := by
          have h1 : vsAll.length = (value :: vsMid).length + base_node.len.val := by
            simp only [vsAll, List.length_append, hvsBaseLen]
          omega
        have heq := hbaseSliceAt (j - (value :: vsMid).length) hj2
        rw [heq]; congr 1
        exact (List.getElem_append_right (Nat.le_of_not_lt hjMid)).symm
    · intro j hj
      cases j with
      | zero => exact ha'
      | succ j =>
        by_cases hjMid : j < vsMid.length
        · have h1 : vsAll[j + 1]'hj = vsMid[j]'hjMid := by
            simp only [vsAll, List.cons_append, List.getElem_cons_succ]
            exact List.getElem_append_left hjMid
          have h2 : valsAll[j + 1]'(hvalsAllLen ▸ hj) = valsMid[j]'(by omega) := by
            simp only [valsAll, List.cons_append, List.getElem_cons_succ]
            exact List.getElem_append_left (by omega)
          rw [h1, h2]
          exact hreadsMid j hjMid (by omega)
        · have h1 : vsAll[j + 1]'hj = vsBase[j - vsMid.length]'(by
              simp only [vsAll, List.length_cons, List.length_append] at hj; omega) := by
            simp only [vsAll, List.cons_append, List.getElem_cons_succ]
            exact List.getElem_append_right (Nat.le_of_not_lt hjMid)
          have h2 : valsAll[j + 1]'(hvalsAllLen ▸ hj) = valsBase[j - vsMid.length]'(by
              simp only [vsAll, List.length_cons, List.length_append, hvsMidLen, hvsBaseLen] at hj
              omega) := by
            simp only [valsAll, List.cons_append, List.getElem_cons_succ]
            have hge : valsMid.length ≤ j := by omega
            simpa [hvsMidLen, hvalsMidLen] using List.getElem_append_right hge
          rw [h1, h2]
          exact hreadsBase (j - vsMid.length) (by
            simp only [vsAll, List.length_cons, List.length_append] at hj; omega)

private theorem extend_dense_pos_newCell {e : nbe.Engine} {s1 : nbe.Store}
    {parent base_id i3 : nbe.EnvId} {value : nbe.V} {len run start : U32}
    {p1 base_node : nbe.EnvNode} {σ : CEnv}
    {ei ei1 : nbe.env_index.IdIndex nbe.EnvId}
    {v1 v2 : alloc.vec.Vec nbe.V} {envs1 : alloc.vec.Vec nbe.EnvNode}
    {vsMid : List nbe.V} {i15 : Usize}
    (hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node))
    (lenVal : len.val = p1.len.val + 1)
    (hbaseLen : base_node.len.val ≤ p1.len.val)
    (hrunVal : run.val = p1.len.val - base_node.len.val)
    (henv : EnvRep (EngineRd e) parent σ)
    (hstartLen : start.val = e.s.frame_values.val.length)
    (hv1Val : v1.val = e.s.frame_values.val ++ [value])
    (hvsMidLen : vsMid.length = run.val)
    (hs1Fv : s1.frame_values.val = v1.val ++ vsMid)
    (hbnGt0 : 0 < base_node.len.val)
    (hbnDense : isDenseFrameWord (frameWord base_node.link) = true)
    (hi15Val : i15.val = ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + base_node.len.val)
    (hbound15 : i15.val ≤ s1.frame_values.val.length)
    (hdenseWord : (start ||| DENSE_FRAME_MASK) ≠ nbe.NONE ∧
      isDenseFrameWord (start ||| DENSE_FRAME_MASK) = true ∧
      DENSE_FRAME_MASK.val ≤ (start ||| DENSE_FRAME_MASK).val ∧
      (start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val = start.val)
    (hfvTotal : v2.val = e.s.frame_values.val ++ (value :: vsMid) ++
      ((s1.frame_values.val.drop ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
        (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val)))
    (hnewAt : (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt i3 =
      some ⟨parent, value, len, p1.subst, start ||| DENSE_FRAME_MASK, start ||| DENSE_FRAME_MASK, scope_backend.ALL_VARIABLES⟩)
    (hmidRep : ∀ (R : Rd),
      (∀ e0 x, (⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ : Rd).envAt e0 = some x → R.envAt e0 = some x) →
      (∀ j v, vsMid[j]? = some v → EnvHasCell R parent j v) ∧
      (∀ j v, EnvHasCell R base_id j v → EnvHasCell R parent (j + run.val) v) ∧
      (∀ σ0, EnvRep R parent σ0 →
        ∃ (valsMid : List CVal), ∃ g0 tail, valsMid.length = run.val ∧
          σ0.cells = valsMid.map some ++ tail ∧
          (∀ j (hj1 : j < vsMid.length) (hj2 : j < valsMid.length), ReadsVal R (vsMid[j]'hj1) (valsMid[j]'hj2)) ∧
          EnvRep R base_id (.mk g0 tail))) :
    ∀ j v, EnvHasCell (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }) i3 j v →
      (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v := by
  intro j v hc
  cases hc with
  | consZero he0 hf _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
  | consSucc he0 hf _ _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
  | frame he0 _ hd _ _ _ _ =>
    rw [hnewAt] at he0; cases he0
    have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
  | chain he0 _ hd _ _ _ _ =>
    rw [hnewAt] at he0; cases he0
    have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
  | dense he0 _ _ hltJ hfvJ =>
    rw [hnewAt] at he0; cases he0
    change j < len.val at hltJ
    change v2.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? = some v at hfvJ
    rw [hdenseWord.2.2.2, hstartLen, hfvTotal, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hfvJ
    obtain ⟨hmidCellE, hmidLiftE, hmidRepE⟩ := hmidRep (EngineRd e) (fun _ _ hx => hx)
    cases j with
    | zero =>
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hfvJ
      exact .inl ⟨rfl, hfvJ.symm⟩
    | succ j =>
      refine .inr ⟨j, rfl, ?_⟩
      simp only [List.cons_append, List.getElem?_cons_succ] at hfvJ
      by_cases hjMid : j < vsMid.length
      · rw [List.getElem?_append_left hjMid] at hfvJ
        exact hmidCellE j v hfvJ
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hjMid)] at hfvJ
        obtain ⟨_, _, _, _, _, _, hbaseRepE⟩ := hmidRepE σ henv
        cases hbaseRepE with
        | root heB _ hlB _ =>
          rw [hbnAt] at heB; cases heB
          change base_node.len = 0#u32 at hlB; rw [hlB] at hbnGt0; cases hbnGt0
        | cons heB hfB _ _ _ _ =>
          rw [hbnAt] at heB; cases heB
          change (frameWord base_node.link) = nbe.NONE at hfB
          simp [isDenseFrameWord, hfB] at hbnDense
        | frame heB _ hdB _ _ _ _ _ _ _ _ =>
          rw [hbnAt] at heB; cases heB
          change isDenseFrameWord (frameWord base_node.link) = false at hdB
          rw [hbnDense] at hdB; cases hdB
        | chain heB _ hdB _ _ _ _ _ _ _ _ _ _ =>
          rw [hbnAt] at heB; cases heB
          change isDenseFrameWord (frameWord base_node.link) = false at hdB
          rw [hbnDense] at hdB; cases hdB
        | @dense _ _ _ vsBase _ heB hfB _ hgeBase _ hvsBaseLen _ hfvBase _ =>
          rw [hbnAt] at heB; cases heB
          change vsBase.length = base_node.len.val at hvsBaseLen
          have hbstartEq : ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val =
              (frameWord base_node.link).val - DENSE_FRAME_MASK.val :=
            dense_word_clear_mask hgeBase
          have hjBase : j - vsMid.length < base_node.len.val := by omega
          have hltDrop : ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + (j - vsMid.length) <
              s1.frame_values.val.length := by omega
          rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
            List.getElem_take, List.getElem_drop, Option.some.injEq] at hfvJ
          have hfvE : denseFrameValue e.s (frameWord base_node.link) (j - vsMid.length) =
              some (vsBase[j - vsMid.length]'(by omega)) :=
            hfvBase (j - vsMid.length) (by omega)
          have hfvS1 : s1.frame_values.val[((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + (j - vsMid.length)]? =
              some (vsBase[j - vsMid.length]'(by omega)) := by
            simp only [denseFrameValue] at hfvE
            rw [← hbstartEq] at hfvE
            have hltE : ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + (j - vsMid.length) <
                e.s.frame_values.val.length := (List.getElem?_eq_some_iff.mp hfvE).1
            rw [hs1Fv, hv1Val, List.append_assoc, List.getElem?_append_left hltE]
            exact hfvE
          rw [List.getElem?_eq_getElem hltDrop, Option.some.injEq] at hfvS1
          have hvEq : v = vsBase[j - vsMid.length]'(by omega) := hfvJ.symm.trans hfvS1
          have hbaseCell : EnvHasCell (EngineRd e) base_id (j - vsMid.length) v :=
            .dense hbnAt hfB hbnDense hjBase (hvEq ▸ hfvE)
          have hparCell := hmidLiftE (j - vsMid.length) v hbaseCell
          have hjEq : j - vsMid.length + run.val = j := by omega
          rwa [hjEq] at hparCell

private theorem extend_dense_pos_finish {e e' : nbe.Engine} {s1 : nbe.Store}
    {parent base_id i3 : nbe.EnvId} {value : nbe.V} {len run start : U32}
    {p1 base_node : nbe.EnvNode} {σ : CEnv} {a : CVal}
    {ei : nbe.env_index.IdIndex nbe.EnvId} {slot : Usize} {hash : U32} {r : nbe.EnvId}
    {v1 : alloc.vec.Vec nbe.V} {vsMid : List nbe.V}
    (hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1))
    (hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node))
    (hi3Val : i3.val = e.s.envs.val.length)
    (hi3Bound : i3.val < 2 ^ 30)
    (hi3Live : i3 ≠ 0#u32)
    (lenVal : len.val = p1.len.val + 1)
    (hbaseLen : base_node.len.val ≤ p1.len.val)
    (hrunVal : run.val = p1.len.val - base_node.len.val)
    (hch : EnvChainOK (EngineRd e))
    (hext0 : ExtOK e)
    (hready1 : IdIndexReady ei)
    (hsub : ∀ handle, EnvIndexHas ei handle → ExtHas e handle)
    (hres : ei.slots.val[slot.val]? = some 0#u32)
    (henv : EnvRep (EngineRd e) parent σ)
    (ha : ReadsVal (EngineRd e) value a)
    (usizeRoom : 2 ^ 32 - 1 ≤ Usize.max)
    (hbaseDenseOrZero : base_node.len = 0#u32 ∨ isDenseFrameWord (frameWord base_node.link) = true)
    (hfitsNat : e.s.frame_values.val.length + (p1.len.val + 1) < 2 ^ 30)
    (hstartLen : start.val = e.s.frame_values.val.length)
    (hv1Val : v1.val = e.s.frame_values.val ++ [value])
    (hvsMidLen : vsMid.length = run.val)
    (hs1Eq : s1 = { e.s with frame_values := s1.frame_values, extended := baseExt e ei })
    (hs1Fv : s1.frame_values.val = v1.val ++ vsMid)
    (hmidRep : ∀ (R : Rd),
      (∀ e0 x, (⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ : Rd).envAt e0 = some x → R.envAt e0 = some x) →
      (∀ j v, vsMid[j]? = some v → EnvHasCell R parent j v) ∧
      (∀ j v, EnvHasCell R base_id j v → EnvHasCell R parent (j + run.val) v) ∧
      (∀ σ0, EnvRep R parent σ0 →
        ∃ (valsMid : List CVal), ∃ g0 tail, valsMid.length = run.val ∧
          σ0.cells = valsMid.map some ++ tail ∧
          (∀ j (hj1 : j < vsMid.length) (hj2 : j < valsMid.length), ReadsVal R (vsMid[j]'hj1) (valsMid[j]'hj2)) ∧
          EnvRep R base_id (.mk g0 tail)))
    (hbnPos : base_node.len > 0#u32)
    (h : (do
      let i12 ← nbe.EnvNode.frame_start base_node
      let bstart ← lift (UScalar.cast .Usize i12)
      let blen ← lift (UScalar.cast .Usize base_node.len)
      let i13 ← lift (Std.Usize.wrapping_add bstart blen)
      let v2 ← alloc.vec.Vec.extend_from_within alloc.alloc.Global nbe.V.Insts.CoreCloneClone
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
        s1.frame_values { start := bstart, «end» := i13 }
      let i14 ← nbe.ENV_DENSE
      let i15 ← lift (start ||| i14)
      let envs ← alloc.vec.Vec.push s1.envs
        { p1 with parent := parent, value := value, len := len, link := i15,
                  pruned := nbe.ROOT, presence := scope_backend.ALL_VARIABLES }
      let ii1 ← nbe.env_index.IdIndex.insert_at nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
        ei slot hash i3
      ok (i3, { e with s := { s1 with envs := envs, frame_values := v2, extended := baseExt e ii1 }, region := frameExt e ii1 })) = ok (r, e')) :
    ExtendPost e parent value σ a r e' := by
  simp only [lift, bind_ok] at h
  have hdenseWord := dense_word_or_props (start := start) (by have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl; omega)
  have hstartLt30 : start.val < 2 ^ 30 := by omega
  have hfwDense : frameWord (start ||| DENSE_FRAME_MASK) = start ||| DENSE_FRAME_MASK := frameWord_dense_or hstartLt30
  have hs1Envs : s1.envs = e.s.envs := by rw [hs1Eq]
  have hbnGt0 : 0 < base_node.len.val := hbnPos
  have hbnDense : isDenseFrameWord (frameWord base_node.link) = true := by
    rcases hbaseDenseOrZero with h0 | hd
    · rw [h0] at hbnGt0; cases hbnGt0
    · exact hd
  obtain ⟨i12, hi12, h⟩ := bind_eq_ok h
  have hi12Eq : i12 = (frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK :=
    env_node_frame_start_spec hi12 hbnDense
  subst hi12Eq
  let startIndex := (frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK
  let i15 := Usize.wrapping_add (UScalar.cast .Usize startIndex) (UScalar.cast .Usize base_node.len)
  have hi15Val : i15.val = startIndex.val + base_node.len.val := by
    have startSmall : startIndex.val < DENSE_FRAME_MASK.val := by
      dsimp only [startIndex]
      rw [dense_word_clear_mask (dense_word_ge_mask hbnDense)]
      have bound : (frameWord base_node.link).val < 2 ^ 32 := (frameWord base_node.link).hBounds
      have maskVal : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
      omega
    have bound : (UScalar.cast .Usize startIndex).val +
        (UScalar.cast .Usize base_node.len).val ≤ Usize.max := by
      rw [cast_u32_usize_val, cast_u32_usize_val]
      have maskVal : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
      omega
    simpa only [i15, cast_u32_usize_val] using usize_wrapping_add_val _ _ bound
  change i15.val = ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val + base_node.len.val at hi15Val
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨_, hbound15, hv2Val⟩ := vec_extend_from_within_v hv2
  change i15.val ≤ s1.frame_values.val.length at hbound15
  rw [cast_u32_usize_val] at hv2Val
  change v2.val =
    s1.frame_values.val ++ (s1.frame_values.val.drop
      ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
        (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val) at hv2Val
  have denseFit : (start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val + len.val <
      DENSE_FRAME_MASK.val ∧ len.val < 2 ^ 30 := by
    rw [hdenseWord.2.2.2, hstartLen, lenVal]
    have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl; omega
  obtain ⟨i14, hi14, h⟩ := bind_eq_ok h
  rw [env_dense_val] at hi14; cases Result.ok_injective hi14
  obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
  have henvs1Val := vec_push_val henvs1
  rw [hs1Envs] at henvs1Val
  obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hready2, hentries⟩ := id_index_insert_spec envIdCodec hready1 hres hi3Live hei1
  have he'Eq : ({ e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 } : nbe.Engine) =
      { e with s := { e.s with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 } := by
    rw [hs1Eq]
  have hfvTotal : v2.val = e.s.frame_values.val ++ (value :: vsMid) ++
      ((s1.frame_values.val.drop
        ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val).take
        (i15.val - ((frameWord base_node.link) &&& ~~~DENSE_FRAME_MASK).val)) := by
    rw [hv2Val]
    simp [hs1Fv, hv1Val, List.append_assoc]
  have henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
      (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some x := by
    intro e0 x hx
    rw [he'Eq]
    simp only [Rd.envAt, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨n, hn, rfl⟩ := hx
    have hlt : e0.val < e.s.envs.val.length := (List.getElem?_eq_some_iff.mp hn).1
    refine ⟨n, ?_, rfl⟩
    rw [henvs1Val, List.getElem?_append_left hlt]; exact hn
  have hfvExt : ∀ (j : Nat) x, e.s.frame_values.val[j]? = some x → v2.val[j]? = some x := by
    intro j x hj
    have hlt : j < e.s.frame_values.val.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hfvTotal, List.append_assoc, List.getElem?_append_left hlt]; exact hj
  have hstExt : StoreExtends (EngineRd e)
      (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    rw [he'Eq]
    exact ⟨fun _ _ h => h, fun _ _ h => h,
      fun e0 x hx => by rw [← he'Eq]; exact henvsExt e0 x hx,
      fun _ _ h => h, fun _ _ h => h, hfvExt,
      fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  have hnewAt : (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt i3 =
      some ⟨parent, value, len, p1.subst, start ||| DENSE_FRAME_MASK, start ||| DENSE_FRAME_MASK, scope_backend.ALL_VARIABLES⟩ := by
    rw [he'Eq]
    simp only [Rd.envAt, henvs1Val, hi3Val, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Rd.EnvCore.ofNode, hfwDense]
  have hpushAny := extend_dense_pos_pushAny hp1At hbnAt lenVal hbaseLen hrunVal hstartLen hvsMidLen
    hbnGt0 hbnDense hi15Val hbound15 hv2Val hdenseWord denseFit hfvTotal henvsExt hnewAt hmidRep
  have hch2 : EnvChainOK (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    intro e0 nd he0 hf0 hl0
    rw [he'Eq] at he0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      obtain ⟨bn0, hbn0, h1, h2, h3⟩ := hch e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw]) hf0 hl0
      refine ⟨bn0, henvsExt _ _ hbn0, h1, h2, ?_⟩
      rcases h3 with h3l | ⟨pn0, hpn0, h4, h5, h6, h7⟩
      · exact .inl h3l
      · exact .inr ⟨pn0, henvsExt _ _ hpn0, h4, h5, h6, h7⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have h0 : e0.val - e.s.envs.val.length = 0 := by
        have hlen := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_singleton] at hlen; omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      rw [Rd.EnvCore.ofNode] at hf0; simp only [hfwDense] at hf0; exact absurd hf0 hdenseWord.1
  have hext2 : ExtOK ( { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    intro e0 he0
    rcases ext_insert hsub hentries rfl rfl e0 he0 with rfl | hold
    · exact ⟨_, hnewAt, hpushAny⟩
    · obtain ⟨nd, hnd, hp⟩ := hext0 e0 hold
      exact ⟨nd, henvsExt _ _ hnd, fun R' hx' => hp R' (hstExt.trans hx')⟩
  have hnewAtOnly : ∀ e0 nd,
      (EngineRd { e with s := { s1 with envs := envs1, frame_values := v2, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some nd →
      e0 = i3 ∨ (EngineRd e).envAt e0 = some nd := by
    intro e0 nd he0
    rw [he'Eq] at he0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      exact .inr (by simp [Rd.envAt, hraw])
    · have hlen := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_append, List.length_singleton] at hlen
      exact .inl (UScalar.eq_of_val_eq (by omega))
  have hnewCell := extend_dense_pos_newCell hbnAt lenVal hbaseLen hrunVal henv hstartLen hv1Val
    hvsMidLen hs1Fv hbnGt0 hbnDense hi15Val hbound15 hdenseWord hfvTotal hnewAt hmidRep
  have envsFit : envs1.val.length ≤ U32.max := by
    rw [henvs1Val, List.length_append, List.length_singleton, ← hi3Val]
    exact le_u32_max_of_lt_2_30 hi3Bound
  exact ⟨hstExt, ⟨ei1, hready2, rfl, rfl⟩, envsFit, hch2, hext2,
    hpushAny _ (.refl _) σ a (henv.mono hstExt) (ha.mono hstExt), he'Eq,
    .inr ⟨by simp [Rd.envAt, List.getElem?_eq_none (by omega : e.s.envs.val.length ≤ i3.val)],
      ⟨_, henvs1Val.symm⟩, ext_insert hsub hentries rfl rfl,
      hnewAtOnly,
      fun e0 raw hraw => by
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < e.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlen := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlen
          have h0 : e0.val - e.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw; exact .inr ⟨rfl, .inr (by rw [hfwDense]; exact hdenseWord.2.1)⟩,
      hnewCell, _, hnewAt, rfl, rfl⟩⟩

private theorem extend_dense_zero_finish {e e' : nbe.Engine} {s1 : nbe.Store}
    {parent base_id i3 : nbe.EnvId} {value : nbe.V} {len run start : U32}
    {p1 base_node : nbe.EnvNode} {σ : CEnv} {a : CVal}
    {ei : nbe.env_index.IdIndex nbe.EnvId} {slot : Usize} {hash : U32} {r : nbe.EnvId}
    {v1 : alloc.vec.Vec nbe.V} {vsMid : List nbe.V}
    (hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1))
    (hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node))
    (hi3Val : i3.val = e.s.envs.val.length)
    (hi3Bound : i3.val < 2 ^ 30)
    (hi3Live : i3 ≠ 0#u32)
    (lenVal : len.val = p1.len.val + 1)
    (hrunVal : run.val = p1.len.val - base_node.len.val)
    (hch : EnvChainOK (EngineRd e))
    (hext0 : ExtOK e)
    (hready1 : IdIndexReady ei)
    (hsub : ∀ handle, EnvIndexHas ei handle → ExtHas e handle)
    (hres : ei.slots.val[slot.val]? = some 0#u32)
    (henv : EnvRep (EngineRd e) parent σ)
    (ha : ReadsVal (EngineRd e) value a)
    (hfitsNat : e.s.frame_values.val.length + (p1.len.val + 1) < 2 ^ 30)
    (hstartLen : start.val = e.s.frame_values.val.length)
    (hv1Val : v1.val = e.s.frame_values.val ++ [value])
    (hvsMidLen : vsMid.length = run.val)
    (hs1Eq : s1 = { e.s with frame_values := s1.frame_values, extended := baseExt e ei })
    (hs1Fv : s1.frame_values.val = v1.val ++ vsMid)
    (hmidRep : ∀ (R : Rd),
      (∀ e0 x, (⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ : Rd).envAt e0 = some x → R.envAt e0 = some x) →
      (∀ j v, vsMid[j]? = some v → EnvHasCell R parent j v) ∧
      (∀ j v, EnvHasCell R base_id j v → EnvHasCell R parent (j + run.val) v) ∧
      (∀ σ0, EnvRep R parent σ0 →
        ∃ (valsMid : List CVal), ∃ g0 tail, valsMid.length = run.val ∧
          σ0.cells = valsMid.map some ++ tail ∧
          (∀ j (hj1 : j < vsMid.length) (hj2 : j < valsMid.length), ReadsVal R (vsMid[j]'hj1) (valsMid[j]'hj2)) ∧
          EnvRep R base_id (.mk g0 tail)))
    (hbnZero : ¬ base_node.len > 0#u32)
    (h : (do
      let i12 ← nbe.ENV_DENSE
      let i13 ← lift (start ||| i12)
      let envs ← alloc.vec.Vec.push s1.envs
        { p1 with parent := parent, value := value, len := len, link := i13,
                  pruned := nbe.ROOT, presence := scope_backend.ALL_VARIABLES }
      let ii1 ← nbe.env_index.IdIndex.insert_at nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
        ei slot hash i3
      ok (i3, { e with s := { s1 with envs := envs, extended := baseExt e ii1 }, region := frameExt e ii1 })) = ok (r, e')) :
    ExtendPost e parent value σ a r e' := by
  simp only [lift, bind_ok] at h
  have hdenseWord := dense_word_or_props (start := start) (by have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl; omega)
  have hstartLt30 : start.val < 2 ^ 30 := by omega
  have hfwDense : frameWord (start ||| DENSE_FRAME_MASK) = start ||| DENSE_FRAME_MASK := frameWord_dense_or hstartLt30
  have hs1Envs : s1.envs = e.s.envs := by rw [hs1Eq]
  have hbnLen0 : base_node.len = 0#u32 := by
    apply UScalar.eq_of_val_eq
    change ¬ (0 < base_node.len.val) at hbnZero
    change base_node.len.val = 0
    omega
  have denseFit : (start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val + len.val <
      DENSE_FRAME_MASK.val ∧ len.val < 2 ^ 30 := by
    rw [hdenseWord.2.2.2, hstartLen, lenVal]
    have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl; omega
  obtain ⟨i12, hi12, h⟩ := bind_eq_ok h
  rw [env_dense_val] at hi12; cases Result.ok_injective hi12
  obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
  have henvs1Val := vec_push_val henvs1
  rw [hs1Envs] at henvs1Val
  obtain ⟨ei1, hei1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hready2, hentries⟩ := id_index_insert_spec envIdCodec hready1 hres hi3Live hei1
  have he'Eq : ({ e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 } : nbe.Engine) =
      { e with s := { e.s with envs := envs1, frame_values := s1.frame_values, extended := baseExt e ei1 }, region := frameExt e ei1 } := by
    rw [hs1Eq]
  have hfvTotal : s1.frame_values.val = e.s.frame_values.val ++ (value :: vsMid) := by
    rw [hs1Fv, hv1Val, List.append_assoc, List.singleton_append]
  have henvsExt : ∀ e0 x, (EngineRd e).envAt e0 = some x →
      (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some x := by
    intro e0 x hx
    rw [he'Eq]
    simp only [Rd.envAt, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨n, hn, rfl⟩ := hx
    have hlt : e0.val < e.s.envs.val.length := (List.getElem?_eq_some_iff.mp hn).1
    refine ⟨n, ?_, rfl⟩
    rw [henvs1Val, List.getElem?_append_left hlt]; exact hn
  have hfvExt : ∀ (j : Nat) x, e.s.frame_values.val[j]? = some x → s1.frame_values.val[j]? = some x := by
    intro j x hj
    have hlt : j < e.s.frame_values.val.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hfvTotal, List.getElem?_append_left hlt]; exact hj
  have hstExt : StoreExtends (EngineRd e)
      (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    rw [he'Eq]
    exact ⟨fun _ _ h => h, fun _ _ h => h,
      fun e0 x hx => by rw [← he'Eq]; exact henvsExt e0 x hx,
      fun _ _ h => h, fun _ _ h => h, hfvExt,
      fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  have hnewAt : (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt i3 =
      some ⟨parent, value, len, p1.subst, start ||| DENSE_FRAME_MASK, start ||| DENSE_FRAME_MASK, scope_backend.ALL_VARIABLES⟩ := by
    rw [he'Eq]
    simp only [Rd.envAt, henvs1Val, hi3Val, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Rd.EnvCore.ofNode, hfwDense]
  have hpushAny : ∀ (R' : Rd), StoreExtends
      (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) R' →
      ∀ σ' a', EnvRep R' parent σ' → ReadsVal R' value a' → EnvRep R' i3 (σ'.push a') := by
    intro R' hx' σ' a' hσ' ha'
    obtain ⟨pn, hpn, hsub, _⟩ := hσ'.nodeOpt
    have hp1R' : R'.envAt parent = some (Rd.EnvCore.ofNode p1) := hx'.envs _ _ (henvsExt _ _ hp1At)
    rw [hp1R'] at hpn; cases hpn
    have henvsForMid : ∀ e0 x, (⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ : Rd).envAt e0 = some x →
        R'.envAt e0 = some x := fun e0 x hx => hx'.envs _ _ (henvsExt _ _ hx)
    obtain ⟨_, _, hmidRepR'⟩ := hmidRep R' henvsForMid
    obtain ⟨valsMid, g0, tail, hvalsMidLen, hcellsEq, hreadsMid, hbaseRep⟩ :=
      hmidRepR' σ' hσ'
    obtain ⟨bn', hbn', _, htailLen⟩ := hbaseRep.node
    have hbnR' : R'.envAt base_id = some (Rd.EnvCore.ofNode base_node) :=
      hx'.envs _ _ (henvsExt _ _ hbnAt)
    rw [hbnR'] at hbn'; cases hbn'
    have htailNil : tail = [] := by
      change base_node.len.val = tail.length at htailLen
      have : tail.length = 0 := by rw [← htailLen]; simp [hbnLen0]
      exact List.eq_nil_of_length_eq_zero this
    subst htailNil
    have hσPushEq : σ'.push a' = .mk σ'.substOpt ((a' :: valsMid).map some) := by
      obtain ⟨fσ, cellsσ⟩ := σ'
      change CEnv.mk fσ (some a' :: cellsσ) = CEnv.mk fσ ((a' :: valsMid).map some)
      simp only [CEnv.cells] at hcellsEq
      rw [hcellsEq, List.append_nil, List.map_cons]
    rw [hσPushEq]
    have hbn0Val : base_node.len.val = 0 := by simp [hbnLen0]
    refine .dense (vs := value :: vsMid) (vals := a' :: valsMid)
      (hx'.envs _ _ hnewAt) hdenseWord.1 hdenseWord.2.1 hdenseWord.2.2.1
      hsub (by simp only [List.length_cons, hvsMidLen]; omega)
      (by simp only [List.length_cons, hvsMidLen, hvalsMidLen]) ?_ ?_ denseFit
    · intro j hj
      apply hx'.frame_values
      change s1.frame_values.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? =
        some ((value :: vsMid)[j]'hj)
      rw [hdenseWord.2.2.2, hstartLen, hfvTotal,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hj
    · intro j hj
      cases j with
      | zero => exact ha'
      | succ j =>
        exact hreadsMid j (by simp only [List.length_cons] at hj; omega)
          (by simp only [List.length_cons, hvsMidLen] at hj; omega)
  have hch2 : EnvChainOK (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    intro e0 nd he0 hf0 hl0
    rw [he'Eq] at he0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      obtain ⟨bn0, hbn0, h1, h2, h3⟩ := hch e0 (Rd.EnvCore.ofNode raw) (by simp [Rd.envAt, hraw]) hf0 hl0
      refine ⟨bn0, henvsExt _ _ hbn0, h1, h2, ?_⟩
      rcases h3 with h3l | ⟨pn0, hpn0, h4, h5, h6, h7⟩
      · exact .inl h3l
      · exact .inr ⟨pn0, henvsExt _ _ hpn0, h4, h5, h6, h7⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have h0 : e0.val - e.s.envs.val.length = 0 := by
        have hlen := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_singleton] at hlen; omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      rw [Rd.EnvCore.ofNode] at hf0; simp only [hfwDense] at hf0; exact absurd hf0 hdenseWord.1
  have hext2 : ExtOK ( { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) := by
    intro e0 he0
    rcases ext_insert hsub hentries rfl rfl e0 he0 with rfl | hold
    · exact ⟨_, hnewAt, hpushAny⟩
    · obtain ⟨nd, hnd, hp⟩ := hext0 e0 hold
      exact ⟨nd, henvsExt _ _ hnd, fun R' hx' => hp R' (hstExt.trans hx')⟩
  have hnewAtOnly : ∀ e0 nd,
      (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }).envAt e0 = some nd →
      e0 = i3 ∨ (EngineRd e).envAt e0 = some nd := by
    intro e0 nd he0
    rw [he'Eq] at he0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < e.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      exact .inr (by simp [Rd.envAt, hraw])
    · have hlen := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_append, List.length_singleton] at hlen
      exact .inl (UScalar.eq_of_val_eq (by omega))
  have hnewCell : ∀ j v,
      EnvHasCell (EngineRd { e with s := { s1 with envs := envs1, extended := baseExt e ei1 }, region := frameExt e ei1 }) i3 j v →
      (j = 0 ∧ v = value) ∨ ∃ k, j = k + 1 ∧ EnvHasCell (EngineRd e) parent k v := by
    intro j v hc
    cases hc with
    | consZero he0 hf _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
    | consSucc he0 hf _ _ => rw [hnewAt] at he0; cases he0; exact absurd hf hdenseWord.1
    | frame he0 _ hd _ _ _ _ =>
      rw [hnewAt] at he0; cases he0
      have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
    | chain he0 _ hd _ _ _ _ =>
      rw [hnewAt] at he0; cases he0
      have hd' := hdenseWord.2.1; rw [hd'] at hd; cases hd
    | dense he0 _ _ _ hfvJ =>
      rw [hnewAt] at he0; cases he0
      change s1.frame_values.val[((start ||| DENSE_FRAME_MASK).val - DENSE_FRAME_MASK.val) + j]? = some v at hfvJ
      rw [hdenseWord.2.2.2, hstartLen, hfvTotal,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hfvJ
      obtain ⟨hmidCellE, _, _⟩ := hmidRep (EngineRd e) (fun _ _ hx => hx)
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hfvJ
        exact .inl ⟨rfl, hfvJ.symm⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hfvJ
        exact .inr ⟨j, rfl, hmidCellE j v hfvJ⟩
  have envsFit : envs1.val.length ≤ U32.max := by
    rw [henvs1Val, List.length_append, List.length_singleton, ← hi3Val]
    exact le_u32_max_of_lt_2_30 hi3Bound
  exact ⟨hstExt, ⟨ei1, hready2, rfl, rfl⟩, envsFit, hch2, hext2,
    hpushAny _ (.refl _) σ a (henv.mono hstExt) (ha.mono hstExt), he'Eq,
    .inr ⟨by simp [Rd.envAt, List.getElem?_eq_none (by omega : e.s.envs.val.length ≤ i3.val)],
      ⟨_, henvs1Val.symm⟩, ext_insert hsub hentries rfl rfl,
      hnewAtOnly,
      fun e0 raw hraw => by
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < e.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlen := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlen
          have h0 : e0.val - e.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw; exact .inr ⟨rfl, .inr (by rw [hfwDense]; exact hdenseWord.2.1)⟩,
      hnewCell, _, hnewAt, rfl, rfl⟩⟩


private abbrev ExtensionData := alloc.vec.Vec nbe.EnvNode × alloc.vec.Vec nbe.V

/-- The dense path returns the two replacement arenas. A failed capacity
test selects the ordinary cons path before either arena is changed. -/
private noncomputable def buildDense (self : nbe.Engine) (ei : ExtIndex)
    (parent : nbe.EnvId) (value : nbe.V) (hash : U32) (slot : Usize)
    (p : nbe.EnvNode) (len : U32) (base_id : nbe.EnvId) (base_node : nbe.EnvNode)
    (run : U32) (e : nbe.EnvId) : Result (Sum Unit ExtensionData) := do
  let i3 := alloc.vec.Vec.len self.s.frame_values
  let i4 ← lift (UScalar.cast .Usize p.len)
  let i5 ← lift (Usize.wrapping_add i4 1#usize)
  let i6 ← lift (core.num.Usize.saturating_add i3 i5)
  let i7 ← nbe.ENV_LINK_LIMIT
  let i8 ← lift (UScalar.cast .Usize i7)
  if i6 < i8
  then
    let i9 := alloc.vec.Vec.len self.s.frame_values
    let start ← nbe.frame_id i9
    let i10 ← lift (UScalar.cast .Usize p.len)
    let i11 ← lift (Usize.wrapping_add i10 1#usize)
    let v ←
      alloc.vec.Vec.reserve alloc.alloc.Global self.s.frame_values
        i11
    let v1 ← alloc.vec.Vec.push v value
    let (s3, en, en1) ←
      copyChain { self with region := frameExt self ei } self.region.isSome parent value
        hash slot p len base_id base_node run e start i7 { start := 0#u32, «end» := run }
        { self.s with frame_values := v1, extended := baseExt self ei } parent
    let v2 ←
      if en1.len > 0#u32
      then
        do
        let i12 ← nbe.EnvNode.frame_start en1
        let bstart ← lift (UScalar.cast .Usize i12)
        let blen ← lift (UScalar.cast .Usize en1.len)
        let i13 ← lift (Usize.wrapping_add bstart blen)
        alloc.vec.Vec.extend_from_within alloc.alloc.Global
          nbe.V.Insts.CoreCloneClone
          (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds
          Usize) s3.frame_values
          { start := bstart, «end» := i13 }
      else ok s3.frame_values
    let i12 ← nbe.ENV_DENSE
    let i13 ← lift (start ||| i12)
    let envs ←
      alloc.vec.Vec.push s3.envs
        {
          en
            with
            parent := parent,
            value := value,
            len,
            link := i13,
            pruned := nbe.ROOT,
            presence := scope_backend.ALL_VARIABLES
        }
    ok (Sum.inr (envs, v2))
  else ok (Sum.inl ())

private def finishExtension (self : nbe.Engine) (ei : ExtIndex)
    (parent : nbe.EnvId) (value : nbe.V) (hash : U32) (slot : Usize)
    (p : nbe.EnvNode) (len : U32) (base_id e : nbe.EnvId)
    (s1 : Sum Unit ExtensionData) : Result (nbe.EnvId × nbe.Engine) := do
  let (v, v1) ←
    match s1 with
    | Sum.inl _ =>
      do
      let i3 ← lift (UScalar.wrapping_shl_IScalar p.presence 1#i32)
      let i4 ← lift (i3 ||| 1#u64)
      let envs ←
        alloc.vec.Vec.push self.s.envs
          {
            p
              with
              parent := parent,
              value := value,
              len,
              link := base_id,
              pruned := nbe.ROOT,
              presence := i4
          }
      ok (envs, self.s.frame_values)
    | Sum.inr p1 => ok p1
  let i ← nbe.env_index.IdIndex.insert_at nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
    ei slot hash e
  ok (e, { self with s := { self.s with envs := v, frame_values := v1, extended := baseExt self i },
                     region := frameExt self i })

private noncomputable def extendVacant (self : nbe.Engine) (ei : ExtIndex)
    (parent : nbe.EnvId) (value : nbe.V) (hash : U32) (slot : Usize) :
    Result (nbe.EnvId × nbe.Engine) := do
  let i ← lift (UScalar.cast .Usize parent)
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      self.s.envs i
  let o1 ← lift (U32.checked_add p.len 1#u32)
  let len ←
    core.option.Option.expect o1 (toStr "environment length overflow")
  let b ← nbe.EnvNode.is_frame p
  let base_id ←
    if b
    then ok parent
    else
      if p.len = 0#u32
      then ok parent
      else nbe.EnvNode.base_env p
  let i1 ← lift (UScalar.cast .Usize base_id)
  let base_node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode)
      self.s.envs i1
  let run ← lift (U32.wrapping_sub p.len base_node.len)
  let i2 := alloc.vec.Vec.len self.s.envs
  let e ← nbe.env_id i2
  let s1 ←
    if run >= 63#u32
    then
      do
      let s2 ←
        if base_node.len = 0#u32
        then ok (Sum.inl ())
        else
          do
          let b1 ← nbe.EnvNode.is_dense base_node
          if b1
          then ok (Sum.inl ())
          else ok (Sum.inr ())
      match s2 with
      | Sum.inl _ =>
        buildDense self ei parent value hash slot p len base_id base_node run e
      | Sum.inr _ => ok (Sum.inl ())
    else ok (Sum.inl ())
  finishExtension self ei parent value hash slot p len base_id e s1

private theorem extend_dense_branch {e e' : nbe.Engine}
    {parent base_id i3 : nbe.EnvId} {value : nbe.V} {len run : U32}
    {p1 base_node : nbe.EnvNode} {σ : CEnv} {a : CVal}
    {ei : nbe.env_index.IdIndex nbe.EnvId} {slot : Usize} {hash : U32} {r : nbe.EnvId}
    (hp1Get : e.s.envs.val[parent.val]? = some p1)
    (hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1))
    (hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node))
    (hi3Val : i3.val = e.s.envs.val.length)
    (hi3Bound : i3.val < 2 ^ 30)
    (hi3Live : i3 ≠ 0#u32)
    (lenVal : len.val = p1.len.val + 1)
    (hbaseChoice : (base_id = parent ∧ (p1.len = 0#u32 ∨ frameWord p1.link ≠ nbe.NONE)) ∨
      (frameWord p1.link = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.link ∧
       base_node.len.val < p1.len.val ∧ (base_node.len = 0#u32 ∨ frameWord base_node.link ≠ nbe.NONE)))
    (hchainP1 : (frameWord p1.link) = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.link ∧
      base_node.len.val < p1.len.val ∧
      (base_node.len = 0#u32 ∨ (frameWord base_node.link) ≠ nbe.NONE))
    (hrunVal : run.val = p1.len.val - base_node.len.val)
    (hrun63 : 63 ≤ run.val)
    (usizeRoom : 2 ^ 32 - 1 ≤ Usize.max)
    (hch : EnvChainOK (EngineRd e))
    (hext0 : ExtOK e)
    (hready1 : IdIndexReady ei)
    (hsub : ∀ handle, EnvIndexHas ei handle → ExtHas e handle)
    (hres : ei.slots.val[slot.val]? = some 0#u32)
    (henv : EnvRep (EngineRd e) parent σ)
    (ha : ReadsVal (EngineRd e) value a)
    (hbaseDenseOrZero : base_node.len = 0#u32 ∨ isDenseFrameWord (frameWord base_node.link) = true)
    (h : (do
      let choice ← buildDense e ei parent value hash slot p1 len base_id base_node run i3
      finishExtension e ei parent value hash slot p1 len base_id i3 choice) = ok (r, e')) :
    ExtendPost e parent value σ a r e' := by
  simp only [buildDense, lift, bind_ok, Aeneas.Std.bind_assoc] at h
  let i6 := Usize.wrapping_add (UScalar.cast .Usize p1.len) 1#usize
  have hi6Val : i6.val = p1.len.val + 1 := by
    have fit : len.val ≤ 2 ^ 32 - 1 := by
      have : len.val < 2 ^ 32 := len.hBounds
      omega
    have inc := usize_wrapping_succ_val (UScalar.cast .Usize p1.len)
      (len := len.val) (by rw [cast_u32_usize_val, lenVal]; omega) (by omega)
    simpa only [i6, cast_u32_usize_val] using inc
  obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
  rw [env_link_limit_val] at hi8; cases Result.ok_injective hi8
  split at h
  · rename_i hfits
    have hfitsNat : e.s.frame_values.val.length + (p1.len.val + 1) < 2 ^ 30 := by
      have hsat : (core.num.Usize.saturating_add (alloc.vec.Vec.len e.s.frame_values) i6).val =
          min (e.s.frame_values.val.length + i6.val) (UScalar.max .Usize) := by
        unfold core.num.Usize.saturating_add UScalar.saturating_add
        simp only [alloc.vec.Vec.len]
        change (min (UScalar.max .Usize) (e.s.frame_values.val.length + i6.val)) %
          2 ^ UScalarTy.Usize.numBits =
          min (e.s.frame_values.val.length + i6.val) (UScalar.max .Usize)
        rw [Nat.min_comm]
        have hle : min (e.s.frame_values.val.length + i6.val) (UScalar.max .Usize) ≤
            UScalar.max .Usize := Nat.min_le_right _ _
        have hltPow : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
          simp only [UScalar.max]
          have := Nat.two_pow_pos UScalarTy.Usize.numBits
          omega
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hltPow)
      have hfits' : (core.num.Usize.saturating_add (alloc.vec.Vec.len e.s.frame_values) i6).val <
          2 ^ 30 := by
        change (core.num.Usize.saturating_add (alloc.vec.Vec.len e.s.frame_values) i6).val <
          (UScalar.cast .Usize 1073741824#u32).val at hfits
        rwa [cast_u32_usize_val] at hfits
      rw [hsat, hi6Val] at hfits'
      have hmax : (2 ^ 30 : Nat) ≤ UScalar.max .Usize := by
        rcases System.Platform.numBits_eq with bits | bits <;>
          simp only [UScalar.max, UScalarTy.numBits, bits] <;> omega
      omega
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨start, hstart, h⟩ := bind_eq_ok h
    obtain ⟨hstartVal, _⟩ := frame_id_spec hstart
    have hstartLen : start.val = e.s.frame_values.val.length := by
      simpa [alloc.vec.Vec.len] using hstartVal
    obtain ⟨v0, hv0, h⟩ := bind_eq_ok h
    have hv0Val : v0.val = e.s.frame_values.val := by
      unfold alloc.vec.Vec.reserve at hv0
      obtain ⟨_, _, hv0⟩ := bind_eq_ok hv0
      dsimp only at hv0
      split at hv0
      · cases Result.ok_injective hv0; rfl
      · simp at hv0
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    have hv1Val : v1.val = e.s.frame_values.val ++ [value] := by
      rw [vec_push_val hv1, hv0Val]
    obtain ⟨⟨s1, en, en1⟩, hs1Loop, rest⟩ := bind_eq_ok h
    have hs1Ch0 : EnvChainOK ⟨{ e.s with frame_values := v1, extended := baseExt e ei }, e.env⟩ :=
      hch.mono_same_envs rfl
    obtain ⟨hen, hen1, vsMid, hvsMidLen, hs1Eq, hs1Fv, hmidRep⟩ :=
      extend_loop_spec run.val { start := 0#u32, «end» := run }
        { e.s with frame_values := v1, extended := baseExt e ei } s1 parent (Rd.EnvCore.ofNode p1)
        (by simp) hs1Ch0 hbnAt hp1At
        (fun h0 => by omega)
        (fun _ => ⟨hchainP1.1, by change p1.len.val = base_node.len.val + run.val; omega, hchainP1.2.2.1.symm⟩)
        hs1Loop
    subst en en1
    simp only [uncurry, Aeneas.Std.bind_assoc] at rest
    split at rest
    · rename_i hbnPos
      apply extend_dense_pos_finish hp1At hbnAt hi3Val hi3Bound hi3Live lenVal
        (Nat.le_of_lt hchainP1.2.2.2.1) hrunVal
        hch hext0 hready1 hsub hres henv ha usizeRoom hbaseDenseOrZero hfitsNat hstartLen
        hv1Val hvsMidLen hs1Eq hs1Fv hmidRep hbnPos (hash := hash)
      rw [hs1Eq] at rest ⊢
      simpa only [finishExtension, lift, bind_ok, Aeneas.Std.bind_assoc, uncurry] using rest
    · rename_i hbnZero
      apply extend_dense_zero_finish hp1At hbnAt hi3Val hi3Bound hi3Live lenVal hrunVal
        hch hext0 hready1 hsub hres henv ha hfitsNat hstartLen
        hv1Val hvsMidLen hs1Eq hs1Fv hmidRep hbnZero (hash := hash)
      rw [hs1Eq] at rest ⊢
      simpa only [finishExtension, lift, bind_ok, Aeneas.Std.bind_assoc, uncurry] using rest
  · apply extend_cons_finish hp1Get hi3Val hi3Bound lenVal hbnAt hbaseChoice hch hext0
      hready1 hsub hres henv ha (hash := hash)
    simpa only [finishExtension, lift, bind_ok, Aeneas.Std.bind_assoc, uncurry] using h

private theorem extend_vacant_spec {e e' : nbe.Engine} {parent r : nbe.EnvId} {value : nbe.V}
    {σ : CEnv} {a : CVal} {ei : ExtIndex} {hash : U32} {slot : Usize}
    (hch : EnvChainOK (EngineRd e)) (hext0 : ExtOK e)
    (hready1 : IdIndexReady ei) (hsub : ∀ x, EnvIndexHas ei x → ExtHas e x)
    (hres : ei.slots.val[slot.val]? = some 0#u32)
    (henv : EnvRep (EngineRd e) parent σ) (ha : ReadsVal (EngineRd e) value a)
    (h : extendVacant e ei parent value hash slot = ok (r, e')) :
    ExtendPost e parent value σ a r e' := by
  unfold extendVacant at h
  simp only [lift, bind_ok] at h
  obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hp1
  unfold alloc.vec.Vec.index_usize at hp1
  split at hp1
  · simp at hp1
  · rename_i hp1Get
    cases Result.ok_injective hp1
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hp1Get
    have hp1At : (EngineRd e).envAt parent = some (Rd.EnvCore.ofNode p1) := by
      simp [Rd.envAt, hp1Get]
    obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    have lenVal : len.val = p1.len.val + 1 :=
      Leap.Refinement.Models.uscalar_checked_add_expect_val hlen
    obtain ⟨bFrame, hbFrame, h⟩ := bind_eq_ok h
    have hbFrameEq : bFrame = decide (frameWord p1.link ≠ nbe.NONE) := env_node_is_frame_spec hbFrame
    obtain ⟨base_id, hbaseDef, h⟩ := bind_eq_ok h
    obtain ⟨base_node, hbnCall, h⟩ := bind_eq_ok h
    rw [alloc.vec.Vec.index_slice_index] at hbnCall
    unfold alloc.vec.Vec.index_usize at hbnCall
    split at hbnCall
    · simp at hbnCall
    · rename_i hbnGet
      cases Result.ok_injective hbnCall
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hbnGet
      have hbnAt : (EngineRd e).envAt base_id = some (Rd.EnvCore.ofNode base_node) := by
        simp [Rd.envAt, hbnGet]
      have hbaseChoice : (base_id = parent ∧ (p1.len = 0#u32 ∨ frameWord p1.link ≠ nbe.NONE)) ∨
          (frameWord p1.link = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.link ∧
           base_node.len.val < p1.len.val ∧ (base_node.len = 0#u32 ∨ frameWord base_node.link ≠ nbe.NONE)) := by
        by_cases hpf : frameWord p1.link = nbe.NONE
        · have hbf : bFrame = false := by rw [hbFrameEq]; simp [hpf]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hbaseDef
          by_cases hpl : p1.len = 0#u32
          · simp only [hpl, ↓reduceIte] at hbaseDef
            exact .inl ⟨(Result.ok_injective hbaseDef).symm, .inl hpl⟩
          · simp only [hpl, ↓reduceIte] at hbaseDef
            unfold nbe.EnvNode.base_env at hbaseDef
            have hbeq : base_id = p1.link := (Result.ok_injective hbaseDef).symm
            obtain ⟨bn0, hbn0, hlt0, hbf0, _⟩ := hch parent (Rd.EnvCore.ofNode p1) hp1At hpf hpl
            change (EngineRd e).envAt p1.link = some bn0 at hbn0
            rw [← hbeq, hbnAt] at hbn0; cases hbn0
            exact .inr ⟨hpf, hpl, hbeq, hlt0, hbf0⟩
        · have hbt : bFrame = true := by rw [hbFrameEq]; simp [hpf]
          simp only [hbt, ↓reduceIte] at hbaseDef
          exact .inl ⟨(Result.ok_injective hbaseDef).symm, .inr hpf⟩
      have hbaseLen : base_node.len.val ≤ p1.len.val := by
        rcases hbaseChoice with ⟨same, _⟩ | ⟨_, _, _, shorter, _⟩
        · rw [same, hp1At] at hbnAt
          exact Nat.le_of_eq (congrArg (fun n : Rd.EnvCore => n.len.val) (Option.some.inj hbnAt)).symm
        · exact Nat.le_of_lt shorter
      let run := p1.len.wrapping_sub base_node.len
      have hrunVal : run.val = p1.len.val - base_node.len.val :=
        uscalar_wrapping_sub_val p1.len base_node.len hbaseLen
      have usizeRoom : 2 ^ 32 - 1 ≤ Usize.max := by
        rcases System.Platform.numBits_eq with bits | bits <;>
          simp only [Usize.max, UScalarTy.numBits, Usize.numBits, bits] <;> omega
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hi3Val : i3.val = e.s.envs.val.length := (env_id_spec hi3).1
      have hi3Live : i3 ≠ 0#u32 := by
        intro eq
        rw [eq] at hi3Val
        change 0 = e.s.envs.val.length at hi3Val
        have := (List.getElem?_eq_some_iff.mp hp1Get).1
        omega
      split at h
      · rename_i hrunGe
        have hrun63 : 63 ≤ run.val := hrunGe
        have hnotBaseParent : ¬ (base_id = parent ∧ (p1.len = 0#u32 ∨ (frameWord p1.link) ≠ nbe.NONE)) := by
          rintro ⟨rfl, _⟩
          have hlenEq := congrArg Rd.EnvCore.len (Option.some.inj (hp1At.symm.trans hbnAt))
          change p1.len = base_node.len at hlenEq
          rw [hlenEq] at hrunVal; omega
        have hchainP1 : (frameWord p1.link) = nbe.NONE ∧ p1.len ≠ 0#u32 ∧ base_id = p1.link ∧
            base_node.len.val < p1.len.val ∧
            (base_node.len = 0#u32 ∨ (frameWord base_node.link) ≠ nbe.NONE) := by
          rcases hbaseChoice with hbad | hgood
          · exact absurd hbad hnotBaseParent
          · exact hgood
        simp only [Aeneas.Std.bind_assoc] at h
        obtain ⟨choice, selected, h⟩ := bind_eq_ok h
        cases choice with
        | inr =>
          apply extend_cons_finish hp1Get hi3Val (env_id_spec hi3).2 lenVal hbnAt hbaseChoice hch hext0
            hready1 hsub hres henv ha (hash := hash)
          simpa only [finishExtension, lift, bind_ok, Aeneas.Std.bind_assoc, uncurry] using h
        | inl =>
          have allowed : base_node.len = 0#u32 ∨ isDenseFrameWord (frameWord base_node.link) = true := by
            split at selected
            · exact .inl (by assumption)
            · obtain ⟨b, tested, selected⟩ := bind_eq_ok selected
              split at selected
              · rename_i yes; exact .inr ((env_node_is_dense_spec tested).symm.trans yes)
              · cases Result.ok_injective selected
          exact extend_dense_branch hp1Get hp1At hbnAt hi3Val (env_id_spec hi3).2 hi3Live lenVal
            hbaseChoice hchainP1 hrunVal hrun63 usizeRoom hch hext0 hready1 hsub hres henv ha
            allowed h
      · apply extend_cons_finish hp1Get hi3Val (env_id_spec hi3).2 lenVal hbnAt hbaseChoice hch hext0
          hready1 hsub hres henv ha (hash := hash)
        simpa only [finishExtension, lift, bind_ok, Aeneas.Std.bind_assoc, uncurry] using h


private theorem extend_hit {e : nbe.Engine} {parent foundId : nbe.EnvId} {value : nbe.V}
    {σ : CEnv} {a : CVal} {ei : ExtIndex}
    (envBound : e.s.envs.val.length ≤ U32.max)
    (hch : EnvChainOK (EngineRd e)) (hext0 : ExtOK e)
    (hready1 : IdIndexReady ei) (hsub : ∀ x, EnvIndexHas ei x → ExtHas e x)
    (henv : EnvRep (EngineRd e) parent σ) (ha : ReadsVal (EngineRd e) value a)
    (hit : ExtHas e foundId)
    (tested : nbe.Engine.extend_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (e.s.envs, parent, value) foundId = ok true) :
    ExtendPost e parent value σ a foundId
      { e with s := { e.s with extended := baseExt e ei }, region := frameExt e ei } := by
  have hstExt : StoreExtends (EngineRd e) (EngineRd { e with s := { e.s with extended := baseExt e ei }, region := frameExt e ei }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨raw, hraw, hparEq, hvalEq⟩ := extend_index_match tested
  obtain ⟨nd, hnd, hpush⟩ := hext0 foundId hit
  have hndEq : nd = Rd.EnvCore.ofNode raw := by
    have : (EngineRd e).envAt foundId = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
    rw [this] at hnd; exact Option.some.inj hnd.symm
  have hparNd : nd.parent = parent := by rw [hndEq]; exact hparEq
  have hvalNd : nd.value = value := by rw [hndEq]; exact hvalEq
  have hrep := hpush (EngineRd { e with s := { e.s with extended := baseExt e ei }, region := frameExt e ei }) hstExt σ a
    (hparNd ▸ henv.mono hstExt) (hvalNd ▸ ha.mono hstExt)
  have sub : ∀ x, ExtHas { e with s := { e.s with extended := baseExt e ei }, region := frameExt e ei } x → ExtHas e x := by
    intro x h
    exact (extHas_update (e := e) (i := ei) rfl rfl x h).elim id (hsub x)
  refine ⟨hstExt, ⟨ei, hready1, rfl, rfl⟩, envBound, hch.mono_same_envs rfl, ?_, hrep, rfl,
    .inl ⟨hit, sub, rfl, rfl, nd, hnd, hparNd, hvalNd⟩⟩
  intro x mem
  obtain ⟨n, hn, push⟩ := hext0 x (sub x mem)
  exact ⟨n, hstExt.envs _ _ hn, fun R hx => push R (hstExt.trans hx)⟩

/-- A successful extension preserves the parent chain and records the
new binding in the selected index. Older bindings may be found in either
index. Both hits and allocations represent the same semantic extension. -/
theorem extend_spec {e e' : nbe.Engine} {parent r : nbe.EnvId} {value : nbe.V}
    {σ : CEnv} {a : CVal}
    (hready : IdIndexReady e.s.extended)
    (ready : ∀ f, e.region = some f → IdIndexReady f.scratch.extended)
    (envBound : e.s.envs.val.length ≤ U32.max)
    (hch : EnvChainOK (EngineRd e)) (hext0 : ExtOK e)
    (henv : EnvRep (EngineRd e) parent σ) (ha : ReadsVal (EngineRd e) value a)
    (h : nbe.Engine.extend e parent value = ok (r, e')) :
    ExtendPost e parent value σ a r e' := by
  rw [Physical.Region.extend_route, nbe.Engine.extend_inner] at h
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, selected, finish⟩ := bind_eq_ok h
  cases mode : e.region with
  | none =>
    rw [mode] at selected finish
    obtain ⟨⟨probe, i⟩, searched, selected⟩ := bind_eq_ok selected
    cases Result.ok_injective selected
    obtain ⟨valid, sub, result⟩ := id_index_probe_spec envIdCodec _ _ hready searched
    have old : ∀ x, EnvIndexHas i x → ExtHas e x := fun x h => .inl (sub x h)
    cases probe with
    | Found x =>
      cases Result.ok_injective finish
      simpa only [baseExt, frameExt, mode, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.map_none] using extend_hit envBound hch hext0 valid old henv ha (old _ result.1) result.2
    | Vacant slot =>
      apply extend_vacant_spec hch hext0 valid old result henv ha (hash := hash) (slot := slot)
      simpa only [extendVacant, buildDense, finishExtension, copyChain, baseExt, frameExt, mode,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none, uncurry] using! finish
  | some frame =>
    rw [mode] at selected finish
    obtain ⟨_, borrow, selected⟩ := bind_eq_ok selected
    cases Result.ok_injective borrow
    obtain ⟨_, unwrap, selected⟩ := bind_eq_ok selected
    cases Result.ok_injective unwrap
    obtain ⟨_, cast, selected⟩ := bind_eq_ok selected
    cases Result.ok_injective cast
    obtain ⟨out, base, selected⟩ := bind_eq_ok selected
    have initial := ready frame mode
    cases out with
    | inr pair =>
      split at base
      · obtain ⟨_, _, base⟩ := bind_eq_ok base
        obtain ⟨step, call, base⟩ := bind_eq_ok base
        cases step with
        | inl => cases Result.ok_injective base
        | inr =>
          cases Result.ok_injective base
          split at call
          · obtain ⟨opt, read, call⟩ := bind_eq_ok call
            cases opt with
            | none => cases Result.ok_injective call
            | some x =>
              cases Result.ok_injective call
              cases Result.ok_injective selected
              cases Result.ok_injective finish
              obtain ⟨present, compared⟩ := id_index_get_spec envIdCodec _ read
              have old : ∀ x, EnvIndexHas frame.scratch.extended x → ExtHas e x :=
                fun _ h => .inr ⟨frame, mode, h⟩
              simpa [mode, baseExt, frameExt] using
                extend_hit envBound hch hext0 initial old henv ha (.inl present) compared
          · cases Result.ok_injective call
      · cases Result.ok_injective base
    | inl par =>
      have same : par = parent := by
        split at base
        · obtain ⟨_, _, base⟩ := bind_eq_ok base
          obtain ⟨step, _, base⟩ := bind_eq_ok base
          cases step <;> cases Result.ok_injective base
          rfl
        · cases Result.ok_injective base; rfl
      subst par
      obtain ⟨⟨probe, i⟩, searched, selected⟩ := bind_eq_ok selected
      cases Result.ok_injective selected
      obtain ⟨valid, sub, result⟩ := id_index_probe_spec envIdCodec _ _ initial searched
      have old : ∀ x, EnvIndexHas i x → ExtHas e x :=
        fun x h => .inr ⟨frame, mode, sub x h⟩
      cases probe with
      | Found x =>
        cases Result.ok_injective finish
        simpa [baseExt, frameExt, mode] using
          extend_hit envBound hch hext0 valid old henv ha (old _ result.1) result.2
      | Vacant slot =>
        apply extend_vacant_spec hch hext0 valid old result henv ha (hash := hash) (slot := slot)
        simpa [extendVacant, buildDense, finishExtension, copyChain, baseExt, frameExt, mode,
          core.option.Option.as_mut, core.option.Option.unwrapMut0T0,
          core.option.Option.expect0Mut1T0, bind_ok, uncurry] using! finish

/-! ### 3. View helpers: `val`, `root_of`, `reducible`, `node`, `meta`, `has_free` -/

theorem view_val_slot {e : nbe.Engine} {vw : nbe.View} {v : nbe.V} {node : nbe.Val}
    (hvw : nbe.Engine.view e = ok vw) (hn : nbe.View.val vw v = ok node) :
    (EngineRd e).slotVal v = some node := by
  cases Result.ok_injective hvw
  unfold nbe.View.val at hn
  simp only [lift, bind_ok] at hn
  obtain ⟨slot, hslot, hn⟩ := bind_eq_ok hn
  cases Result.ok_injective hn
  rw [alloc.vec.Vec.index_slice_index] at hslot
  unfold alloc.vec.Vec.index_usize at hslot
  split at hslot
  · simp at hslot
  · rename_i hget
    cases Result.ok_injective hslot
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hget
    exact Option.map_eq_some_iff.mpr ⟨slot, hget, rfl⟩

theorem view_root_of_spec {e : nbe.Engine} {vw : nbe.View} {env1 root : nbe.EnvId} {σ : CEnv}
    (hvw : nbe.Engine.view e = ok vw)
    (hroots : SubstRootsOK (EngineRd e))
    (henv : EnvRep (EngineRd e) env1 σ)
    (h : nbe.View.root_of vw env1 = ok root) :
    EnvRep (EngineRd e) root (.mk σ.substOpt []) := by
  cases Result.ok_injective hvw
  unfold nbe.View.root_of at h
  simp only [lift, bind_ok] at h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hen
  unfold alloc.vec.Vec.index_usize at hen
  split at hen
  · simp at hen
  · rename_i henGet
    cases Result.ok_injective hen
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at henGet
    obtain ⟨n, hnAt, hsubR, _⟩ := henv.nodeOpt
    have henAt : (EngineRd e).envAt env1 = some (Rd.EnvCore.ofNode en) := by
      simp [Rd.envAt, henGet]
    rw [henAt] at hnAt; cases hnAt
    by_cases hnone : en.subst = nbe.NONE
    · have h429 : en.subst = 4294967295#u32 := hnone.trans nbe_none_eq
      rw [h429] at h
      cases Result.ok_injective h
      have hid : σ.substOpt = none := hsubR.functional (.inl ⟨hnone, rfl⟩)
      obtain ⟨rn, hrn, hf, hl, hs⟩ := hroots.1
      rw [hid]
      exact .root hrn hf hl (.inl ⟨hs, rfl⟩)
    · have hne429 : en.subst ≠ 4294967295#u32 := fun heq => hnone (heq.trans nbe_none_eq.symm)
      split at h
      · rename_i heq; exact absurd heq hne429
      · obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rw [alloc.vec.Vec.index_slice_index] at hsb
        unfold alloc.vec.Vec.index_usize at hsb
        split at hsb
        · simp at hsb
        · rename_i hsbGet
          cases Result.ok_injective hsb
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hsbGet
          obtain ⟨rn, hrn, hf, hl, hs⟩ := hroots.2 en.subst.val sb hsbGet
          have hsEq : rn.subst = en.subst := UScalar.eq_of_val_eq hs
          exact .root hrn hf hl (hsEq ▸ hsubR)

/-! ### 4. Control primitives: `heartbeat`, `charge_probe`, `guarded`, `can_reclaim`, `projection_error` -/

theorem engine_fail_spec {T1 : Type} (inst : core.convert.Into T1 nbe.Failure)
    {e e' : nbe.Engine} {failure : T1} {f : nbe.Fail}
    (h : nbe.Engine.fail inst e failure = ok (f, e')) :
    e' = { e with failure := e'.failure } := by
  unfold nbe.Engine.fail at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

theorem heartbeat_specP {q : Cursor pureSignature}
    {e e' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (h : bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat e) q = ok (r, e')) :
    e' = { e with budget := e'.budget, failure := e'.failure } ∧
    (r = .Ok () → e' = { e with budget := e'.budget }) := by
  obtain ⟨rest, h⟩ := of_bodyAt h
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.heartbeat at h
  obtain ⟨⟨rb, b⟩, q1, hbeatT, h⟩ := body_bind_ok h
  obtain ⟨hv, -⟩ := body_lift_ok h
  cases rb with
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hv)
    exact ⟨rfl, fun _ => rfl⟩
  | Err err =>
    obtain ⟨⟨_, e1⟩, hfail, hv⟩ := bind_eq_ok hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hv)
    have hf := engine_fail_spec _ hfail
    exact ⟨by rw [hf], fun h0 => by cases h0⟩

theorem heartbeat_spec {e e' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (h : nbe.Engine.heartbeat e = ok (r, e')) :
    e' = { e with budget := e'.budget, failure := e'.failure } ∧
    (r = .Ok () → e' = { e with budget := e'.budget }) := by
  unfold nbe.Engine.heartbeat at h
  obtain ⟨⟨rb, b⟩, _, h⟩ := bind_eq_ok h
  cases rb with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, fun _ => rfl⟩
  | Err err =>
    obtain ⟨⟨_, e1⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hf := engine_fail_spec _ hfail
    exact ⟨by rw [hf], fun h0 => by cases h0⟩

theorem charge_probe_spec {e e' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (h : nbe.Engine.charge_probe e = ok (r, e')) :
    e' = { e with budget := e'.budget, probe := e'.probe, aborted := e'.aborted, failure := e'.failure } := by
  unfold nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, e1⟩, hhb, h⟩ := bind_eq_ok h
  have he1 := (heartbeat_spec hhb).1
  cases r1 with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [he1]
  | Ok _ =>
    cases hp : e1.probe with
    | none =>
      simp [hp] at h
      obtain ⟨_, rfl⟩ := h
      rw [he1]
    | some left =>
      simp [hp] at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, e2⟩, hfail, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hf := engine_fail_spec _ hfail
        rw [hf, he1]
      · simp only [lift, bind_ok] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rw [he1]

/-- `charge_probe_spec` over the twin's pure core: its heartbeat (a poll site) enters through
`heartbeat_specP`, and the engine moves only in budget, probe, aborted and failure. -/
theorem charge_probe_specP {q : Cursor pureSignature}
    {e e' : nbe.Engine} {r : core.result.Result Unit nbe.Fail}
    (h : bodyAt (Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe e) q = ok (r, e')) :
    e' = { e with budget := e'.budget, probe := e'.probe, aborted := e'.aborted, failure := e'.failure } := by
  obtain ⟨rest, h⟩ := of_bodyAt h
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.charge_probe at h
  obtain ⟨⟨r1, e1⟩, q1, hhbT, h⟩ := body_bind_ok h
  have he1 := (heartbeat_specP (bodyAt_of hhbT)).1
  obtain ⟨h, -⟩ := body_lift_ok h
  cases r1 with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [he1]
  | Ok _ =>
    cases hp : e1.probe with
    | none =>
      simp [hp] at h
      obtain ⟨_, rfl⟩ := h
      rw [he1]
    | some left =>
      simp [hp] at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, e2⟩, hfail, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hf := engine_fail_spec _ hfail
        rw [hf, he1]
      · simp only [lift, bind_ok] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rw [he1]

theorem guarded_spec {T T2 : Type}
    (inst : core.ops.function.FnOnce T2 nbe.Engine ((core.result.Result T nbe.Fail) × nbe.Engine))
    {e e' : nbe.Engine} {f : T2} {r : core.result.Result T nbe.Fail}
    (h : nbe.Engine.guarded inst e f = ok (r, e')) :
    (∃ fail, r = .Err fail ∧ e' = { e with depth := e'.depth, failure := e'.failure }) ∨
    (∃ i e1, e.depth.wrapping_add 1#u32 = i ∧
      inst.call_once f { e with depth := i } = ok (r, e1) ∧
      e' = { e1 with depth := e'.depth }) := by
  unfold nbe.Engine.guarded at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨fail, e1⟩, hfd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hfail : e1 = { e with depth := e1.depth, failure := e1.failure } := by
      unfold nbe.Engine.fail_depth_limit at hfd
      obtain ⟨_, _, hfd⟩ := bind_eq_ok hfd
      obtain ⟨_, _, hfd⟩ := bind_eq_ok hfd
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfd)
      rfl
    exact .inl ⟨fail, rfl, hfail⟩
  · obtain ⟨⟨r1, e1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨i, e1, Result.ok_injective hi, hcall, rfl⟩

theorem can_reclaim_spec {e : nbe.Engine} {start : Usize}
    {res : core.result.Result nbe.V nbe.Fail} {b : Bool}
    (h : nbe.Engine.can_reclaim e start res = ok b) :
    b = true → ∃ v : nbe.V, res = .Ok v ∧ v.val < start.val := by
  intro hb
  unfold nbe.Engine.can_reclaim at h
  have hasRef : core.result.Result.as_ref res = ok res := by cases res <;> rfl
  rw [hasRef, bind_ok] at h
  obtain ⟨okB, hokB, h⟩ := bind_eq_ok h
  cases okB with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h; cases hb
  | true =>
    unfold core.result.Result.is_ok_and at hokB
    cases res with
    | Err _ => cases Result.ok_injective hokB
    | Ok v =>
      dsimp only at hokB
      unfold nbe.Engine.can_reclaim.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VBool.call_once at hokB
      simp only [lift, bind_ok] at hokB
      have hlt : (UScalar.cast .Usize v) < start := of_decide_eq_true (Result.ok_injective hokB)
      exact ⟨v, rfl, by simpa [cast_u32_usize_val] using hlt⟩

theorem projection_error_spec {e e' : nbe.Engine} {s : nbe.V} {n i : U32} {msg : Str}
    {f : nbe.Fail}
    (h : nbe.Engine.projection_error e s n i msg = ok (f, e')) :
    e' = { e with failure := e'.failure } := by
  unfold nbe.Engine.projection_error at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold nbe.diagnostic.Engine.diagnostic' at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact engine_fail_spec _ h

end Layered.Nbe
