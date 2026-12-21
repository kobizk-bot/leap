import Layered.Nbe.Code
import LeapRefinement.Decode

/-!
# Store Value, Spine, and Environment Reading (`SlotReading`)

Store value, spine, and environment reading over flat spines (`nbe.Spine` + `s.spine_args`),
`nbe.Head.Proj` / `CHead.proj`, and tagged environment frames:
- `EnvCore` decodes each node’s tagged `link` into the frame word `frameWord` (`NONE` for cons/root, `DENSE_FRAME_MASK ||| start` for dense, `start` for sparse) and its `base`, and `Reads` includes `dense` for dense-collapsed frames (`nbe.is_dense_frame`);
- `LvlReads`, `SubstReads`, and `NatAt` read directly from `arenaCell s.u.levels`, `Std.U32`
  parameter IDs, and `BigUint.val`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement

namespace Layered.Nbe

/-- Lambda and Π slots use the shared memo word for their evaluated domain. -/
def _root_.Kernel.nbe.Val.usesDomainMemo : nbe.Val → Bool
  | .Lam .. | .Pi .. => true
  | _ => false

/-- A domain memo is available only on a lambda or Π slot. -/
def _root_.Kernel.nbe.Slot.domainMemo (slot : nbe.Slot) : U32 :=
  if slot.val.usesDomainMemo then slot.whnf_or_domain else nbe.NONE

/-- A weak-head memo is available only on a neutral slot. -/
def _root_.Kernel.nbe.Slot.whnfMemo (slot : nbe.Slot) : U32 :=
  match slot.val with
  | .Neutral .. => slot.whnf_or_domain
  | _ => nbe.NONE

theorem _root_.Kernel.nbe.Slot.whnfMemo_of_domain (slot : nbe.Slot)
    (binder : slot.val.usesDomainMemo = true) : slot.whnfMemo = nbe.NONE := by
  cases tag : slot.val <;> simp_all [nbe.Val.usesDomainMemo, nbe.Slot.whnfMemo]

/-- Dense-frame bitmask (`1 <<< 31 = 2147483648`). -/
def DENSE_FRAME_MASK : U32 := 2147483648#u32

/-- Whether `frame_start` encodes a dense-collapsed frame (`nbe.is_dense_frame`). -/
def isDenseFrameWord (fs : U32) : Bool :=
  fs != nbe.NONE && (fs &&& DENSE_FRAME_MASK) != 0#u32

/-- The store and declaration environment whose contents are read. -/
structure Rd where
  s : nbe.Store
  environment : env.Environment

/-- The portion of the frame-value store addressed by a sparse environment frame.
When `mask` has a single set bit (`mask = 2 ^ i`), the value lives inline in `inlineVal`
(`EnvNode.value`) with no `frame_values` entry; otherwise values live at `start + bitsBelow`. -/
structure FrameRegion where
  mask : U64
  start : U32
  inlineVal : nbe.V

/-- The frame word an environment node's tagged `link` denotes (`nbe.rs` `EnvNode`): `NONE` for a
cons or root node (`link < ENV_PRUNED`), `DENSE_FRAME_MASK ||| start` for a dense frame
(`ENV_DENSE` set), and `start` for a sparse frame, where `start = link &&& ENV_LINK_MASK`. -/
def frameWord (link : U32) : U32 :=
  if link.val < 2 ^ 30 then nbe.NONE
  else if (link &&& DENSE_FRAME_MASK) ≠ 0#u32 then DENSE_FRAME_MASK ||| (link &&& 0x3fffffff#u32)
  else link &&& 0x3fffffff#u32

def FrameRegion.ofNode (node : nbe.EnvNode) : FrameRegion :=
  ⟨node.presence, frameWord node.link, node.value⟩

/-- Direct semantic evaluation of a `level_ast.Univ` arena cell to `Lvl`. -/
inductive LvlEval (levels : Nat → Option level_ast.Univ) : Std.U32 → Lvl → Prop where
  | zero {l} : levels l.val = some .Zero → LvlEval levels l Lvl.zero
  | param {l p} : levels l.val = some (.Param p) → LvlEval levels l (Lvl.param p)
  | succ {l a u} : levels l.val = some (.Succ a) → LvlEval levels a u → LvlEval levels l u.succ
  | max {l a b u v} : levels l.val = some (.Max a b) →
      LvlEval levels a u → LvlEval levels b v → LvlEval levels l (u.max v)
  | imax {l a b u v} : levels l.val = some (.IMax a b) →
      LvlEval levels a u → LvlEval levels b v → LvlEval levels l (u.imax v)

namespace Rd

/-- The value of slot `v`, without its memo fields. -/
def slotVal (R : Rd) (v : nbe.V) : Option nbe.Val := (R.s.vals.val[v.val]?).map (·.val)

/-- The fields of an environment node that lookup reads; its pruning memos are not among them. -/
structure EnvCore where
  parent : nbe.EnvId
  value : nbe.V
  len : Std.U32
  subst : Std.U32
  frame_start : U32
  base : nbe.EnvId
  presence : U64

def EnvCore.region (node : EnvCore) : FrameRegion := ⟨node.presence, node.frame_start, node.value⟩

def EnvCore.ofNode (node : nbe.EnvNode) : EnvCore :=
  ⟨node.parent, node.value, node.len, node.subst, frameWord node.link, node.link, node.presence⟩

def envAt (R : Rd) (e : nbe.EnvId) : Option EnvCore :=
  (R.s.envs.val[e.val]?).map EnvCore.ofNode

/-- A store level reads as its value at every assignment. -/
def LvlReads (R : Rd) (l : Std.U32) (u : Lvl) : Prop :=
  LvlEval (arenaCell R.s.u.levels) l u

/-- An interned level list reads levelwise. -/
def LvlsReads (R : Rd) (l : nbe.List) (us : List Lvl) : Prop :=
  ∃ ls, R.s.lists.val[l.val]? = some ls ∧ List.Forall₂ R.LvlReads ls.val us

/-- A universe substitution record reads as the assignment it induces; a substitution of
mismatched arity is the identity, as `subst_level` makes it. -/
def SubstReads (R : Rd) (subst : Std.U32) (f : Assign → Assign) : Prop :=
  (subst = nbe.NONE ∧ f = id) ∨
  (subst ≠ nbe.NONE ∧ ∃ sb us, R.s.substs.val[subst.val]? = some sb ∧
    R.LvlsReads sb.levels us ∧
    f = if sb.params.val.length = us.length then substOf sb.params.val us else id)

/-- Exact syntactic+semantic reading of an `EnvNode.subst` handle into `Option (Assign → Assign)`:
`none` iff `subst = nbe.NONE` (`noSubst = true`), `some f` otherwise (`noSubst = false`). -/
def SubstOptReads (R : Rd) (subst : Std.U32) (f : Option (Assign → Assign)) : Prop :=
  (subst = nbe.NONE ∧ f = none) ∨
  (subst ≠ nbe.NONE ∧ ∃ sb us, R.s.substs.val[subst.val]? = some sb ∧
    R.LvlsReads sb.levels us ∧
    f = some (if sb.params.val.length = us.length then substOf sb.params.val us else id))

theorem SubstOptReads.toSubstReads {R : Rd} {s : Std.U32} {fo : Option (Assign → Assign)}
    (h : R.SubstOptReads s fo) : R.SubstReads s (fo.getD id) := by
  rcases h with ⟨hs, rfl⟩ | ⟨hs, sb, us, hsb, hus, rfl⟩
  · exact .inl ⟨hs, rfl⟩
  · exact .inr ⟨hs, sb, us, hsb, hus, rfl⟩

/-- Literal `i` of the store's natural numbers reads as `n`. -/
def NatAt (R : Rd) (i : Std.U32) (n : Nat) : Prop :=
  ∃ b, R.s.nats.val[i.val]? = some b ∧ b.val = n

end Rd

/-- The number of set bits of `m` below bit `i`: a pruned frame's offset for variable `i`. -/
def bitsBelow (m i : Nat) : Nat := ((List.range i).filter (m.testBit ·)).length

/-- The value a pruned sparse frame stores for variable `i`: inline in `inlineVal`
when `mask` is the singleton `2 ^ i`, otherwise in `s.frame_values`. -/
def frameValue (s : nbe.Store) (fr : FrameRegion) (i : Nat) : Option nbe.V :=
  if fr.mask.val = 2 ^ i then some fr.inlineVal
  else s.frame_values.val[fr.start.val + bitsBelow fr.mask.val i]?

/-- The value a dense-collapsed frame stores for variable `i`. -/
def denseFrameValue (s : nbe.Store) (frameStart : U32) (i : Nat) : Option nbe.V :=
  s.frame_values.val[(frameStart.val - DENSE_FRAME_MASK.val) + i]?

/-- The kinds of store data that read as codes (flat spines; no `CElim`). -/
inductive RKind where
  | val | head | spine | env

@[reducible] def RKind.Handle : RKind → Type
  | .val => nbe.V
  | .head => nbe.Head
  | .spine => Std.U32
  | .env => nbe.EnvId

@[reducible] def RKind.Code : RKind → Type
  | .val => CVal
  | .head => CHead
  | .spine => List CVal
  | .env => CEnv

/-- Store data reads as codes (`CVal`, `CHead`, flat `List CVal` spines, `CEnv`), ignoring memo
fields. Supports all five disjoint `EnvNode` shapes (`root`, `cons`, `dense`, `frame`, `chain`). -/
inductive Reads (R : Rd) : (k : RKind) → k.Handle → k.Code → Prop
  | neutral {v h sp ch es} : R.slotVal v = some (.Neutral h sp) →
      Reads R .head h ch → Reads R .spine sp es → Reads R .val v (.neutral ch es)
  | lam {v d env b σ} : R.slotVal v = some (.Lam d env b) →
      Reads R .env env σ → Reads R .val v (.lam d σ b)
  | pi {v d env b σ} : R.slotVal v = some (.Pi d env b) →
      Reads R .env env σ → Reads R .val v (.pi d σ b)
  | lamType {v dv env b d σ} : R.slotVal v = some (.LamType dv env b) →
      Reads R .val dv d → Reads R .env env σ → Reads R .val v (.lamType d σ b)
  | sort {v l u} : R.slotVal v = some (.«Sort» l) → R.LvlReads l u → Reads R .val v (.sort u)
  | nat {v i n} : R.slotVal v = some (.Nat i) → R.NatAt i n → Reads R .val v (.nat n)
  | str {v e} : R.slotVal v = some (.Str e) → Reads R .val v (.str e)
  | unused {v} : R.slotVal v = some .Unused → Reads R .val v .unused
  | rigid {k ty τ} : Reads R .val ty τ → Reads R .head (.Var k ty) (.rigid k.val τ)
  | loc {i info τ} : R.s.locals.val[i.val]? = some info → Reads R .val info.ty τ →
      Reads R .head (.Local i) (.loc i.val info.index.val τ info.value)
  | const {n l c us} : R.LvlsReads l us → Reads R .head (.Const n l c) (.const n us c)
  | proj {owner field recv r} : Reads R .val recv r →
      Reads R .head (.Proj owner field recv) (.proj owner field.val r)
  | stuck {fn f} : Reads R .val fn f → StuckHead f →
      Reads R .head (.Stuck fn) (.stuck f)
  | letVal {v tv a τ} : Reads R .val v a → Reads R .val tv τ →
      Reads R .head (.Let v tv) (.letVal a τ)
  | spine {sp node} {vs : List nbe.V} {args : List CVal} :
      R.s.spines.val[sp.val]? = some node →
      vs.length = node.len.val →
      (hlen : vs.length = args.length) →
      (∀ (i : Nat) (hi : i < vs.length),
        R.s.spine_args.val[node.start.val + i]? = some (vs[i]'hi)) →
      (∀ (i : Nat) (hi : i < vs.length),
        Reads R .val (vs[i]'hi) (args[i]'(hlen ▸ hi))) →
      Reads R .spine sp args
  | root {env node f} : R.envAt env = some node → node.frame_start = nbe.NONE →
      node.len = 0#u32 → R.SubstOptReads node.subst f → Reads R .env env (.mk f [])
  | cons {env node f g a cells} : R.envAt env = some node → node.frame_start = nbe.NONE →
      node.len.val = cells.length + 1 → R.SubstOptReads node.subst f →
      Reads R .val node.value a → Reads R .env node.parent (.mk g cells) →
      Reads R .env env (.mk f (some a :: cells))
  | dense {env node f} {vs : List nbe.V} {vals : List CVal} : R.envAt env = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = true →
      DENSE_FRAME_MASK.val ≤ node.frame_start.val →
      R.SubstOptReads node.subst f →
      vs.length = node.len.val →
      (hlen : vs.length = vals.length) →
      (∀ (i : Nat) (hi : i < vs.length),
        denseFrameValue R.s node.frame_start i = some (vs[i]'hi)) →
      (∀ (i : Nat) (hi : i < vs.length),
        Reads R .val (vs[i]'hi) (vals[i]'(hlen ▸ hi))) →
      -- A dense run is created below the link limit. Only its start can change on copy.
      (node.frame_start.val - DENSE_FRAME_MASK.val + node.len.val < DENSE_FRAME_MASK.val ∧
       node.len.val < 2 ^ 30) →
      Reads R .env env (.mk f (vals.map some))
  | frame {env node fr f cells} : R.envAt env = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = false →
      node.region = fr → fr.mask.val < 2 ^ node.len.val →
      R.SubstOptReads node.subst f → cells.length = node.len.val →
      (∀ i, i < cells.length → (cells[i]? = some none ↔ fr.mask.val.testBit i = false)) →
      (∀ i a, cells[i]? = some (some a) → (frameValue R.s fr i).isSome) →
      (∀ i a, cells[i]? = some (some a) → ∀ v, frameValue R.s fr i = some v → Reads R .val v a) →
      node.len.val ≤ 64 →
      Reads R .env env (.mk f cells)
  | chain {env node fr f g cells tail width} :
      R.envAt env = some node →
      node.frame_start ≠ nbe.NONE →
      isDenseFrameWord node.frame_start = false →
      node.region = fr → 64 ≤ width →
      R.SubstOptReads node.subst f → Reads R .env node.parent (.mk g tail) →
      0 < tail.length → cells.length = width → node.len.val = width + tail.length →
      (∀ i, i < cells.length → (cells[i]? = some none ↔ fr.mask.val.testBit i = false)) →
      (∀ i a, cells[i]? = some (some a) → (frameValue R.s fr i).isSome) →
      (∀ i a, cells[i]? = some (some a) → ∀ v, frameValue R.s fr i = some v → Reads R .val v a) →
      Reads R .env env (.mk f (cells ++ tail))

/-- A store value reads as code `a`. -/
abbrev ReadsVal (R : Rd) (v : nbe.V) (a : CVal) : Prop := Reads R .val v a

end Layered.Nbe
