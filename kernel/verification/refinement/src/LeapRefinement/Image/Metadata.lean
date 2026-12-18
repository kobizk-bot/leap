module

public import LeapRefinement.Image.Projection

/-!
# Metadata agreement

`MetadataAgrees V`: the node and metadata records of an image satisfy what the checker's term store is proved
under (`Layered.Terms.ArenasOK`), each field for the reason given.

* Every node unfolds (`Unfolds`): each child handle is in range and the node graph has no cycle
  (`ArenasOK.decodes`).
* Every level handle inside a node is in range (`ArenasOK.levelsIn`). Name handles inside a node are not
  constrained: a name handle that is not a record's resolves to no declaration, and the checker refuses the
  constant.
* `free` is exact (`MetaExact.free`) and `loose` is exact (`MetaExact.sbound`, `MetaExact.lbound`). This is a
  deliberate choice and stronger than the kernel needs: the kernel code reads only upper bounds from them and does
  not check them. They are exact because the term store's invariant, under which the checker is verified, is
  exact, and `Meta::combine` computes a parent's fields from its children's stored ones.
* The mask is exact unless it is the all-variables mask (`MetaExact.mask`); the kernel saturates a parent's mask
  when a child's bound is wide, so the sentinel is a value of the format and not a function of the term.
* `poly = false` implies that every level the term mentions is closed (`ArenasOK.poly`); `poly = true` says
  nothing.

The metadata grammar (`decodeMeta` in `Image/Records.lean`) stores `free` inline in bits `1..7` of `flags` below
`127` and in `FREE_BOUNDS` at saturation (`127`), stores `loose` inline in `rng` below `2^16 - 1` and in `WIDE_MASKS`
at saturation (with `mask = 2^64 - 1`), and stores `mask` inline in `u` when bit 31 is clear, as `2^64 - 1` when
`u = 2^32 - 1`, or in `WIDE_MASKS` otherwise.

This file defines part of the format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- A node's term, unfolded through the image's node cells. -/
inductive Tree where
  | bound (index : Nat)
  | free (id : Nat)
  | sort (level : Nat)
  | const (name : Nat) (levels : List Nat)
  | app (fn arg : Tree)
  | lam (domain body : Tree)
  | pi (domain body : Tree)
  | letE (type value body : Tree)
  | proj (owner field : Nat) (subject : Tree)
  | natLit (value : Nat)
  | strLit (text : String)

/-- Node `i` of `nodes` unfolds to the tree `t`. -/
inductive Unfolds (nodes : Array (NodeView Nat)) : Nat → Tree → Prop where
  | bound {i k} : nodes[i]? = some (.bound k) → Unfolds nodes i (.bound k)
  | free {i k} : nodes[i]? = some (.free k) → Unfolds nodes i (.free k)
  | sort {i l} : nodes[i]? = some (.sort l) → Unfolds nodes i (.sort l)
  | const {i n ls} : nodes[i]? = some (.const n ls) → Unfolds nodes i (.const n ls)
  | app {i f a tf ta} : nodes[i]? = some (.app f a) → Unfolds nodes f tf → Unfolds nodes a ta →
      Unfolds nodes i (.app tf ta)
  | lam {i a b ta tb} : nodes[i]? = some (.lam a b) → Unfolds nodes a ta → Unfolds nodes b tb →
      Unfolds nodes i (.lam ta tb)
  | pi {i a b ta tb} : nodes[i]? = some (.pi a b) → Unfolds nodes a ta → Unfolds nodes b tb →
      Unfolds nodes i (.pi ta tb)
  | letE {i a v b ta tv tb} : nodes[i]? = some (.letE a v b) → Unfolds nodes a ta →
      Unfolds nodes v tv → Unfolds nodes b tb → Unfolds nodes i (.letE ta tv tb)
  | proj {i o f s ts} : nodes[i]? = some (.proj o f s) → Unfolds nodes s ts →
      Unfolds nodes i (.proj o f ts)
  | natLit {i n} : nodes[i]? = some (.natLit n) → Unfolds nodes i (.natLit n)
  | strLit {i s} : nodes[i]? = some (.strLit s) → Unfolds nodes i (.strLit s)

/-- One more than the largest loose index, `0` if closed. -/
def Tree.looseBound : Tree → Nat
  | .bound j => j + 1
  | .app f a => max f.looseBound a.looseBound
  | .lam d b | .pi d b => max d.looseBound (b.looseBound - 1)
  | .letE t v b => max t.looseBound (max v.looseBound (b.looseBound - 1))
  | .proj _ _ s => s.looseBound
  | _ => 0

/-- One more than the largest free variable, `0` if it has none. -/
def Tree.freeBound : Tree → Nat
  | .free k => k + 1
  | .app f a | .lam f a | .pi f a => max f.freeBound a.freeBound
  | .letE t v b => max t.freeBound (max v.freeBound b.freeBound)
  | .proj _ _ s => s.freeBound
  | _ => 0

/-- Loose index `i` occurs. -/
def Tree.Occurs : Tree → Nat → Prop
  | .bound j, i => j = i
  | .app f a, i => f.Occurs i ∨ a.Occurs i
  | .lam d b, i | .pi d b, i => d.Occurs i ∨ b.Occurs (i + 1)
  | .letE t v b, i => t.Occurs i ∨ v.Occurs i ∨ b.Occurs (i + 1)
  | .proj _ _ s, i => s.Occurs i
  | _, _ => False

/-- The level handles a tree mentions. -/
def Tree.levels : Tree → List Nat
  | .sort l => [l]
  | .const _ ls => ls
  | .app f a | .lam f a | .pi f a => f.levels ++ a.levels
  | .letE t v b => t.levels ++ v.levels ++ b.levels
  | .proj _ _ s => s.levels
  | _ => []

/-- Level `l` of `levels` mentions no parameter. -/
inductive LevelClosed (levels : Array (LevelView Nat)) : Nat → Prop where
  | zero {l} : levels[l]? = some .zero → LevelClosed levels l
  | succ {l a} : levels[l]? = some (.succ a) → LevelClosed levels a → LevelClosed levels l
  | max {l a b} : levels[l]? = some (.max a b) → LevelClosed levels a → LevelClosed levels b →
      LevelClosed levels l
  | imax {l a b} : levels[l]? = some (.imax a b) → LevelClosed levels a → LevelClosed levels b →
      LevelClosed levels l

def allVariables : Nat := 2 ^ 64 - 1

/-- The stored metadata of a node is the specification of its term. -/
def MetaSpec (levels : Array (LevelView Nat)) (m : WireMeta) (t : Tree) : Prop :=
  m.free = t.freeBound ∧ m.loose = t.looseBound ∧
    (m.mask ≠ allVariables → ∀ j, (j < 64 ∧ m.mask.testBit j = true) ↔ t.Occurs j) ∧
    (m.poly = false → ∀ l ∈ t.levels, LevelClosed levels l)

/-- The level handles of a node record. -/
def nodeLevels : NodeView Nat → List Nat
  | .sort l => [l]
  | .const _ ls => ls
  | _ => []

/-- `MetadataAgrees`: every node of the projection unfolds, its level handles are in range and its metadata is
its specification. -/
def MetadataAgrees (V : ImageProjection) : Prop :=
  V.metadata.size = V.nodes.size ∧
    (∀ (i : Nat) n, V.nodes[i]? = some n → ∀ l ∈ nodeLevels n, l < V.levels.size) ∧
    ∀ i < V.nodes.size, ∃ t m, Unfolds V.nodes i t ∧ V.metadata[i]? = some m ∧
      MetaSpec V.levels m t

end Leap.Image
