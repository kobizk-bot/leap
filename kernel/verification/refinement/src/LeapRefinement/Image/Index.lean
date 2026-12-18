module

public import LeapRefinement.Image.Hash
public import LeapRefinement.Image.Projection

/-!
# Index integrity

`IndexIntegrity f bytes V`: what the derived sections of an image must be relative to its
decoded projection `V`. Each clause is what a reader of the image relies on.

* `NAME_TABLE` resolves a name key to the handle of the `NAMES` record holding it, `LEVEL_TABLE` a level view to
  the first `LEVELS` record holding it and `DISPLAY_TABLE` a display string to the least `NAMES` handle with that
  display, at every key, absent keys included. The probe, its bound and its absent outcome are those of
  `Image/Hash.lean`; it reads records through `pageGet`, which under a full decode is the record decoder itself,
  since every record decodes. Name keys are pairwise distinct among the records: declarations and every name observation are
  keyed by name handle, so one name must have one handle. Levels and displays may repeat.
* `DECL_INDEX`: word `k` is `0` when no `DECLS` record has key `k` and otherwise one plus the index of that
  record; every declaration key is below the index's length. Declaration keys are strictly increasing: distinct
  keys make the index a function, and the signed source premise orders the catalogue by increasing key.
* `HINTS`: every hinted id is a node of the image with a bucket key. A reader takes a hint candidate only after
  comparing its fingerprint and structure with the probe, so reading relies on nothing here and hints may miss;
  the clause is what re-encoding a loaded base relies on, which computes the bucket key of every hinted node.
* `FREE_NAMES` holds exactly the pairs `(v, i)` with node `i` the free variable `v`, in any order, and no variable
  has two free nodes. The reader fills its free-variable map only from this section and relies on the map being
  sound, complete and unique. Free-variable nodes are the one kind of node that is canonical; other node
  handles are not, and two nodes may have the same structure.

This file defines part of the format that the end statement's external-bytes premise reads.
It is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The first index satisfying `p`, as a lookup result. -/
def firstIndex {α : Type} (xs : Array α) (p : α → Bool) : Readback Nat :=
  match xs.findIdx? p with
  | some j => .present j
  | none => .absent

/-- `hint_index::key`: the bucket of a node in an index over `nodes` nodes and `names` names. -/
def hintKey (nodes names : Nat) : NodeView Nat → Option Nat
  | .app f _ | .lam f _ | .pi f _ | .letE f _ _ | .proj _ _ f => if f < nodes then some f else none
  | .const c _ => if c < names ∧ nodes + c < 2 ^ 32 then some (nodes + c) else none
  | _ => if nodes + names < 2 ^ 32 then some (nodes + names) else none

/-- The free-variable cache of the nodes `nodes`: each free-variable node with its variable, in node order. -/
def freeSpec (nodes : Array (NodeView Nat)) : List (Nat × Nat) :=
  (List.range nodes.size).filterMap fun i =>
    match nodes[i]? with
    | some (NodeView.free v) => some (v, i)
    | _ => none

/-- Word `k` of the dense declaration index of the declarations `decls`. -/
def declIndexWord (decls : Array (RowView Nat)) (k : Nat) : Nat :=
  match decls.findIdx? (·.name = k) with
  | some j => j + 1
  | none => 0

/-- `IndexIntegrity f bytes V`: the derived sections of the image are what `V` requires of them. -/
def IndexIntegrity (f : ImageFormat) (b : ByteArray) (V : ImageProjection) : Prop :=
  ∃ d, loadDirectory f b = .ok d ∧
    V.keys.toList.Nodup ∧
    (∀ k, lookupName b d k = firstIndex V.keys (· = k)) ∧
    (∀ s, lookupDisplay b d s = firstIndex V.display (· = s)) ∧
    (∀ u, lookupLevel b d u = firstIndex V.levels (· = u)) ∧
    V.decls.toList.Pairwise (fun r s => r.name < s.name) ∧
    (∀ row ∈ V.decls, row.name < d.countOf DECL_INDEX) ∧
    (∀ k < d.countOf DECL_INDEX, u32At b d DECL_INDEX k = some (declIndexWord V.decls k)) ∧
    (∃ ids, hintIds b d = some ids ∧
      ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome) ∧
    (freeSpec V.nodes).Pairwise (fun p q => p.1 ≠ q.1) ∧
    ∃ pairs, freeNamePairs b d = some pairs ∧ pairs.Perm (freeSpec V.nodes)

end Leap.Image
