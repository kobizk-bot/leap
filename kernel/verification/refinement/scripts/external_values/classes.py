"""Linked values without a value comparison, by reviewed class.

None of these is compared directly. Each class names what stands behind its rows, and the gate checks the class's
premise on the stamped image:

* `boundary delegation`: the body only hands its arguments to an I/O or dispatch boundary. The `rfl` equation in
  `BoundaryDelegations.lean` (elaborated by the gate) states the delegation for all arguments, and the probe's
  `classed_properties` asserts on the Rust side that the delegating function agrees with its target (`String` and
  `Vec` hashing under one hasher, `Arc<T>` and `&T` formatting as `T`, `BigUint`'s formatters as `pad_integral` of the
  decimal digits under width, fill, zero, `+` and `#` flags against a `pad` control, the derived `Debug` of
  `ParseBigIntError`).
* `contract row`: the value is an opaque subtype constant whose only content is its contract (a capacity at least the
  length, an iteration order that is a permutation of the entries). The capacity and order sites quantify over every
  value; the probe asserts the contract (each entry iterated once, capacity at least the length). The model makes
  the order a function of the map's value, while two Rust maps with equal contents and different histories can
  iterate differently, and it fixes no allocation size: a transfer through a generated caller needs that caller's
  result not to depend on the order, or to sort it.
* `by specification`: a proved equation to a directly compared row.
* `proof device`: a definition no trusted object depends on. `gen-host-graph.py` refuses every generated body core
  and arm equation that calls it (its `REFUSED` set), so every runtime reach goes through a wired host site.
* `unused`: a template name that no generated declaration of `Kernel.Types` or `Kernel.Funs` uses, in its type, its
  body or a recursor rule (the elaborated walk of `UNUSED_CHECK`, with a constant the generated kernel uses as its
  rejecting control). For a field read only by comparison fixtures the walk also rejects a projection node on its
  structure and a use of the structure's constructor or eliminators.
* `Lean-derived instance`: an instance Lean derives on a model type; it has no Rust counterpart, is no template name
  and no generated declaration uses it (the same walk).
"""
import importlib.util
import re
import subprocess

from check_external_templates import ROOT


def refused_symbols():
    """The generator's set of symbols no generated core may call."""
    spec = importlib.util.spec_from_file_location("gen_host_graph", ROOT.parent / "aeneas" / "gen-host-graph.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.REFUSED

DELEGATIONS = {
    "alloc.string.String.Insts.CoreHashHash.hash": "string_hash",
    "alloc.vec.Vec.Insts.CoreHashHash.hash": "vec_hash",
    "alloc.sync.Arc.Insts.CoreFmtDisplay.fmt": "arc_display",
    "Shared0T.Insts.CoreFmtDisplay.fmt": "ref_display",
    "alloc.sync.Arc.Insts.CoreFmtDebug.fmt": "arc_debug",
    "num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt": "biguint_debug",
    "num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt": "biguint_display",
    "num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt": "parse_error_debug",
    "Shared0T.Insts.CoreHashHash.hash": "ref_hash",
    "rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.hash_one": "fx_hash_one",
    "core.hash.BuildHasher.hash_one.default": "hash_one_default",
    "flat.mapped.Mapped.new": "mapped_new",
    "parse.catch_worker": "catch_worker",
    "std.path.Path.Insts.CoreConvertAsRefPath.as_ref": "path_as_ref",
    "limits.CancelToken.poll": "cancel_token_poll",
    "limits.DECLARING.limitsCopy": "declaring_limits_copy",
    "alloc.io.buffered.IntoInnerError.into_error": "into_inner_error_into_error",
}
# Each key names its row in host-rows.tsv. The loader gate checks the linked
# equation and the observable Rust delegation under the indicated interpretation.
HOST_ROWS = {
    "flat.mapped.Mapped.Insts.CoreCloneClone.clone": "carrier identity; Stable backing across the original and its clones",
    "flat.mapped.Mapped.read": "the backing's AsRef result the handle holds; Stable backing",
    "flat.bad": "arbitrary message relative to invalidDataError; Rust InvalidData and display",
    "snapshot.thaw.refused": "arbitrary message relative to otherError; both generated literals and Rust kind/display",
    "parse.artifact.io.section_hash": "exact slice and 32-byte result of blake3Digest; Rust delegates to locked BLAKE3",
    "limits.NEVER": "static NEVER AtomicBool cell 1 initialized false",
    "limits.CancelToken.never": "CancelToken wrapping static NEVER cell 1",
    "limits.DECLARING": "static DECLARING TLS key 0",
    "limits.Limits.declaring": "TLS LocalKeyCell.get on DECLARING key 0",
    "core.sync.atomic.AtomicU64Align8U64.new": "static CHECKPOINTS AtomicU64 cell 0 initialized to v",
    "std.fs.OpenOptions.new": "default OpenOptions flags (all false) consumed by OpenOptions.open",
    "std.fs.OpenOptions.write": "sets writeFlag on OpenOptions consumed by OpenOptions.open",
    "std.fs.OpenOptions.create_new": "sets createNewFlag on OpenOptions consumed by OpenOptions.open",
    "std.thread.builder.Builder.new": "default thread Builder (no name, default stack) consumed by Builder.spawn",
    "std.thread.builder.Builder.name": "sets threadName on thread Builder consumed by Builder.spawn",
    "std.thread.builder.Builder.stack_size": "sets stackSize on thread Builder consumed by Builder.spawn",
}

CONTRACTS = {
    "std.collections.hash.map.HashMap.capacity": "CapacitySites: every capacity value",
    "std.collections.hash.map.HashMap.capacity.sealed": "CapacitySites: sealed carrier of HashMap.capacity",
    "std.collections.hash.map.HashMap.capacity.source": "CapacitySites: source value of HashMap.capacity",
    "KernelModel.mapCapacity": "CapacitySites: every capacity value",
    "KernelModel.mapCapacityVal": "CapacitySites: every capacity value",
    "std.collections.hash.map.HashMap.iter": "OrderSites: every permutation",
    "std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter":
        "OrderSites: every permutation",
    "SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter":
        "OrderSites: every permutation",
    "KernelModel.mapOrder": "OrderSites: every permutation",
    "KernelModel.mapOrderVal": "OrderSites: every permutation",
    "KernelModel.setOrder": "OrderSites: every permutation",
    "KernelModel.setOrderVal": "OrderSites: every permutation",
    "std.collections.hash.map.HashMap.keys": "OrderSites: every permutation",
    "SharedAHashSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter": "OrderSites: every permutation",
}
PROOF_DEVICES = {
    "alloc.sync.Arc.get_mut", "alloc.vec.Vec.capacity", "core.sync.atomic.AtomicBoolAlign1U8.load",
    "std.sync.once_lock.OnceLock.new", "std.sync.once_lock.OnceLock.get_or_init",
    "std.sync.once_lock.OnceLock.get_mut", "std.sync.once_lock.OnceLock.take",
    "std.sync.poison.mutex.Mutex.new", "std.sync.poison.mutex.Mutex.lock", "alloc.string.String.capacity",
    "core.mem.size_of_val",
}
SEALED_PROOF_DEVICES = {f"{n}.{s}" for n in PROOF_DEVICES for s in ("sealed", "source")}
# Rows proved equal to a direct row: the row, the direct row it rests on, and the equation.
SPECIFIED = {
    "KernelModel.FiniteMap.lookup": ("std.collections.hash.map.HashMap.get",
                                     "HelperRelations.lookup_by_get: hashMap_get_spec under EqSpec and identity borrow"),
}
UNUSED = {"core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.count"}
DERIVED = {
    "core.num.error.instDecidableEqParseIntError",
    "core.num.niche_types.instDecidableEqNonZeroUsizeInner",
    "core.num.niche_types.instDecidableEqNonZeroUsizeInner.decEq",
    "core.num.nonzero.instDecidableEqNonZero",
    "core.num.nonzero.instDecidableEqNonZero.decEq",
    "core.str.error.instDecidableEqUtf8Error",
    "core.str.error.instDecidableEqUtf8Error.decEq",
    "num_bigint.biguint.instInhabitedBigUint",
    "num_bigint.instDecidableEqBigIntErrorKind",
    "num_bigint.instDecidableEqParseBigIntError",
    "num_bigint.instDecidableEqParseBigIntError.decEq",
    "num_bigint.instInhabitedBigIntErrorKind",
    "num_bigint.instInhabitedParseBigIntError",
}
# Fields read only by comparison fixtures: no directly compared definition and no generated declaration reads them.
FIXTURE_FIELDS = {"num_bigint.ParseBigIntError.kind"}
# Fields whose observers are related in `TypeFields.lean`: the field and the relating theorems.
OBSERVED = {
    "KernelModel.FiniteMap.entries": ("map_len_entries", "map_get_contents"),
    "std.collections.hash.map.HashMap.contents": ("map_len_entries", "map_get_contents"),
    "std.collections.hash.set.HashSet.map": ("set_map_observers",),
    "limits.CancelToken.flag": ("cancel_token_flag",),
}


def classes():
    """Each classed row's class and evidence."""
    rows = {}
    for n, thm in DELEGATIONS.items():
        rows[n] = ("boundary delegation", f"BoundaryDelegations.{thm}")
    for n, why in HOST_ROWS.items():
        rows[n] = ("signed host row", f"host-rows.tsv: {n}; {why}")
    for n, why in CONTRACTS.items():
        rows[n] = ("contract row", why)
    for n, (direct, why) in SPECIFIED.items():
        rows[n] = ("by specification", f"{why}; rests on the direct row {direct}")
    for n in PROOF_DEVICES | SEALED_PROOF_DEVICES:
        rows[n] = ("proof device", "gen-host-graph.py REFUSED + Refused.refusedClosure: no generated core or arm equation calls it")
    for n in UNUSED:
        rows[n] = ("unused", "no generated body mentions it")
    for n in DERIVED:
        rows[n] = ("Lean-derived instance", "no template name, no generated body mentions it")
    return rows


# The walked constants are the generated declarations; the control is a template they call.
CONTROL = "std.collections.hash.map.HashMap.get"
UNUSED_CHECK = """module
import all Kernel.Types
import all Kernel.Funs
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- A field is read by naming its projection, through a projection node or by eliminating its structure.
  let structs : List Name := [@STRUCTS@]
  let mut watched : List Name := [
    @NAMES@]
  for st in structs do
    let some (.inductInfo i) := env.find? st | throwError "expected the structure {st}"
    watched := watched ++ i.ctors ++ ([`rec, `casesOn, `recOn].map (st ++ ·)).filter env.contains
  let control : Name := ``@CONTROL@
  let mut found := false
  for (n, c) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless [`Kernel.Types, `Kernel.Funs].contains env.allImportedModuleNames[idx.toNat]! do continue
    let mut exprs := [c.type]
    if let some body := c.value? (allowOpaque := true) then exprs := body :: exprs
    if let .recInfo r := c then exprs := exprs ++ r.rules.map (·.rhs)
    for e in exprs do
      let used := e.getUsedConstantsAsSet
      if used.contains control then found := true
      for w in watched do
        if used.contains w then throwError "generated declaration {n} uses {w}"
      if let some (.proj s _ _) := e.find? fun x => match x with | .proj s _ _ => structs.contains s | _ => false then
        throwError "generated declaration {n} projects a field of {s}"
  unless found do throwError "the walk found no use of the control {control}"
  logInfo m!"{watched.length} classed linked values and eliminators are used by no generated declaration"
"""


def unused_walk(output, names):
    """Run the elaborated walk over `Kernel.Types` and `Kernel.Funs`; return its errors."""
    lean = output / "ClassedUnused.lean"
    structs = sorted({n.rsplit(".", 1)[0] for n in FIXTURE_FIELDS})
    lean.write_text(UNUSED_CHECK.replace("@NAMES@", ",\n    ".join(f"``{n}" for n in sorted(names)))
                    .replace("@STRUCTS@", ", ".join(f"``{n}" for n in structs)).replace("@CONTROL@", CONTROL))
    proc = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(lean)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "classed-unused.log").write_text(proc.stdout)
    return [] if proc.returncode == 0 else [f"classed-unused walk failed: {output / 'classed-unused.log'}"]



REFUSAL_PRELUDE = """import LeapRefinement.Host.Refused
import LeapRefinement.Host.Recorded
import Kernel
open Aeneas Aeneas.Std Result Kernel Leap.Host
"""
# Each control must be rejected: a lifted source function, a branch on a proposition naming a device, an opaque wrapper,
# a helper running, branching on or passing on its function argument, a device in a type `Classical.choice` reads
# (directly, through a `let`, a wrapper, a local or higher-order function, a structure field, a match or recursor, a
# type-valued definition or an inductive type's constructor), and a specification read back by projection or
# eliminator.
REFUSAL_CONTROLS = {
    "Lift": "def liftedSource {T : Type} (a : alloc.sync.Arc T) := verified_exclusive.arc_exclusive_mut a\n",
    "Decide": "noncomputable def branch (a : alloc.sync.Arc U32) : Bool :=\n"
              "  @decide (alloc.sync.Arc.get_mut Unit a = ok (some a, fun o => o.getD a)) (Classical.propDecidable _)\n",
    "Opaque": "opaque hiddenGetMut : alloc.sync.Arc U32 → Result ((Option U32) × (Option U32 → alloc.sync.Arc U32)) :=\n"
              "  fun a => alloc.sync.Arc.get_mut Unit a\n"
              "def viaOpaque (a : alloc.sync.Arc U32) := hiddenGetMut a\n",
    "ReadCall": "def readCall {call : Unit → Unit → Result ((Option U32) × (Option U32 → alloc.sync.Arc U32))} :=\n"
                "  call () ()\n"
                "def viaReadCall (a : alloc.sync.Arc U32) := @readCall (fun _ _ => alloc.sync.Arc.get_mut Unit a)\n",
    "DecideCall": "noncomputable def decideCall {call : Unit → Result ((Option U32) × (Option U32 → alloc.sync.Arc U32))}\n"
                  "    (a : alloc.sync.Arc U32) : Bool :=\n"
                  "  @ite _ (call () = ok (some a, fun o => o.getD a)) (Classical.propDecidable _) true false\n"
                  "noncomputable def viaDecideCall (a : alloc.sync.Arc U32) :=\n"
                  "  @decideCall (fun _ => alloc.sync.Arc.get_mut Unit a) a\n",
    "ChoiceSubtype": "noncomputable def choiceSubtype (a : alloc.sync.Arc U32) :=\n"
                     "  (Classical.choice (⟨⟨_, rfl⟩⟩ : Nonempty { x // x = alloc.sync.Arc.get_mut Unit a })).val\n",
    "ChoiceVector": "noncomputable def choiceVector (a : alloc.sync.Arc U32) : Nat :=\n"
                    "  (Classical.choice (⟨Vector.replicate _ ()⟩ :\n"
                    "    Nonempty (Vector Unit (sizeOf (alloc.sync.Arc.get_mut Unit a))))).toArray.size\n",
    "ChoiceLet": "noncomputable def choiceLet (a : alloc.sync.Arc U32) :=\n"
                 "  let T : Type := { x // x = alloc.sync.Arc.get_mut Unit a }\n"
                 "  (Classical.choice (⟨⟨_, rfl⟩⟩ : Nonempty T)).val\n",
    "ChoiceWrapped": "noncomputable def choiceWrapped (a : alloc.sync.Arc U32) : Nat :=\n"
                     "  (Classical.ofNonempty : Vector Unit (sizeOf (alloc.sync.Arc.get_mut Unit a))).toArray.size\n",
    "ChoiceOwnWrapper": "noncomputable def pick (α : Type) [Nonempty α] : α := Classical.ofNonempty\n"
                        "noncomputable def choiceOwnWrapper (a : alloc.sync.Arc U32) : Nat :=\n"
                        "  (pick (Vector Unit (sizeOf (alloc.sync.Arc.get_mut Unit a)))).toArray.size\n",
    "LocalCall": "def localCall {call : Unit → Result ((Option U32) × (Option U32 → alloc.sync.Arc U32))}\n"
                 "    (run : (Unit → Result ((Option U32) × (Option U32 → alloc.sync.Arc U32))) →\n"
                 "      Result ((Option U32) × (Option U32 → alloc.sync.Arc U32))) := run call\n"
                 "def viaLocalCall (a : alloc.sync.Arc U32) :=\n"
                 "  @localCall (fun _ => alloc.sync.Arc.get_mut Unit a) (fun c => c ())\n",
    "DecideTypeDef": "def eqZeroType (n : Nat) : Type := { u : Unit // n = 0 }\n"
                     "noncomputable def decideTypeDef (a : alloc.sync.Arc U32) : Bool :=\n"
                     "  @decide (Nonempty (eqZeroType (sizeOf (alloc.sync.Arc.get_mut Unit a)))) (Classical.propDecidable _)\n",
    "DecideAlias": "def hasElem (α : Type) : Prop := Nonempty α\n"
                   "noncomputable def decideAlias (a : alloc.sync.Arc U32) : Bool :=\n"
                   "  @decide (hasElem { u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit a)) = 0 }) (Classical.propDecidable _)\n",
    "ChoiceLetFn": "noncomputable def choiceLetFn (a : alloc.sync.Arc U32) : Nat :=\n"
                   "  let k : ∀ (α : Type), Nonempty α → (α → Nat) → Nat := fun _ h f => f (Classical.choice h)\n"
                   "  k (Vector Unit (sizeOf (alloc.sync.Arc.get_mut Unit a))) ⟨Vector.replicate _ ()⟩ (fun v => v.toArray.size)\n",
    "ChoiceHO": "def hoApply (k : ∀ (α : Type), Nonempty α → (α → Nat) → Nat) (α : Type) (h : Nonempty α)\n"
                "    (f : α → Nat) : Nat := k α h f\n"
                "noncomputable def choiceHO (a : alloc.sync.Arc U32) : Nat :=\n"
                "  hoApply (fun _ h f => f (Classical.choice h)) (Vector Unit (sizeOf (alloc.sync.Arc.get_mut Unit a))) ⟨Vector.replicate _ ()⟩\n"
                "    (fun v => v.toArray.size)\n",
    "ChoiceOverApp": "noncomputable def getPicker (_ : Unit) : ∀ (α : Type), Nonempty α → (α → Nat) → Nat :=\n"
                     "  id (fun _ h f => f (Classical.choice h))\n"
                     "noncomputable def choiceOverApp (a : alloc.sync.Arc U32) : Nat :=\n"
                     "  getPicker () (Vector Unit (sizeOf (alloc.sync.Arc.get_mut Unit a))) ⟨Vector.replicate _ ()⟩ (fun v => v.toArray.size)\n",
    "ReadBackRec": "def sig : Signature := ⟨Empty, fun _ => Unit, fun _ => Unit⟩\n"
                   "noncomputable def specified (a : alloc.sync.Arc U32) :\n"
                   "    Equation (σ := sig) (fun k => nomatch k) ((Option U32) × (Option U32 → alloc.sync.Arc U32)) :=\n"
                   "  ⟨alloc.sync.Arc.get_mut Unit a, fun q => ok ((none, fun _ => a), q), sorry⟩\n"
                   "noncomputable def readBackRec (a : alloc.sync.Arc U32) :=\n"
                   "  Equation.casesOn (motive := fun _ => Result ((Option U32) × (Option U32 → alloc.sync.Arc U32)))\n"
                   "    (specified a) (fun source _ _ => source)\n",
    "ProdBypass": "noncomputable def prodBypass (a : alloc.sync.Arc U32) : Bool :=\n"
                  "  @decide (Nonempty (Prod.mk { u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit a)) = 0 } ()).1) (Classical.propDecidable _)\n",
    "PropProdBypass": "noncomputable def propProdBypass (a : alloc.sync.Arc U32) : Bool :=\n"
                      "  @decide (Prod.mk (Nonempty { u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit a)) = 0 }) ()).1 (Classical.propDecidable _)\n",
    "LetBoxBypass": "noncomputable def letBoxBypass (a : alloc.sync.Arc U32) : Bool :=\n"
                    "  let b : Prod Type Unit := ({ u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit a)) = 0 }, ())\n"
                    "  @decide (Nonempty b.1) (Classical.propDecidable _)\n",
    "PolyFnBypass": "noncomputable def choosePoly {α : Type 1} (f : α → Type) (x : α) : Bool :=\n"
                    "  @decide (Nonempty (f x)) (Classical.propDecidable _)\n"
                    "noncomputable def polyFnBypass (a : alloc.sync.Arc U32) : Bool :=\n"
                    "  choosePoly (fun T => T) { u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit a)) = 0 }\n",
    "DecideBox": "structure Box where\n  α : Type\n"
                 "noncomputable def decideBox (a : alloc.sync.Arc U32) : Bool :=\n"
                 "  @decide (Nonempty (Box.α ⟨{ u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit a)) = 0 }⟩)) (Classical.propDecidable _)\n",
    "ChoicePacked": "structure Packed where\n  α : Type\n  val : α → Nat\n  ne : Nonempty α\n"
                    "noncomputable def pickNat (p : Packed) : Nat := p.val (Classical.choice p.ne)\n"
                    "noncomputable def choicePacked (a : alloc.sync.Arc U32) : Nat :=\n"
                    "  pickNat ⟨{ m : Nat // m = (sizeOf (alloc.sync.Arc.get_mut Unit a)) }, Subtype.val, ⟨⟨(sizeOf (alloc.sync.Arc.get_mut Unit a)), rfl⟩⟩⟩\n",
    "ChoiceField": "structure S where\n  pick : (α : Type) → Nonempty α → (α → Nat) → Nat\n"
                   "noncomputable def inst : S := ⟨fun _ ne v => v (Classical.choice ne)⟩\n"
                   "noncomputable def choiceField (a : alloc.sync.Arc U32) : Nat :=\n"
                   "  inst.pick { m : Nat // m = (sizeOf (alloc.sync.Arc.get_mut Unit a)) } ⟨⟨(sizeOf (alloc.sync.Arc.get_mut Unit a)), rfl⟩⟩ Subtype.val\n",
    "ChoiceMatch": "structure Packed where\n  α : Type\n  val : α → Nat\n  ne : Nonempty α\n"
                   "noncomputable def pickMatch (p : Packed) : Nat :=\n"
                   "  match p with\n  | ⟨_, val, ne⟩ => val (Classical.choice ne)\n"
                   "noncomputable def choiceMatch (a : alloc.sync.Arc U32) : Nat :=\n"
                   "  pickMatch ⟨{ m : Nat // m = (sizeOf (alloc.sync.Arc.get_mut Unit a)) }, Subtype.val, ⟨⟨(sizeOf (alloc.sync.Arc.get_mut Unit a)), rfl⟩⟩⟩\n",
    "ChoiceRec": "structure Packed where\n  α : Type\n  val : α → Nat\n  ne : Nonempty α\n"
                 "noncomputable def choiceRec (a : alloc.sync.Arc U32) : Nat :=\n"
                 "  Packed.rec (motive := fun _ => Nat) (fun _ val ne => val (Classical.choice ne))\n"
                 "    (⟨{ m : Nat // m = (sizeOf (alloc.sync.Arc.get_mut Unit a)) }, Subtype.val, ⟨⟨(sizeOf (alloc.sync.Arc.get_mut Unit a)), rfl⟩⟩⟩ : Packed)\n",
    "DecideClosedType": "def TT : Type := { u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit 0#u32)) = 0 }\n"
                        "noncomputable def decideClosedType : Bool := @decide (Nonempty TT) (Classical.propDecidable _)\n",
    "InductiveCtor": "inductive W where\n  | mk (x : { u : Unit // (sizeOf (alloc.sync.Arc.get_mut Unit 0#u32)) = 0 })\n"
                     "noncomputable def decideInductive : Bool := @decide (Nonempty W) (Classical.propDecidable _)\n",
    "ReadBack": "def sig : Signature := ⟨Empty, fun _ => Unit, fun _ => Unit⟩\n"
                "noncomputable def specified (a : alloc.sync.Arc U32) :\n"
                "    Equation (σ := sig) (fun k => nomatch k) ((Option U32) × (Option U32 → alloc.sync.Arc U32)) :=\n"
                "  ⟨alloc.sync.Arc.get_mut Unit a, fun q => ok ((none, fun _ => a), q), sorry⟩\n"
                "noncomputable def readBack (a : alloc.sync.Arc U32) := (specified a).source\n",
    "SealedCarrier": "noncomputable def viaSealed (a : alloc.sync.Arc U32) := (alloc.sync.Arc.get_mut.sealed Unit a).1\n",
    "SealedSource": "def viaSource (a : alloc.sync.Arc U32) := alloc.sync.Arc.get_mut.source Unit a\n",
}


def refusal_premise(output):
    """The proof-device premise: each generated body module ends with `refuse_in_cores` over every proof device,
    `Host/Boundary.lean` ends with `refuse_in_arms` over every proof device, `Host/Generated/Rules.lean` checks its
    site rules with `check_host_rules`, and the check rejects every control (including `.sealed` and `.source`)."""
    errors = []
    host = ROOT / "src/LeapRefinement/Host"
    body_modules = sorted((host / "Generated/Bodies").glob("*.lean")) + sorted((host / "Twin/Bodies").glob("*.lean"))
    if not body_modules:
        errors.append("no generated body modules under Host/Generated/Bodies or Host/Twin/Bodies")
    for module in body_modules:
        text = module.read_text()
        found = re.findall(r"^refuse_in_cores \[([^\]]*)\] with \[", text, re.M)
        listed = {n.strip() for n in found[0].split(",")} if len(found) == 1 else set()
        if missing := sorted(PROOF_DEVICES - listed):
            errors.append(f"{module.relative_to(ROOT)} does not refuse the proof devices {missing}")
    boundary = host / "Boundary.lean"
    found_arms = re.findall(r"^refuse_in_arms \[([^\]]*)\] at armEquation\b", boundary.read_text(), re.M)
    listed_arms = {n.strip() for n in found_arms[0].split(",")} if len(found_arms) == 1 else set()
    if missing := sorted(PROOF_DEVICES - listed_arms):
        errors.append(f"{boundary.relative_to(ROOT)} does not refuse the proof devices {missing}")
    rules = host / "Generated/Rules.lean"
    if not re.search(r"^check_host_rules Generated within @id Leap\.Host\.Generated\.Site\b", rules.read_text(), re.M):
        errors.append(f"{rules.relative_to(ROOT)} does not end with check_host_rules")
    for label, body in REFUSAL_CONTROLS.items():
        control = output / f"RefusalControl{label}.lean"
        control.write_text(REFUSAL_PRELUDE + body + "refuse_in_cores [alloc.sync.Arc.get_mut] with []\n")
        proc = subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(control)], cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        expected = "alloc.sync.Arc.get_mut"
        if proc.returncode != 1 or (f"reaches the refused symbol {expected}" not in proc.stdout):
            errors.append(f"refusal control {label} was accepted: {proc.stdout[-500:]}")
    return errors

def missing_host_evidence(required, checked, host_rows):
    return set(required) - {name for name, theorem in host_rows if (name, theorem) in checked}


def check(output, inventory, direct, templates, fixtures, delegations, host, typefields, references, host_rows):
    """The classes' premises on the stamped image: `fixtures` are the comparison fixtures, `delegations`,
    `host` and `typefields` the texts of `BoundaryDelegations.lean`, the host models and `TypeFields.lean`."""
    errors = []
    rows = classes()
    required = set(HOST_ROWS)
    if len(host_rows) != len(required) or {name for name, _ in host_rows} != required:
        errors.append("host-rows.tsv must list each signed host symbol exactly once")
    if missing := missing_host_evidence(required, references, host_rows):
        errors.append(f"signed host rows missing a checked equation: {sorted(missing)}")
    # Removing either side of the relation must make a real row fail.
    control = ("flat.bad", "LoaderHostRows.bad")
    for checks, rows_in_table in ((references - {control}, host_rows), (references, set(host_rows) - {control})):
        if control[0] not in missing_host_evidence(required, checks, rows_in_table):
            errors.append("host-row control accepted flat.bad without its equation or table entry")
    if stale := sorted((set(rows) | FIXTURE_FIELDS | set(OBSERVED)) - set(inventory)):
        errors.append(f"classed rows that are not linked values: {stale}")
    if compared := sorted((set(rows) | FIXTURE_FIELDS | set(OBSERVED)) & direct):
        errors.append(f"classed rows that are compared directly: {compared}")
    for n, thm in DELEGATIONS.items():
        if not re.search(rf"^theorem {re.escape(thm)}\b", delegations, re.M):
            errors.append(f"{n}: no delegation equation {thm}")
    for n, thms in OBSERVED.items():
        for thm in thms:
            if not re.search(rf"^theorem {re.escape(thm)}\b", typefields, re.M):
                errors.append(f"{n}: no observer relation {thm}")
    for n, (row, _) in SPECIFIED.items():
        if row not in direct:
            errors.append(f"{n}: its specification row {row} is not compared directly")
    if unrefused := sorted(PROOF_DEVICES - refused_symbols()):
        errors.append(f"proof devices the generator does not refuse: {unrefused}")
    errors += refusal_premise(output)
    for n in UNUSED - templates:
        errors.append(f"{n}: classed unused but not a template name")
    for n in DERIVED & templates:
        errors.append(f"{n}: classed Lean-derived but a template name")
    for n in FIXTURE_FIELDS:
        readers = {c for c, row in inventory.items() if n in row["deps"] and c != n}
        if not readers or not readers <= fixtures:
            errors.append(f"{n}: read by {sorted(readers - fixtures)} beside the comparison fixtures")
    return errors + unused_walk(output, UNUSED | DERIVED | FIXTURE_FIELDS)
