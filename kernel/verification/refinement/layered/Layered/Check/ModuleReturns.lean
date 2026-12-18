import Layered.Check.ModuleCommit
import Layered.Check.ModuleDirectImports
import Layered.Check.ModuleManifestWrites
import Layered.Check.ModulePayloadWrites
import Layered.Check.NativeFrame
import Layered.Check.NativeVerdicts
import Layered.Session.Names
import Layered.Session.Spelling
import Layered.Session.Flush

/-! # Artifact bind and decoder witnesses at returned calls -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement ModuleWire
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session

namespace Layered.Check.ModuleCodec

/-- Pointwise extension of decoded term cells across a scope storage step. -/
abbrev TermCellsExtends (a b : scope_backend.Storage) : Prop :=
  ∀ slot value, termCell a slot = some value → termCell b slot = some value

end Layered.Check.ModuleCodec
