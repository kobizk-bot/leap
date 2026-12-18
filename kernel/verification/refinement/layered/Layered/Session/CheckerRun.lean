import Layered.Session.Core
import Layered.Session.MapKeep
import Layered.Check.CheckEq
import Layered.Check.Checker
import Layered.Check.TermStep

/-!
# What a checker run keeps of its terms

A checker grows its terms by scope writes, locals and level interning, and an engine call leaves them alone (`EnginePost.sameT`). `TermsRun t t'` collects what such growth keeps: terms whose store, level arena and instantiation cache are well formed, which keep every older term and level cell, and whose term, level and level-map arenas keep their backing.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- What a checker run leaves of the terms it started from. -/
structure TermsRun (t t' : term.Terms) : Prop where
  store : StoreOK t'.u.levels t'.scope
  levels : LevelArenaWF t'.u.levels
  inst : InstOK t'
  xN : TermArenasExtend t.scope t'.scope
  xL : ArenaExtends t.u.levels t'.u.levels
  map : MapKeep t t'
  backing : TermsFlatBasesKept t t'

end Layered.Session
