import Lean
open Lean Meta

structure Results where
  n : Nat := 0

instance : Append Results := ⟨fun a b => ⟨a.n + b.n⟩⟩

def work (_cctx : Core.Context) (_ngen : NameGenerator) (_env : Environment) (_act : Name → MetaM Nat)
    (capacity start stop : Nat) : BaseIO Results :=
  pure ⟨capacity + start + stop⟩

/-- `act`, `constantsPerTask` and `capacityPerTask` are used only in the body of `go`, whose elaboration is postponed. -/
def create (ngen : NameGenerator) (env : Environment) (act : Name → MetaM Nat)
    (constantsPerTask capacityPerTask : Nat) : CoreM Nat := do
  let numModules := env.header.moduleData.size
  let cctx ← read
  let rec
    go (ngen : NameGenerator) (tasks : Array (Task Results)) (start cnt idx : Nat) := do
      if h : idx < numModules then
        let mdata := env.header.moduleData[idx]
        let cnt := cnt + mdata.constants.size
        if cnt > constantsPerTask then
          let (childNGen, ngen) := ngen.mkChild
          let t ← (work cctx childNGen env act capacityPerTask start (idx+1)).asTask
          go ngen (tasks.push t) (idx+1) 0 (idx+1)
        else
          go ngen tasks start cnt (idx+1)
      else
        if start < numModules then
          let (childNGen, _) := ngen.mkChild
          let t ← (work cctx childNGen env act capacityPerTask start numModules).asTask
          pure (tasks.push t)
        else
          pure tasks
    termination_by env.header.moduleData.size - idx
  let tasks ← go ngen #[] 0 0 0
  let r : Results := tasks.foldl (init := {}) (· ++ ·.get)
  return r.n
