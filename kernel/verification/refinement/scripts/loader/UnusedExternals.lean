module
import all Kernel.Types
import all Kernel.Funs
import Lean

open Lean Elab Command Aeneas Aeneas.Std

/-- External axioms classified as unused across the decoder and artifact host models. -/
private def unusedExternals : List Name := [
  ``alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.fold,
  ``alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.fold,
  ``core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.fold,
  ``core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.fold,
  ``core.iter.traits.iterator.Iterator.fold.default,
  ``core.io.write.Write.write_all.default,
  ``json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.fold,
  ``snapshot.path,
  ``std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.fold]

run_cmd do
  let env ← getEnv
  let mut unused : NameSet := {}
  for n in unusedExternals do
    unless (env.find? n).any (fun c => c.isAxiom) do
      throwError "expected a registered external axiom: {n}"
    unused := unused.insert n
  for (n, c) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless [`Kernel.Types, `Kernel.Funs].contains env.allImportedModuleNames[idx.toNat]! do continue
    let check (e : Expr) : CommandElabM Unit := do
      for dep in e.getUsedConstantsAsSet do
        if unused.contains dep then
          throwError "generated declaration {n} refers to external {dep} classified as unused"
    check c.type
    if let some body := c.value? (allowOpaque := true) then check body
    if let .recInfo r := c then
      for rule in r.rules do check rule.rhs
  logInfo m!"checked {unusedExternals.length} unused externals in Kernel.Types and Kernel.Funs"
