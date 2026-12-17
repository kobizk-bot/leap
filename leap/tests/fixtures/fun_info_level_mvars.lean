module

public meta import Lean.Meta.FunInfo
public section

opaque f [Inhabited α] : α → α
opaque g [Inhabited α] : α → α → α

open Lean Meta in
meta def funInfoProbe (n : Name) (us : List Level) (k : Option Nat) : MetaM String := do
  let info ← getFunInfo (mkConst n us) k
  let ps := info.paramInfo.toList.map fun p =>
    s!"({repr p.binderInfo} prop={p.isProp} dec={p.isDecInst} fwd={p.hasFwdDeps} back={p.backDeps} ho={p.higherOrderOutParam} dho={p.dependsOnHigherOrderOutParam})"
  return s!"{n} {k}: {ps} res={info.resultDeps}"

open Lean Meta in
/--
info: f none: [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
f (some 3): [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
f none: [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
f (some 3): [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
f none: [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
f (some 3): [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
g none: [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
g (some 3): [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
g none: [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
g (some 3): [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
g none: [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
g (some 3): [(Lean.BinderInfo.implicit prop=false dec=false fwd=true back=#[] ho=false dho=false), (Lean.BinderInfo.instImplicit prop=false dec=false fwd=false back=#[0] ho=false dho=false), (Lean.BinderInfo.default prop=false dec=false fwd=false back=#[0] ho=false dho=false)] res=#[0]
-/
#guard_msgs in
run_meta do
  let mut out := #[]
  for n in [``f, ``g] do
    let u ← mkFreshLevelMVar
    let v ← mkFreshLevelMVar
    assignLevelMVar v.mvarId! Level.zero.succ
    for us in [[u], [v], [Level.zero.succ]] do
      for k in [none, some 3] do
        out := out.push (← funInfoProbe n us k)
  logInfo (String.intercalate "\n" out.toList)
