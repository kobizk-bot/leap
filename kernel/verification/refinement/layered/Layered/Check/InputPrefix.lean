import Layered.Check.KnownResolutions
import LeapRefinement.Terms.Store

/-! # Prefix and context relations between inputs -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

/-- Each of the six node arenas and the level arena of `a` is a prefix of `b`'s. The free-bound cache
`free_bounds` is not compared: freezing flushes the free tail into it. -/
structure TermsPrefix (a b : term.Terms) : Prop where
  packed : arenaVals a.scope.packed <+: arenaVals b.scope.packed
  extra : arenaVals a.scope.extra <+: arenaVals b.scope.extra
  level_args : arenaVals a.scope.level_args <+: arenaVals b.scope.level_args
  wide_masks : arenaVals a.scope.wide_masks <+: arenaVals b.scope.wide_masks
  nats : arenaVals a.scope.nats <+: arenaVals b.scope.nats
  strs : arenaVals a.scope.strs <+: arenaVals b.scope.strs
  levels : arenaVals a.u.levels <+: arenaVals b.u.levels

theorem TermsPrefix.refl (a : term.Terms) : TermsPrefix a a :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _⟩

theorem TermsPrefix.trans {a b c : term.Terms} (h1 : TermsPrefix a b) (h2 : TermsPrefix b c) :
    TermsPrefix a c :=
  ⟨h1.packed.trans h2.packed, h1.extra.trans h2.extra, h1.level_args.trans h2.level_args,
    h1.wide_masks.trans h2.wide_masks, h1.nats.trans h2.nats, h1.strs.trans h2.strs,
    h1.levels.trans h2.levels⟩

/-- The six node arenas of two stores hold the same values; the free-bound cache is not compared. -/
structure TermArenasEq (a b : scope_backend.Storage) : Prop where
  packed : arenaVals a.packed = arenaVals b.packed
  extra : arenaVals a.extra = arenaVals b.extra
  level_args : arenaVals a.level_args = arenaVals b.level_args
  wide_masks : arenaVals a.wide_masks = arenaVals b.wide_masks
  nats : arenaVals a.nats = arenaVals b.nats
  strs : arenaVals a.strs = arenaVals b.strs

/-- The name arenas of one environment are prefixes of another's. -/
def NamesPrefix (e e' : env.Environment) : Prop :=
  arenaVals e.names <+: arenaVals e'.names ∧ arenaVals e.name_keys <+: arenaVals e'.name_keys

/-- `text` is an entry of the extracted `synthetic.SPELLINGS`. -/
def SpellingText (text : Str) : Prop := ∃ i : Nat, synthetic.SPELLINGS.val[i]? = some text

/-- The input's context resolves the kernel spellings as the input does now (`Input::refresh_context`
keeps it current, `parse/views.rs:815-824`). -/
def CachedContextOK (inp : parse.Input) : Prop :=
  KnownResolutions inp.env inp.context inp.context.known ∧
  inp.context.live = false ∧ inp.context.generation.val ≤ inp.generations.val ∧
  ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling inp text = Result.ok o →
    synthetic.resolve inp.env inp.context text = Result.ok o

/-- The input's context is the one `Context::new` builds from its generation, names and visibility mask, at a generation the
input has issued. -/
def ContextBuilt (inp : parse.Input) : Prop :=
  synthetic.Context.new inp.context.generation inp.context.names inp.context.«opaque» = Result.ok inp.context ∧
    inp.context.generation.val ≤ inp.generations.val

/-- Predicate stating that an input's trimmed arenas and maps have no packed flat backing
(`flat = none`), i.e., in-memory storage, where `trim_decoded_pages` is a literal no-op. -/
def InputUnpacked (inp : parse.Input) : Prop :=
  inp.t.scope.packed.base.flat = none ∧ inp.t.scope.extra.base.flat = none ∧
  inp.t.scope.level_args.base.flat = none ∧ inp.t.scope.wide_masks.base.flat = none ∧
  inp.t.scope.nats.base.flat = none ∧ inp.t.scope.strs.base.flat = none ∧
  inp.t.scope.free_bounds.base.flat = none ∧
  inp.t.u.levels.base.flat = none ∧
  inp.t.u.map.base.flat = none ∧
  inp.env.names.base.flat = none ∧
  inp.env.name_keys.base.flat = none ∧
  inp.env.name_map.flat = none ∧
  inp.env.name_intern.flat = none ∧
  inp.env.decls.flat = none

end Layered.Check
