//! Declarations that checking finds by their spelling rather than through submitted syntax: the builtins
//! (`nbe::Known`), the reserved signatures, the binder annotation gadgets and the quotient's prerequisites. Everything else
//! a check reads it reaches from the submitted terms, whose installation walk admitted only earlier declarations.
//!
//! A check job resolves spellings in the context captured when it was queued: the declarations installed before its
//! own that the module view then saw and routed the spelling to (`Input::context`). A store's values may depend on
//! these answers, including on a spelling being unresolved, so a store serves only the jobs of one context
//! generation.

use crate::check::Result;
use crate::env::Environment;
use crate::term::Name;

/// Every spelling a check resolves, [`FIXED`]'s, sorted. A spelling is compared by display string
/// (`Environment::name_map`), which names one structural name only for strings like these: dotted components, none
/// empty, without the `«»` quoting or the `#` of numeric components (`a_spelling_displays_one_structural_name`).
pub(crate) const SPELLINGS: [&str; 25] = [
    "And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat", "Eq", "Iff", "List", "List.cons", "List.nil",
    "Nat", "Nat.succ", "Nat.zero", "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True", "autoParam",
    "eagerReduce", "optParam", "outParam", "semiOutParam",
];

/// The position of spelling `text` in [`SPELLINGS`].
fn position(text: &str) -> Option<usize> {
    SPELLINGS.binary_search(&text).ok()
}

/// Whether the kernel recognizes a declaration of name `n` by its spelling, so that an import root's input never
/// declares it at its exact key: a spelling a context resolves ([`SPELLINGS`]) or a name an artifact cannot relocate
/// ([`crate::builtins::fixed_artifact_name`]: the reserved shapes and quotients, literal support, the named reductions).
pub(crate) fn is_protected(env: &Environment, n: Name) -> bool {
    let i = n as usize;
    if i >= env.names().len() {
        return false;
    }
    let text = env.names().get_uncached(i);
    let s = text.as_ref().as_ref();
    crate::builtins::fixed_artifact_name(s) || position(s).is_some()
}

/// Whether `text` is any display string that checking, builtins, literals, quotients, or native
/// operations ever look up in `Environment::name_map` by string spelling.
/// Used only as the fast-path tracking filter in consuming one-shot CLI mode (`drop_ingest`);
/// every protected name is at most 18 bytes (`"Lean.trustCompiler"`), so long names reject in O(1).
#[inline(always)]
pub(crate) fn is_tracked_display(text: &str) -> bool {
    text.len() <= 18
        && (crate::builtins::fixed_artifact_name(text) || position(text).is_some())
}

/// Whether installing declaration `n` can change how a spelling resolves: it is spelled as one. A spelling resolves
/// only to the declaration spelled exactly so, never to a copy, and the routes of the module views have their own
/// generation (`Input::context`).
pub(crate) fn is_spelling(env: &Environment, n: Name) -> bool {
    let i = n as usize;
    if i >= env.names().len() {
        return false;
    }
    let text = env.names().get_uncached(i);
    position(text.as_ref().as_ref()).is_some()
}

/// How each spelling resolves, by its position in [`SPELLINGS`].
pub(crate) type Resolutions = [Option<Name>; SPELLINGS.len()];

/// How every spelling resolves in one context, and the context's generation, which a later context shares exactly
/// when it resolves every spelling alike and no mask or rollback came between: a job's, captured when it is queued,
/// and each stage's of an inductive check and each reserved-signature check on the parser, captured when it starts
/// (`Input::context`). [`Context::LIVE`] instead resolves each spelling as the environment names it when it is looked
/// up: a query's and a quotient's, and never a job's (`check_declaration` refuses it).
pub(crate) struct Context {
    pub(crate) generation: u64,
    names: Resolutions,
    known: crate::nbe::Known,
    live: bool,
}

impl Context {
    /// Resolution in the environment as it is at each lookup.
    pub(crate) const LIVE: Context = Context { generation: 0, names: [None; SPELLINGS.len()], known: crate::nbe::Known::NONE, live: true };
    pub(crate) fn new(generation: u64, names: Resolutions) -> Self {
        let known = crate::nbe::Known::resolved(|text| position(text).and_then(|i| names[i]));
        Self { generation, names, known, live: false }
    }
    /// The engine-known names (`nbe::Known`) as this context resolves them, which a native verdict is checked with
    /// and kept for (`native`). Not [`Context::LIVE`]'s, which resolves them at each lookup (`known`).
    pub(crate) fn known(&self) -> crate::nbe::Known {
        assert!(!self.live, "the live context resolves the engine-known names at each lookup");
        self.known
    }
    /// Whether this is [`Context::LIVE`].
    pub(crate) fn live(&self) -> bool {
        self.live
    }
    pub(crate) fn resolves_as(&self, names: &Resolutions) -> bool {
        self.names == *names
    }
}

/// The declaration that spelling `text` names for a check in `context`: as the job's context resolves it; in
/// [`Context::LIVE`], the name `text` spells in `env`.
pub(crate) fn resolve(env: &Environment, context: &Context, text: &str) -> Option<Name> {
    let i = position(text);
    debug_assert!(i.is_some(), "unregistered spelling {text}");
    if context.live {
        env.name_map().get(text).copied()
    } else {
        i.and_then(|i| context.names[i])
    }
}

/// The builtins as a check in `context` resolves them (`resolve`).
pub(crate) fn known(env: &Environment, context: &Context) -> crate::nbe::Known {
    if context.live {
        crate::nbe::Known::resolved(|text| env.name_map().get(text).copied())
    } else {
        context.known
    }
}

/// The declaration spelling `text` names for a check in `context`, for a term the check constructs: an unknown
/// constant when a name `text` spells exists but the context does not resolve it.
pub(crate) fn require(env: &Environment, context: &Context, text: &str) -> Result<Name> {
    resolve(env, context, text).ok_or_else(|| match env.name_map().get(text) {
        Some(&n) => env.unknown_constant(n),
        None => format!("missing literal support: {text}").into(),
    })
}

#[cfg(test)]
include!("../tests/unit/synthetic.rs");
