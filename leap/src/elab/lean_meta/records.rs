//! The extension entries of the native elaborator's records (`LeapMeta`'s `RecordEntry`s), made by the extensions'
//! typed constructors from the records' fields, for the meta layer's states of the extensions whose module states take
//! the current module's records (`env::catch_up`) and for what the module exports. Lean code's records come with their
//! entries (`newRecords`).
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use crate::core::Core;
use lean_rt::calls;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult, Nat, Opt, Str};
use lean_rt::views::{DiscrKey, MatcherInfo};
use crate::name::Name;
use crate::record::{NoConfusionShape, Record, Tag};
use serde_json::Value;

type H<C> = MetaHost<C>;
type LName = lean_rt::views::Name;
/// `RecordEntry`s, owned.
type Entries = Obj<Array<Any>>;

fn trap<T>(msg: String) -> R<T> {
    Err(Trap(msg))
}

/// The value of a `LeapMeta` producer's `IO` result `out`, named `what` in its error.
fn entries<C: Core>(rt: &mut Rt<H<C>>, out: R<Obj<IoResult<Array<Any>>>>, what: &str) -> R<Entries> {
    super::io_value(rt, out?, what)
}

/// A name of a record's JSON part (grind's symbols): its components, strings and numbers.
fn value_name(v: &Value) -> R<Obj<LName>> {
    let Some(parts) = v.as_array() else { return trap(format!("a record's name {v}")) };
    let mut n = Obj::<LName>::anonymous_impl();
    for p in parts {
        n = match p {
            Value::String(s) => lean_rt::name::mk_str(n, s),
            Value::Number(k) => lean_rt::name::mk_num(n, k.as_u64().ok_or_else(|| Trap(format!("a name component {p}")))?),
            _ => return trap(format!("a name component {p}")),
        };
    }
    Ok(n)
}

fn nm<C: Core>(rt: &mut Rt<H<C>>, n: Name) -> Obj<LName> {
    super::syntax::lean_name_owned(&mut rt.host, n)
}

/// An optional name: anonymous for none (a global scope, a missing proof).
fn opt<C: Core>(rt: &mut Rt<H<C>>, n: Option<Name>) -> Obj<LName> {
    n.map_or_else(Obj::<LName>::anonymous_impl, |n| nm(rt, n))
}

fn names<C: Core>(rt: &mut Rt<H<C>>, ns: &[Name]) -> Obj<Array<LName>> {
    let xs: Vec<_> = ns.iter().map(|&n| nm(rt, n)).collect();
    Obj::array_of(xs.into_iter())
}

fn nat(x: u32) -> Obj<Nat> {
    Obj::<Nat>::small(x as usize)
}

fn nats(xs: impl Iterator<Item = u32>) -> Obj<Array<Nat>> {
    let xs: Vec<_> = xs.map(nat).collect();
    Obj::array_of(xs.into_iter())
}

fn strings(xs: &[String]) -> Obj<Array<Str>> {
    Obj::array_of(xs.iter().map(|s| Obj::<Str>::string_of(s)))
}

/// `Bool`s, boxed.
fn bools(xs: impl Iterator<Item = bool>) -> Obj<Array<Any>> {
    let xs: Vec<_> = xs.map(|b| Obj::scalar(usize::from(b))).collect();
    Obj::array_of(xs.into_iter())
}

/// `Option Nat`s.
fn opt_nats(xs: impl ExactSizeIterator<Item = Option<u64>>) -> Obj<Array<Opt<Nat>>> {
    Obj::array_of(xs.map(|x| match x {
        Some(k) => Obj::some(Obj::<Nat>::of_u64(k)),
        None => Obj::none(),
    }))
}

/// A name `Name.toString` renders (with `«»` escapes), as the native elaborator's key strings give it.
fn display_name(s: &str) -> Obj<LName> {
    let mut n = Obj::<LName>::anonymous_impl();
    let (mut cur, mut esc, mut escaped) = (String::new(), false, false);
    let push = |n: Obj<LName>, cur: &mut String, escaped: bool| {
        let c = std::mem::take(cur);
        if !escaped && !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) {
            lean_rt::name::mk_num(n, c.parse().expect("a numeric component"))
        } else {
            lean_rt::name::mk_str(n, &c)
        }
    };
    for ch in s.chars() {
        match ch {
            '«' => { esc = true; escaped = true; }
            '»' => esc = false,
            '.' if !esc => {
                n = push(n, &mut cur, escaped);
                escaped = false;
            }
            _ => cur.push(ch),
        }
    }
    push(n, &mut cur, escaped)
}

/// A discrimination tree key of the native elaborator's (`key_string`), as `Leap.mkKey` makes it.
fn key<C: Core>(rt: &mut Rt<H<C>>, s: &str) -> R<Obj<DiscrKey>> {
    let nat = |t: &str| t.parse::<u64>().map(Obj::<Nat>::of_u64).map_err(|_| Trap(format!("a key's number {s}")));
    let zero = || Obj::<Nat>::small(0);
    let anonymous = Obj::<LName>::anonymous_impl;
    let mut text = String::new();
    let (kind, n, a, b) = match s {
        "*" => (1, anonymous(), zero(), zero()),
        "other" => (2, anonymous(), zero(), zero()),
        "arrow" => (3, anonymous(), zero(), zero()),
        _ => if let Some(r) = s.strip_prefix("const:") {
            let (n, a) = r.rsplit_once(':').ok_or_else(|| Trap(format!("a key {s}")))?;
            (0, display_name(n), nat(a)?, zero())
        } else if let Some(r) = s.strip_prefix("proj:") {
            let (r, a) = r.rsplit_once(':').ok_or_else(|| Trap(format!("a key {s}")))?;
            let (n, i) = r.rsplit_once(':').ok_or_else(|| Trap(format!("a key {s}")))?;
            (4, display_name(n), nat(i)?, nat(a)?)
        } else if let Some(r) = s.strip_prefix("lit:") {
            if let Some(value) = crate::meta::discr::quoted_literal(r) {
                text = value;
                (6, anonymous(), zero(), zero())
            } else {
                let v: num_bigint::BigInt = r.parse().map_err(|_| Trap(format!("a key's literal {s}")))?;
                (5, anonymous(), Obj::<Nat>::of_big(v), zero())
            }
        } else {
            return trap(format!("a key {s}"));
        },
    };
    calls::mk_key(rt, Obj::<Nat>::small(kind).borrow(), n, a, b, Obj::<Str>::string_of(&text))
}

fn keys<C: Core>(rt: &mut Rt<H<C>>, ks: &[String]) -> R<Obj<Array<DiscrKey>>> {
    let xs = ks.iter().map(|k| key(rt, k)).collect::<R<Vec<_>>>()?;
    Ok(Obj::array_of(xs.into_iter()))
}

/// The records of a declaration in an extension whose entry is its name, in `Leap.tagEntries`'s order of kinds.
const TAGS: [Tag; 15] = [Tag::Meta, Tag::Noncomputable, Tag::AuxRecursor, Tag::CtorElim, Tag::MatcherLike, Tag::Defeq, Tag::BackwardDefeq,
    Tag::Protected, Tag::Namespace, Tag::ElabAsElim, Tag::MatchPattern, Tag::ElabWithoutExpectedType, Tag::Recursive, Tag::CoeDecl,
    Tag::CompletionBlackList];


/// Fixed non-simp, non-grind decoded extensions whose entries come exclusively from one known `Record` variant.
const FIXED_NON_DYNAMIC_EXTS: &[&str] = &[
    "Lean.declRangeExt",
    "Lean.Meta.instanceExtension",
    "reducibilityCore",
    "reducibilityExtra",
    "Lean.Meta.Ext.extExtension",
    "Lean.Meta.coeExt",
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt",
    "Lean.Meta.Rfl.reflExt",
    "Lean.Meta.Monotonicity.monotoneExt",
    "Lean.Meta.congrExtension",
    "Lean.Meta.defaultInstanceExtension",
    "Lean.aliasExtension",
    "_private.Lean.ExtraModUses.0.Lean.extraModUses",
    "Lean.indirectModUseExt",
    "Lean.Elab.Structural.eqnInfoExt",
    "Lean.Elab.WF.eqnInfoExt",
    "Lean.Elab.PartialFixpoint.eqnInfoExt",
    "Lean.Meta.customEliminatorExt",
    "Lean.Meta.unificationHintExtension",
    "Lean.noConfusionExt",
    "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
    "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
    "Lean.Meta.congrKindsExt",
    "Lean.Meta.funIndInfoExt",
    "_private.Lean.Structure.0.Lean.structureExt",
    "Lean.Meta.Match.Extension.extension",
    "Lean.classExtension",
    "Lean.auxParentProjInfoExt",
    "Lean.projectionFnInfoExt",
    "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
    "Lean.noncomputableExt",
    "Lean.auxRecExt",
    "Lean.Meta.matcherLikeExt",
    "Lean.defeqAttr",
    "Lean.backwardDefeqAttr",
    "Lean.protectedExt",
    "_private.Lean.Namespace.0.Lean.namespacesExt",
    "Lean.Elab.Term.elabAsElim",
    "Lean.matchPatternAttr",
    "Lean.Elab.Term.elabWithoutExpectedTypeAttr",
    "recExt",
    "Lean.Meta.coeDeclAttr",
    "Lean.Meta.completionBlackListExt",
    "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
];

/// Number of record target buckets: one per `FIXED_NON_DYNAMIC_EXTS` entry plus one dynamic simp/grind bucket.
pub(super) const RECORD_BUCKET_COUNT: usize = 45;
const DYNAMIC_RECORD_BUCKET: u8 = 44;

/// Map a persistent extension name to its record target bucket (`0..44` for fixed extensions, `44` for dynamic simp/grind).
pub(super) fn ext_record_bucket(ext: &str) -> u8 {
    match FIXED_NON_DYNAMIC_EXTS.iter().position(|&e| e == ext) {
        Some(idx) => idx as u8,
        None => DYNAMIC_RECORD_BUCKET,
    }
}

/// Bitmask of record target buckets that `native(rt, env, r)` can produce entries for.
pub(super) fn record_bucket_mask(r: &Record) -> u64 {
    match r {
        Record::DeclRanges { .. } => 1u64 << 0,
        Record::Instance { .. } => 1u64 << 1,
        Record::Reducibility { .. } => (1u64 << 2) | (1u64 << 3),
        Record::Ext { .. } => 1u64 << 4,
        Record::Coe { .. } => 1u64 << 5,
        Record::GrindSymbolPrio { .. } => 1u64 << 6,
        Record::Refl { .. } => 1u64 << 7,
        Record::PartialFixpointMonotone { .. } => 1u64 << 8,
        Record::Congr { .. } => 1u64 << 9,
        Record::DefaultInstance { .. } => 1u64 << 10,
        Record::Alias { .. } => 1u64 << 11,
        Record::ExtraModUse { .. } => 1u64 << 12,
        Record::IndirectModUse { .. } => 1u64 << 13,
        Record::StructuralRec { .. } => 1u64 << 14,
        Record::MethodSpecs { .. } => 1u64 << 43,
        Record::CustomEliminator { .. } => 1u64 << 17,
        Record::UnificationHint { .. } => 1u64 << 18,
        Record::NoConfusion { .. } => 1u64 << 19,
        Record::SparseCasesOn { .. } => (1u64 << 20) | (1u64 << 21),
        Record::CongrKinds { .. } => 1u64 << 22,
        Record::FunIndInfo { .. } => 1u64 << 23,
        Record::Structure { .. } => 1u64 << 24,
        Record::Matcher { .. } => 1u64 << 25,
        Record::Class { .. } => 1u64 << 26,
        Record::AuxParentProjection { .. } => 1u64 << 27,
        Record::Projection { .. } => 1u64 << 28,
        Record::Tag(tag, _) => match tag {
            Tag::Meta => 1u64 << 29,
            Tag::Noncomputable => 1u64 << 30,
            Tag::AuxRecursor => 1u64 << 31,
            Tag::CtorElim => 1u64 << 20,
            Tag::MatcherLike => 1u64 << 32,
            Tag::Defeq => 1u64 << 33,
            Tag::BackwardDefeq => 1u64 << 34,
            Tag::Protected => 1u64 << 35,
            Tag::Namespace => 1u64 << 36,
            Tag::ElabAsElim => 1u64 << 37,
            Tag::MatchPattern => 1u64 << 38,
            Tag::ElabWithoutExpectedType => 1u64 << 39,
            Tag::Recursive => 1u64 << 40,
            Tag::CoeDecl => 1u64 << 41,
            Tag::CompletionBlackList => 1u64 << 42,
            Tag::WfRec => 1u64 << 15,
            Tag::PartialFixpoint => 1u64 << 16,
            _ => 0,
        },
        Record::NoIndex { .. } | Record::Macro { .. } | Record::TermElab { .. } | Record::DeprecatedArg { .. } => 0,
        Record::SimpThm { .. } | Record::SimpUnfold { .. } | Record::SimpUnfoldThms { .. } | Record::Simproc { .. }
        | Record::GrindCases { .. } | Record::GrindExt { .. } | Record::GrindFunCC { .. } | Record::GrindInj { .. }
        | Record::GrindEmatch { .. } => 1u64 << DYNAMIC_RECORD_BUCKET,
    }
}

/// Conservative filter: whether `native(rt, env, r)` can produce any `RecordEntry` targeting extension `ext`.
/// Used by `env::catch_up`, `env::retired_view`, and `env::sync_version` to skip decoding unrelated native records.
pub(super) fn record_could_target(r: &Record, ext: &str) -> bool {
    (record_bucket_mask(r) & (1u64 << ext_record_bucket(ext))) != 0
}

/// The `RecordEntry`s of native record `r`, made in `env`, and whether they are final: those of a declaration `env`
/// does not have yet are made again once it does. A build module's entries reach Lean's extension states and its
/// export only this way: a record kind without a `Leap.*Entries` producer here, or an extension missing from
/// `Leap.decodedExtensions`, is invisible to importers' Lean code.
pub(super) fn native<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, r: &Record) -> R<(Entries, bool)> {
    let env_dependent = matches!(r, Record::Reducibility { .. } | Record::CongrKinds { .. } | Record::FunIndInfo { .. } | Record::Instance { .. });
    let none = || Obj::array_of(std::iter::empty());
    let expr = |rt: &mut Rt<H<C>>, e| super::boundary::lean_expr(&mut rt.host, e);
    let out = match r {
        Record::SimpUnfold { set, unfold, scope } => {
            let (set, unfold, scope) = (nm(rt, *set), nm(rt, *unfold), opt(rt, *scope));
            let out = calls::simp_unfold_entries(rt, set, unfold, false, Obj::array_of(std::iter::empty()), scope, Erased);
            entries(rt, out, "Leap.simpUnfoldEntries")?
        }
        Record::SimpUnfoldThms { set, unfold, thms, scope } => {
            let (set, unfold, thms, scope) = (nm(rt, *set), nm(rt, *unfold), names(rt, thms), opt(rt, *scope));
            let out = calls::simp_unfold_entries(rt, set, unfold, true, thms, scope, Erased);
            entries(rt, out, "Leap.simpUnfoldEntries")?
        }
        Record::SimpThm { set, thm, proof, level_params, inv, keys: ks, priority, post, perm, rfl, scope } => {
            // `mkSimpTheoremCore`'s `backwardRfl`: a `rfl` proof, or a proof by a `@[backward_defeq]` theorem.
            let backward_rfl = *rfl || proof.is_some_and(|p| rt.elab().m.info().backward_defeq.contains(&p));
            let (set, thm, proof, level_params, ks) = (nm(rt, *set), opt(rt, *thm), opt(rt, *proof), names(rt, level_params), keys(rt, ks)?);
            let scope = opt(rt, *scope);
            let out = calls::simp_thm_entries(rt, env.to_owned(), set, thm, proof, level_params, ks, nat(*priority), *post, *perm, *inv, *rfl, backward_rfl, scope, Erased);
            entries(rt, out, "Leap.simpThmEntries")?
        }
        Record::GrindCases { set, cases, eager, scope } => grind(rt, env, *set, 0, *cases, *eager, Obj::<LName>::anonymous_impl(), Vec::new(), &[], *scope)?,
        Record::GrindExt { set, ext, scope } => grind(rt, env, *set, 1, *ext, false, Obj::<LName>::anonymous_impl(), Vec::new(), &[], *scope)?,
        Record::GrindFunCC { set, fun_cc, scope } => grind(rt, env, *set, 2, *fun_cc, false, Obj::<LName>::anonymous_impl(), Vec::new(), &[], *scope)?,
        Record::GrindInj { set, inj, proof, symbols, level_params, scope } => {
            let symbols = symbols.iter().map(|s| value_name(s.get("const").ok_or_else(|| Trap(format!("a grind symbol {s}")))?)).collect::<R<Vec<_>>>()?;
            let proof = nm(rt, *proof);
            grind(rt, env, *set, 3, *inj, false, proof, symbols, level_params, *scope)?
        }
        Record::GrindEmatch { .. } => return trap(format!("a grind record the native elaborator does not make: {r:?}")),
        Record::Simproc { .. } => return trap(format!("a simproc record the native elaborator does not make: {r:?}")),
        Record::Ext { name, priority, keys: ks, scope } => {
            let (name, ks, scope) = (nm(rt, *name), keys(rt, ks)?, opt(rt, *scope));
            let out = calls::ext_entries(rt, name, ks, nat(*priority), scope, Erased);
            entries(rt, out, "Leap.extEntries")?
        }
        Record::Coe { name, ty, num_args, coercee, scope } => {
            let (name, scope) = (nm(rt, *name), opt(rt, *scope));
            let out = calls::coe_entries(rt, name, nat(*num_args), nat(*coercee), Obj::<Str>::string_of(ty).borrow(), scope, Erased);
            entries(rt, out, "Leap.coeEntries")?
        }
        Record::GrindSymbolPrio { name, prio, scope } => {
            let (name, scope) = (nm(rt, *name), opt(rt, *scope));
            let out = calls::grind_symbol_prio_entries(rt, name, nat(*prio), scope, Erased);
            entries(rt, out, "Leap.grindSymbolPrioEntries")?
        }
        Record::Reducibility { name, status, scope } => {
            let (name, scope) = (nm(rt, *name), opt(rt, *scope));
            let out = calls::reducibility_entries(rt, env, name, Obj::<Str>::string_of(status).borrow(), scope, Erased);
            entries(rt, out, "Leap.reducibilityEntries")?
        }
        Record::Tag(Tag::PartialFixpoint, name) => {
            // The clique's cleaned definitions, which native declarations keep in the file's fixpoint information
            // before publishing this record.
            let Some(info) = rt.elab().command.definitions.pf_eqn_infos.get(name).cloned() else {
                return trap(format!("a partial fixpoint record without its definition: {}", rt.elab().m.st_ref().names.display(*name)));
            };
            let i = info.decl_names.iter().position(|n| n == name).expect("a function of its clique");
            use crate::elab::predef::partial_fixpoint::FixpointType as F;
            let kinds = nats(info.types.iter().map(|t| match t { F::Partial => 0, F::Coinductive => 1, F::Inductive => 2 }));
            let perms = Obj::array_of(info.perms.perms.iter().map(|perm| opt_nats(perm.iter().map(|x| x.map(|k| k as u64)))));
            let rev_deps = Obj::array_of(info.perms.rev_deps.iter().map(|ds| Obj::array_of(ds.iter().map(|d| nats(d.iter().map(|&k| k as u32))))));
            let (n, lparams, ty, value) = (nm(rt, *name), names(rt, &info.lparams), expr(rt, info.fun_types[i]), expr(rt, info.values[i]));
            let (decl_names, non_rec) = (names(rt, &info.decl_names), nm(rt, info.non_rec));
            let fix_eq = match info.fix_eq { Some(f) => Obj::some(nm(rt, f)), None => Obj::none() };
            let out = calls::partial_fixpoint_entries(rt, n, lparams, ty, value, decl_names, non_rec, kinds, nat(info.perms.num_fixed as u32), perms, rev_deps, fix_eq, Erased);
            entries(rt, out, "Leap.partialFixpointEntries")?
        }
        Record::Tag(Tag::WfRec, name) => {
            // Native declarations register the cleaned definitions in the persistent store before publishing this
            // record; their argument packer stays with the file's recursion information.
            let wf_info = rt.elab().m.env().tables.wf.get(name).cloned();
            let eqns = rt.elab_mut().rec_eqn_info(*name);
            let (Some(info), Some(eqns)) = (wf_info, eqns) else {
                return trap(format!("a well-founded recursion record without its definition: {}", rt.elab().m.st_ref().names.display(*name)));
            };
            let crate::elab::predef::fun_ind::RecEqnInfo::Wf { ap, .. } = &*eqns else {
                return trap(format!("a well-founded recursion record of a structural definition: {}", rt.elab().m.st_ref().names.display(*name)));
            };
            let var_namess: Vec<_> = ap.var_namess.iter().map(|ns| names(rt, ns)).collect();
            let perms = Obj::array_of(info.perms.iter().map(|perm| opt_nats(perm.iter().map(|x| x.map(|k| k as u64)))));
            let rev_deps = Obj::array_of(info.rev_deps.iter().map(|ds| Obj::array_of(ds.iter().map(|d| nats(d.iter().copied())))));
            let (n, lparams, ty, value) = (nm(rt, *name), names(rt, &info.lparams), expr(rt, info.ty), expr(rt, info.value));
            let (decl_names, non_rec) = (names(rt, &info.decl_names), nm(rt, info.non_rec));
            let out = calls::wf_eqn_entries(rt, n, lparams, ty, value, decl_names, non_rec, Obj::array_of(var_namess.into_iter()), nat(info.num_fixed), perms, rev_deps, Erased);
            entries(rt, out, "Leap.wfEqnEntries")?
        }
        Record::Tag(tag, name) => match TAGS.iter().position(|t| t == tag) {
            Some(kind) => {
                let name = nm(rt, *name);
                let out = calls::tag_entries(rt, Obj::<Nat>::small(kind).borrow(), name, Erased);
                entries(rt, out, "Leap.tagEntries")?
            }
            None => none(),
        },
        Record::CustomEliminator { name, induction, type_names, scope } => {
            let (name, type_names, scope) = (nm(rt, *name), names(rt, type_names), opt(rt, *scope));
            let out = calls::custom_eliminator_entries(rt, name, *induction, type_names, scope, Erased);
            entries(rt, out, "Leap.customEliminatorEntries")?
        }
        Record::UnificationHint { name, scope, keys: ks } => {
            let (name, ks, scope) = (nm(rt, *name), keys(rt, ks)?, opt(rt, *scope));
            let out = calls::unification_hint_entries(rt, name, ks, scope, Erased);
            entries(rt, out, "Leap.unificationHintEntries")?
        }
        Record::Instance { name, priority, synth_order, scope, keys: ks, .. } => {
            let (name, ks, scope) = (nm(rt, *name), keys(rt, ks)?, opt(rt, *scope));
            let priority = match priority {
                crate::record::InstancePriority::Small(n) => nat(*n),
                crate::record::InstancePriority::Wide(_) => Obj::<Nat>::of_big(priority.nat().into()),
            };
            let out = calls::instance_entries(rt, env.to_owned(), name, ks, priority, nats(synth_order.iter().copied()), scope, Erased);
            entries(rt, out, "Leap.instanceEntries")?
        }
        Record::NoConfusion { name, arity, shape } => {
            let (per_ctor, fields, lhs, rhs) = match shape {
                NoConfusionShape::Fields(f) => (true, nat(*f), nat(0), nat(0)),
                NoConfusionShape::Sides { lhs, rhs } => (false, nat(0), nat(*lhs), nat(*rhs)),
            };
            let name = nm(rt, *name);
            let out = calls::no_confusion_entries(rt, name, nat(*arity), per_ctor, fields, lhs, rhs, Erased);
            entries(rt, out, "Leap.noConfusionEntries")?
        }
        Record::SparseCasesOn { name, ind_name, major_pos, arity, ctors } => {
            let (name, ind_name, ctors) = (nm(rt, *name), nm(rt, *ind_name), names(rt, ctors));
            let out = calls::sparse_cases_on_entries(rt, name, ind_name, nat(*major_pos), nat(*arity), ctors, Erased);
            entries(rt, out, "Leap.sparseCasesOnEntries")?
        }
        Record::CongrKinds { name, kinds } => {
            let name = nm(rt, *name);
            let out = calls::congr_kinds_entries(rt, env.to_owned(), name, strings(kinds), Erased);
            entries(rt, out, "Leap.congrKindsEntries")?
        }
        Record::FunIndInfo { name, fun_name, level_mask, params } => {
            let (name, fun_name) = (nm(rt, *name), nm(rt, *fun_name));
            let out = calls::fun_ind_info_entries(rt, env.to_owned(), name, fun_name, bools(level_mask.iter().copied()), strings(params), Erased);
            entries(rt, out, "Leap.funIndInfoEntries")?
        }
        Record::Structure { name, field_names, fields, parents, .. } => {
            let mut field_names_of = |f: &dyn Fn(&crate::record::Field) -> Option<Name>| {
                let xs: Vec<_> = fields.iter().map(|x| opt(rt, f(x))).collect();
                Obj::array_of(xs.into_iter())
            };
            let (names_, proj_fns, subobjects) = (field_names_of(&|f| Some(f.name)), field_names_of(&|f| Some(f.proj_fn)), field_names_of(&|f| f.subobject));
            let binder_infos = strings(&fields.iter().map(|f| f.binder_info.clone()).collect::<Vec<_>>());
            let parent_names = names(rt, &parents.iter().map(|p| p.struct_name).collect::<Vec<_>>());
            let parent_subobjects = bools(parents.iter().map(|p| p.subobject));
            let parent_proj_fns = names(rt, &parents.iter().map(|p| p.proj_fn).collect::<Vec<_>>());
            let (name, field_names) = (nm(rt, *name), names(rt, field_names));
            let out = calls::structure_entries(rt, name, field_names, names_.borrow(), proj_fns.borrow(), subobjects.borrow(), binder_infos.borrow(),
                parent_names.borrow(), parent_subobjects.borrow(), parent_proj_fns.borrow(), Erased);
            entries(rt, out, "Leap.structureEntries")?
        }
        Record::Matcher { name, num_params, num_discrs, alt_infos, u_elim_pos, discr_infos, overlaps, .. } => {
            let mi = crate::info::MatcherInfo {
                num_params: *num_params,
                num_discrs: *num_discrs,
                alt_num_params: Vec::new(),
                alt_infos: alt_infos.iter().map(|a| crate::info::AltInfo { num_fields: a.num_fields, num_overlaps: a.num_overlaps, has_unit_thunk: a.has_unit_thunk }).collect(),
                uelim_pos: *u_elim_pos,
                discr_hnames: discr_infos.clone(),
                overlaps: overlaps.clone(),
            };
            let info = matcher_info(rt, &mi)?;
            let name = nm(rt, *name);
            let out = calls::matcher_entries(rt, name, info, Erased);
            entries(rt, out, "Leap.matcherEntries")?
        }
        Record::Class { name, out_params, out_level_params } => {
            let name = nm(rt, *name);
            let out = calls::class_entries(rt, name, nats(out_params.iter().copied()), nats(out_level_params.iter().copied()), Erased);
            entries(rt, out, "Leap.classEntries")?
        }
        Record::AuxParentProjection { name, nparams, from_class } => {
            let name = nm(rt, *name);
            let out = calls::aux_parent_projection_entries(rt, name, nat(*nparams), *from_class, Erased);
            entries(rt, out, "Leap.auxParentProjectionEntries")?
        }
        Record::Projection { name, ctor, nparams, i, from_class } => {
            let (name, ctor) = (nm(rt, *name), nm(rt, *ctor));
            let out = calls::projection_entries(rt, name, ctor, nat(*nparams), nat(*i), *from_class, Erased);
            entries(rt, out, "Leap.projectionEntries")?
        }
        Record::Refl { name, keys: ks, scope } => {
            let (name, ks, scope) = (nm(rt, *name), keys(rt, ks)?, opt(rt, *scope));
            let out = calls::refl_entries(rt, name, ks, scope, Erased);
            entries(rt, out, "Leap.reflEntries")?
        }
        Record::PartialFixpointMonotone { name, keys: ks, scope } => {
            let (name, ks, scope) = (nm(rt, *name), keys(rt, ks)?, opt(rt, *scope));
            let out = calls::monotone_entries(rt, name, ks, scope, Erased);
            entries(rt, out, "Leap.monotoneEntries")?
        }
        Record::Congr { name, fun, hyps, priority, scope } => {
            let (name, fun, scope) = (nm(rt, *name), nm(rt, *fun), opt(rt, *scope));
            let out = calls::congr_entries(rt, name, fun, nats(hyps.iter().copied()), nat(*priority), scope, Erased);
            entries(rt, out, "Leap.congrEntries")?
        }
        Record::DefaultInstance { name, class, priority } => {
            let (name, class) = (nm(rt, *name), nm(rt, *class));
            let out = calls::default_instance_entries(rt, name, class, nat(*priority), Erased);
            entries(rt, out, "Leap.defaultInstanceEntries")?
        }
        Record::Alias { name, target } => {
            let (name, target) = (nm(rt, *name), nm(rt, *target));
            let out = calls::alias_entries(rt, name, target, Erased);
            entries(rt, out, "Leap.aliasEntries")?
        }
        Record::StructuralRec { name, .. } => {
            // Interpreted declarations supply their entry with the record. Native declarations register the
            // complete predefinition in the persistent store before publishing this record.
            let Some(info) = rt.elab().m.env().tables.structural.get(name).cloned() else {
                return Ok((none(), false));
            };
            let perms = Obj::array_of(info.perms.iter().map(|perm| opt_nats(perm.iter().map(|x| x.map(|k| k as u64)))));
            let rev_deps = Obj::array_of(info.rev_deps.iter().map(|ds| Obj::array_of(ds.iter().map(|d| nats(d.iter().copied())))));
            let (n, lparams, ty, value) = (nm(rt, *name), names(rt, &info.lparams), expr(rt, info.ty), expr(rt, info.value));
            let decl_names = names(rt, &info.decl_names);
            let out = calls::structural_eqn_entries(rt, n, lparams, ty, value, nat(info.rec_arg_pos), decl_names, nat(info.num_fixed), perms, rev_deps, Erased);
            entries(rt, out, "Leap.structuralEqnEntries")?
        }
        Record::MethodSpecs { name, class, private_specs } => {
            let (name, class) = (nm(rt, *name), nm(rt, *class));
            let out = calls::method_specs_entries(rt, name, class, *private_specs, Erased);
            entries(rt, out, "Leap.methodSpecsEntries")?
        }
        Record::ExtraModUse { module, exported, meta } => {
            let module = nm(rt, *module);
            let out = calls::extra_mod_use_entries(rt, module, *exported, *meta, Erased);
            entries(rt, out, "Leap.extraModUseEntries")?
        }
        Record::IndirectModUse { name, kind } => {
            let name = nm(rt, *name);
            let out = calls::indirect_mod_use_entries(rt, name, Obj::<Str>::string_of(kind), Erased);
            entries(rt, out, "Leap.indirectModUseEntries")?
        }
        Record::DeclRanges { name, range, selection } => {
            let (name, range, selection) = (nm(rt, *name), nats(range.iter().copied()), nats(selection.iter().copied()));
            let out = calls::decl_range_entries(rt, name, range.borrow(), selection.borrow(), Erased);
            entries(rt, out, "Leap.declRangeEntries")?
        }
        Record::NoIndex { .. } | Record::Macro { .. } | Record::TermElab { .. }
        | Record::DeprecatedArg { .. } => none(),
    };
    let made = !out.borrow().is_empty();
    Ok((out, made || !env_dependent))
}

/// Carry the environment and extension index `out` a local-scope application gives into the module's state.
fn carry_local<C: Core>(rt: &mut Rt<H<C>>, out: Obj<lean_rt::view::Prod<Any, Nat>>) -> R<()> {
    let out = out.borrow();
    let index = out.snd().small().ok_or_else(|| Trap("a local entry's extension index".into()))?;
    super::env::carry(rt, super::env::Env::of(out.fst())?, &[index])
}

/// Apply a native simp entry to Lean's local extension state without appending a module record.
pub(super) fn local_simp<C: Core>(rt: &mut Rt<H<C>>, set: Name, record: &Record) -> R<()> {
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?;
    let (entries, _) = native(rt, env.ref_handle(), record)?;
    let set = nm(rt, set);
    let out = calls::add_local_simp_entry(rt, env.ref_handle().to_owned(), set, entries.borrow(), Erased)?;
    let out = super::io_value(rt, out, "Leap.addLocalSimpEntry")?;
    carry_local(rt, out)
}

/// Apply a native erasure of declaration `decl` from simp set `set` to Lean's local extension state
/// (`Leap.eraseLocalSimp`).
pub(super) fn erase_local_simp<C: Core>(rt: &mut Rt<H<C>>, set: Name, decl: Name) -> R<()> {
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?;
    let (set, decl) = (nm(rt, set), nm(rt, decl));
    let out = calls::erase_local_simp(rt, env.ref_handle().to_owned(), set, decl, Erased)?;
    let out = super::io_value(rt, out, "Leap.eraseLocalSimp")?;
    carry_local(rt, out)
}

/// Apply a native record to its extension's local scope in Lean's state through `add_local` (`Leap.addLocalInstanceEntry`,
/// say), without appending a module record.
pub(super) fn local_entry<C: Core>(rt: &mut Rt<H<C>>, record: &Record, add_local: &str) -> R<()> {
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?;
    let (entries, _) = native(rt, env.ref_handle(), record)?;
    let env = env.ref_handle().to_owned();
    let out = match add_local {
        "Leap.addLocalInstanceEntry" => calls::add_local_instance_entry(rt, env, entries.borrow(), Erased)?,
        "Leap.addLocalExtEntry" => calls::add_local_ext_entry(rt, env, entries.borrow(), Erased)?,
        "Leap.addLocalReducibilityEntry" => calls::add_local_reducibility_entry(rt, env, entries.borrow(), Erased)?,
        _ => return trap(format!("no local entry function {add_local}")),
    };
    let out = super::io_value(rt, out, add_local)?;
    carry_local(rt, out)
}

/// `Leap.grindEntries` of attribute `set` for declaration `decl` of the kind numbered `kind`.
#[allow(clippy::too_many_arguments)]
fn grind<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, set: Name, kind: usize, decl: Name, eager: bool, proof: Obj<LName>, symbols: Vec<Obj<LName>>, levels: &[Name], scope: Option<Name>) -> R<Entries> {
    let (set, decl, levels, scope) = (nm(rt, set), nm(rt, decl), names(rt, levels), opt(rt, scope));
    let out = calls::grind_entries(rt, env.to_owned(), set, Obj::<Nat>::small(kind).borrow(), decl, eager, proof, Obj::array_of(symbols.into_iter()), levels, scope, Erased);
    entries(rt, out, "Leap.grindEntries")
}

/// Lean's `MatcherInfo` of the native one (`Leap.matcherInfo`).
pub(super) fn matcher_info<C: Core>(rt: &mut Rt<H<C>>, mi: &crate::info::MatcherInfo) -> R<Obj<MatcherInfo>> {
    let hnames: Vec<_> = mi.discr_hnames.iter().map(|h| opt(rt, *h)).collect();
    let alt_fields = nats(mi.alt_infos.iter().map(|a| a.num_fields));
    let alt_overlaps = nats(mi.alt_infos.iter().map(|a| a.num_overlaps));
    let thunks = bools(mi.alt_infos.iter().map(|a| a.has_unit_thunk));
    let overlapped = nats(mi.overlaps.iter().map(|&(i, _)| i));
    let overlapping = Obj::array_of(mi.overlaps.iter().map(|(_, js)| nats(js.iter().copied())));
    calls::matcher_info(rt, nat(mi.num_params), nat(mi.num_discrs), alt_fields.borrow(), alt_overlaps.borrow(), thunks.borrow(),
        mi.uelim_pos.is_some(), nat(mi.uelim_pos.unwrap_or(0)), Obj::array_of(hnames.into_iter()), overlapped.borrow(), overlapping.borrow())
}


#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_records_make_entries_of_decoded_extensions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
                let env = env_root.ref_handle();
                let private = json!(["_private", "RecordTest", 0, "f"]);
                let cases = [
                    (json!({"simp": ["simp"], "unfold": ["Nat", "add"], "scope": null}), 1),
                    (json!({"simp": ["simp"], "unfoldThms": private, "thms": [["Nat", "add_comm"]], "scope": ["RecordTest"]}), 1),
                    (json!({"grind": ["grind"], "ext": private, "scope": null}), 1),
                    (json!({"grind": ["grind"], "cases": ["Nat"], "eager": false, "scope": null}), 1),
                    (json!({"ext": ["Nat", "add_comm"], "priority": 1000, "keys": ["const:Eq:3"], "scope": null}), 1),
                    (json!({"grindSymbolPrio": ["Nat", "add"], "prio": 100, "scope": null}), 1),
                    (json!({"meta": private}), 1),
                    (json!({"auxRecursor": ["RecordTest", "T", "casesOn"]}), 1),
                    (json!({"noConfusion": ["RecordTest", "T", "noConfusion"], "arity": 1, "fields": 2}), 1),
                    (json!({"noConfusion": ["RecordTest", "T", "noConfusion"], "arity": 4, "lhs": 1, "rhs": 2}), 1),
                    (json!({"sparseCasesOn": private, "indName": ["Nat"], "majorPos": 1, "arity": 3, "ctors": [["Nat", "zero"]]}), 2),
                    (json!({"structure": ["RecordTest", "S"], "fieldNames": [["x"]], "fields": [{"autoParam": null, "binderInfo": "default", "default": null,
                        "name": ["x"], "projFn": ["RecordTest", "S", "x"], "subobject": null}], "parents": [{"structName": ["RecordTest", "P"], "subobject": true,
                        "projFn": ["RecordTest", "S", "toP"]}], "resolutionOrder": []}), 1),
                    (json!({"matcher": ["RecordTest", "match_1"], "numParams": 1, "numDiscrs": 1, "altNumParams": [0, 1],
                        "altInfos": [{"numFields": 0, "numOverlaps": 0, "hasUnitThunk": true}, {"numFields": 1, "numOverlaps": 1, "hasUnitThunk": false}],
                        "uElimPos": 0, "discrInfos": [{"hName": null}], "overlaps": [[1, [0]]]}), 1),
                    (json!({"class": ["RecordTest", "C"], "outParams": [1], "outLevelParams": []}), 1),
                    (json!({"auxParentProjection": ["RecordTest", "S", "toParent"], "nparams": 0, "fromClass": true}), 1),
                    (json!({"projection": ["RecordTest", "S", "x"], "ctor": ["RecordTest", "S", "mk"], "nparams": 0, "i": 0, "fromClass": false}), 1),
                    (json!({"refl": ["RecordTest", "r"], "keys": ["const:Eq:3", "*", "*", "*"], "scope": null}), 1),
                    (json!({"partialFixpointMonotone": ["RecordTest", "m"], "keys": ["*"], "scope": ["RecordTest"]}), 1),
                    (json!({"congr": ["RecordTest", "c"], "fun": ["Nat", "add"], "hyps": [2], "priority": 1000, "scope": null}), 1),
                    (json!({"defaultInstance": ["RecordTest", "i"], "class": ["RecordTest", "C"], "priority": 100}), 1),
                    (json!({"alias": ["RecordTest", "a"], "target": ["Nat", "add"]}), 1),
                    // A reducibility status is made before its declaration exists: an instance's applies from its header on.
                    (json!({"reducibility": ["Nat", "add"], "status": "reducible", "scope": ["RecordTest"]}), 1),
                ];
                let record = |rt: &mut Rt<H<Native>>, v: &Value| Record::from_json(&mut rt.elab().m.st().names, &crate::json::J::parse(&v.to_string())).unwrap();
                for (v, count) in cases {
                    let r = record(rt, &v);
                    let (es, made) = native(rt, env, &r).unwrap();
                    assert!(made, "{v}");
                    assert_eq!(es.borrow().len(), count, "{v}");
                    for e in es.borrow().iter() {
                        let ext = e.field(0).downcast::<LName>().expect("an extension's name").to_string();
                        assert!(super::super::env::decoded(rt, &ext).unwrap(), "{ext} of {v}");
                        assert!(record_could_target(&r, &ext), "record_could_target missed {ext} of {v}");
                    }
                }
                // Records of a declaration the environment lacks (the test's has no constants): made again once it has it.
                for v in [json!({"congrKinds": ["Nat", "add"], "kinds": ["fixed", "eq"]}),
                    json!({"funIndInfo": ["Nat", "add"], "funName": ["Nat", "add"], "levelMask": [], "params": ["param", "target"]}),
                    json!({"instance": ["RecordTest", "inst"], "class": ["RecordTest", "C"], "priority": 1000, "synthOrder": [], "scope": null, "keys": ["const:RecordTest.C:0"]})] {
                    let r = record(rt, &v);
                    let (es, made) = native(rt, env, &r).unwrap();
                    assert!(!made && es.borrow().is_empty(), "{v}");
                }
                for k in ["const:Nat.add:2", "const:«a.b».c:0", "const:_private.A.0.f:1", "proj:Prod:0:3", "*", "other", "arrow", "lit:7",
                    "lit:18446744073709551616", r#"lit:"""#, r#"lit:"42""#, r#"lit:"rawStx""#,
                    r#"lit:"λ.\\\"\n\t\x0d\x7f""#] {
                    let key = key(rt, k).unwrap();
                    let s = calls::key_to_string(rt, key).unwrap();
                    assert_eq!(s.borrow().as_str(), k);
                }
            });
        }).unwrap().join().unwrap();
    }
}

impl<C: Core> crate::elab::Elab<C> {
    /// The active registrations in the second stage of Lean's custom eliminator map. Imported
    /// globals live in the first stage and are already indexed by the native environment.
    pub(in crate::elab) fn active_custom_eliminator(&mut self, induction: bool, key: &[Name]) -> crate::meta::R<Option<Name>> {
        let module = self.module;
        let Some(mut meta) = super::Meta::enter(self).filter(|_| super::file_build()) else { return Ok(None) };
        active_eliminator(&mut meta.rt, module, induction, key).map_err(crate::meta::Ex::trap)
    }
}

fn active_eliminator<C: Core>(rt: &mut Rt<H<C>>, module: Name, induction: bool, key: &[Name]) -> R<Option<Name>> {
    use lean_rt::name::mix_hash;
    use lean_rt::view::{Bool, Prod};
    use lean_rt::views::{SMap, ScopedEnvExtension, ScopedStateStack};

    type Map = SMap<Prod<Bool, Array<LName>>, LName>;
    let f = rt.find_str("Lean.Meta.customEliminatorExt").expect("custom eliminator extension");
    let ext: Obj<ScopedEnvExtension<Any, Any, Map>> = rt.call_fn(rt.typed_fn(f), ())?;
    let env = super::env::environment(rt, module)?;
    // Opening a namespace can activate a registration before any Lean code has read the extension.
    let stack = super::env::persistent_state_default_in(rt, ext.borrow().ext().erase(), super::env::Env::of(env.ref_handle())?)?;
    let stack = stack.downcast::<ScopedStateStack<Any, Any, Map>>().map_err(Trap)?;
    let Some((top, _)) = stack.borrow().state_stack().uncons() else { return Ok(None) };
    let active = top.state().field2();
    if super::phm::phm_empty(active) { return Ok(None) }
    let names = &rt.elab().m.st_ref().names;
    let types = key.iter().fold(7, |h, &n| mix_hash(h, names.lean_hash(n)));
    let hash = mix_hash(if induction { 11 } else { 13 }, types);
    let entry = super::phm::phm_find(active, hash, |k| {
        Ok::<_, Trap>(k.fst().get() == induction && k.snd().len() == key.len()
            && k.snd().iter().zip(key).all(|(n, &c)| super::syntax::same_name(names, c, n.erase())))
    })?;
    Ok(entry.map(|(_, n)| super::syntax::native_name_ref(&mut rt.host, n)))
}
