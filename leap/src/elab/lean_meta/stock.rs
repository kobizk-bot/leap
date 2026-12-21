//! A module of stock's build read from its verified `.olean` parts (`lean_rt::verified`): what the stock exporters
//! (`LeapExport`, `ParseExport`) wrote of it, decoded through the generated views once each value read is checked to be
//! the type it is read as (`Shapes`). Nothing here reads a field by a hand-written position, and a value that is not what
//! the views read it as is an error naming it, never a read outside it.
#![forbid(unsafe_code)]
use super::MetaHost;
use super::lend::Lend as _;
use super::syntax::native_name_ref;
use crate::core::Core;
use crate::env::{Block, Const, Hints, Kind, RecRule, StructuralEqnInfo, WfEqnInfo};
use crate::name::Name;
use lean_rt::interp::Rt;
use lean_rt::obj::Ref;
use lean_rt::verified::{Image, Shapes};
use lean_rt::view::{Array, List, Nat, Opt, Prod};
use lean_rt::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

/// A module of stock's build, as `LeapExport` exports a module: its constants as an `import all` sees them (its private
/// part's), in an order the kernel admits them in; its line of `visibility.jsonl`; the equation infos of its functions
/// defined by well-founded and structural recursion (`Elab.WF.eqnInfoExt`'s and `Elab.Structural.eqnInfoExt`'s
/// entries); and its parser-extension entries as `ParseExport` exports them (`parserExtension`'s, of its exported part).
pub struct StockModule {
    pub consts: Vec<Const>,
    pub parser: Vec<(Option<Name>, crate::parse::state::Entry)>,
    pub visibility: serde_json::Value,
    pub wf: Vec<(Name, WfEqnInfo)>,
    pub wf_packers: Vec<(Name, Vec<Vec<Name>>)>,
    pub structural: Vec<(Name, StructuralEqnInfo)>,
    /// The functions its compiled code (its IR declarations) calls, its own among them.
    pub ir_uses: Vec<Name>,
    /// Its own compiled code's functions (its IR declarations' names, [`ir_names`]).
    pub own_ir: Vec<Name>,
    /// The constants and functions its compiler data names ([`compiler_uses`]), its own among them: those of its exported
    /// LCNF bodies and specialisations, and those of its specialisation cache's keys.
    pub compiler_uses: (Vec<Name>, Vec<Name>),
}

/// A count the kernel bounds: a small natural number below 2^32.
fn count(n: Ref<Nat>, what: &str) -> Result<u32, String> {
    n.small().and_then(|n| u32::try_from(n).ok()).ok_or_else(|| format!("{what}: not a count below 2^32"))
}

fn names<C: Core>(h: &mut H<C>, l: Ref<List<lean::Name>>) -> Vec<Name> {
    l.iter().map(|n| native_name_ref(h, n)).collect()
}

fn name_array<C: Core>(h: &mut H<C>, a: Ref<Array<lean::Name>>) -> Vec<Name> {
    a.iter().map(|n| native_name_ref(h, n)).collect()
}

/// The functions the IR declarations of a stock module call, from its IR data `ir` (its `.ir`'s `ModuleData`, or its
/// private part's outside the module system), its own among them: LeapMeta's `irUses` of each (`IR.collectUsedDecls`)
/// in the lane's environment `env`, which serves the lookup of initializers only.
pub(crate) fn ir_uses<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, ir: Ref<'_, lean::ModuleData>) -> lean_rt::interp::R<Vec<Name>> {
    let decl_map = crate::meta::discr::parse_name(&mut rt.elab().m.st().names, "Lean.IR.declMapExt");
    let mut seen = FxHashSet::default();
    let mut uses = Vec::new();
    for pair in ir.entries().iter() {
        if native_name_ref(&mut rt.host, pair.fst()) != decl_map { continue; }
        for d in pair.snd().iter() {
            let d = d.downcast::<lean_rt::views::IrDecl>().map_err(lean_rt::interp::Trap)?;
            let called = lean_rt::calls::ir_uses(rt, env, d.to_owned())?;
            uses.extend(name_array(&mut rt.host, called.borrow()).into_iter().filter(|&n| seen.insert(n)));
        }
    }
    Ok(uses)
}
/// The names of a stock module's IR declarations, from its IR data `ir` ([`ir_uses`]): LeapMeta's `irNames`.
pub(crate) fn ir_names<C: Core>(rt: &mut Rt<H<C>>, ir: Ref<'_, lean::ModuleData>) -> lean_rt::interp::R<Vec<Name>> {
    let made = lean_rt::calls::ir_names(rt, ir)?;
    Ok(name_array(&mut rt.host, made.borrow()))
}

/// Of each function of `names`, the interface of its IR declaration in a stock module's IR data `ir`: LeapMeta's
/// `irHeadsAt`, its `irSig` and `irVia`; none for one it has none of. Only strings made from `ir` are kept, none of its
/// objects or names.
pub(crate) fn ir_heads_at<C: Core>(rt: &mut Rt<H<C>>, ir: Ref<'_, lean::ModuleData>, names: &[Name])
    -> lean_rt::interp::R<Vec<Option<(String, Option<String>)>>>
{
    let names: Vec<_> = names.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n)).collect();
    let heads = lean_rt::calls::ir_heads_at(rt, ir, lean_rt::obj::Obj::array_of(names.into_iter()))?;
    Ok(heads.borrow().iter().map(|h| h.get().map(|h| (h.fst().as_str().to_owned(), h.snd().get().map(|v| v.as_str().to_owned())))).collect())
}

/// The constants and functions a stock module's compiler data names, from its private part's data `d`: LeapMeta's
/// `stockCompilerUses`, those of its exported LCNF bodies (which an importer's compilation inlines) and its
/// specialisations, and those of its specialisation cache's keys (which an importer's specialisation matches).
pub(crate) fn compiler_uses<C: Core>(rt: &mut Rt<H<C>>, d: Ref<'_, lean::ModuleData>) -> lean_rt::interp::R<(Vec<Name>, Vec<Name>)> {
    let uses = lean_rt::calls::stock_compiler_uses(rt, d)?;
    let uses = uses.borrow();
    Ok((name_array(&mut rt.host, uses.fst()), name_array(&mut rt.host, uses.snd())))
}

fn expr<C: Core>(h: &mut H<C>, e: Ref<lean::Expr>) -> Result<crate::expr::Expr, String> {
    super::handles::to_expr(h, e.erase()).map_err(|t| t.0)
}

/// The constants named `names` of the module whose `.olean` part `d` is: each its constant, none when `d` has none of
/// that name. Only those are converted.
pub(super) fn constants_named<C: Core>(h: &mut H<C>, d: Ref<'_, lean::ModuleData>, names: &[Name]) -> Result<Vec<Option<Const>>, String> {
    use lean::ConstantInfoView as V;
    let wanted: FxHashSet<Name> = names.iter().copied().collect();
    let mut found: FxHashMap<Name, Const> = FxHashMap::default();
    for info in d.constants().iter() {
        let cv = match info.view() {
            V::AxiomInfo(c) => c.val().to_constant_val(),
            V::DefnInfo(c) => c.val().to_constant_val(),
            V::ThmInfo(c) => c.val().to_constant_val(),
            V::OpaqueInfo(c) => c.val().to_constant_val(),
            V::QuotInfo(c) => c.val().to_constant_val(),
            V::InductInfo(c) => c.val().to_constant_val(),
            V::CtorInfo(c) => c.val().to_constant_val(),
            V::RecInfo(c) => c.val().to_constant_val(),
        };
        let n = native_name_ref(h, cv.name());
        if wanted.contains(&n) { found.insert(n, constant(h, info)?); }
    }
    Ok(names.iter().map(|n| found.remove(n)).collect())
}

/// The native constant of `info`, checked to be a `ConstantInfo`.
fn constant<C: Core>(h: &mut H<C>, info: Ref<lean::ConstantInfo>) -> Result<Const, String> {
    use lean::ConstantInfoView as V;
    let cv = match info.view() {
        V::AxiomInfo(c) => c.val().to_constant_val(),
        V::DefnInfo(c) => c.val().to_constant_val(),
        V::ThmInfo(c) => c.val().to_constant_val(),
        V::OpaqueInfo(c) => c.val().to_constant_val(),
        V::QuotInfo(c) => c.val().to_constant_val(),
        V::InductInfo(c) => c.val().to_constant_val(),
        V::CtorInfo(c) => c.val().to_constant_val(),
        V::RecInfo(c) => c.val().to_constant_val(),
    };
    let what = || lean_rt::name::to_string(cv.name());
    let name = native_name_ref(h, cv.name());
    let lparams = names(h, cv.level_params());
    let ty = expr(h, cv.type_())?;
    let (kind, unsafe_) = match info.view() {
        V::AxiomInfo(c) => (Kind::Axiom, c.val().is_unsafe()),
        V::DefnInfo(c) => {
            let v = c.val();
            let hints = match v.hints().view() {
                lean::ReducibilityHintsView::Opaque => Hints::Opaque,
                lean::ReducibilityHintsView::Abbrev => Hints::Abbrev,
                lean::ReducibilityHintsView::Regular(r) => Hints::Regular(r.field0()),
            };
            // `DefinitionSafety`: unsafe, safe, partial.
            let safety = v.safety();
            if safety > 2 { return Err(format!("{}: definition safety {safety}", what())); }
            let all = Block::of(name, names(h, v.all()));
            (Kind::Def { value: expr(h, v.value())?, hints, all, partial: safety == 2 }, safety == 0)
        }
        V::ThmInfo(c) => {
            let v = c.val();
            (Kind::Thm { value: expr(h, v.value())?.into(), all: Block::of(name, names(h, v.all())) }, false)
        }
        V::OpaqueInfo(c) => {
            let v = c.val();
            (Kind::Opaque { value: expr(h, v.value())?, all: Block::of(name, names(h, v.all())) }, v.is_unsafe())
        }
        V::QuotInfo(c) => {
            let kind = c.val().kind();
            if kind > 3 { return Err(format!("{}: quotient kind {kind}", what())); }
            (Kind::Quot(kind), false)
        }
        V::InductInfo(c) => {
            let v = c.val();
            (Kind::Induct { nparams: count(v.num_params(), "numParams")?, nindices: count(v.num_indices(), "numIndices")?,
                all: names(h, v.all()), ctors: names(h, v.ctors()), is_rec: v.is_rec(), reflexive: v.is_reflexive(),
                nnested: count(v.num_nested(), "numNested")? }, v.is_unsafe())
        }
        V::CtorInfo(c) => {
            let v = c.val();
            (Kind::Ctor { induct: native_name_ref(h, v.induct()), cidx: count(v.cidx(), "cidx")?,
                nparams: count(v.num_params(), "numParams")?, nfields: count(v.num_fields(), "numFields")? }, v.is_unsafe())
        }
        V::RecInfo(c) => {
            let v = c.val();
            let mut rules = Vec::new();
            for r in v.rules().iter() {
                rules.push(RecRule { ctor: native_name_ref(h, r.ctor()), nfields: count(r.nfields(), "nfields")?, rhs: expr(h, r.rhs())? });
            }
            (Kind::Rec { all: names(h, v.all()), nparams: count(v.num_params(), "numParams")?,
                nindices: count(v.num_indices(), "numIndices")?, nmotives: count(v.num_motives(), "numMotives")?,
                nminors: count(v.num_minors(), "numMinors")?, rules, k: v.k() }, v.is_unsafe())
        }
    };
    Ok(Const { name, lparams, ty, kind, unsafe_ })
}

/// The entries of extension `ext` in module data `data`, each checked to be a `T`.
fn entries_of<'a, T: lean_rt::verified::Shape>(data: Ref<'a, lean::ModuleData>, ext: &str) -> Result<Vec<Ref<'a, T>>, String> {
    let mut out = Vec::new();
    for pair in data.entries().iter() {
        let (n, es) = (pair.fst(), pair.snd());
        if lean_rt::name::to_string(n) != ext { continue; }
        for e in es.iter() {
            out.push(e.check_shape::<T>().map_err(|e| format!("an entry of {ext}: {e}"))?);
        }
    }
    Ok(out)
}

/// A `Structural.eqnInfoExt` entry of module `module`: the function and its native equation info.
pub(super) fn structural_eqn_entry<C: Core>(h: &mut H<C>, e: Ref<'_, Prod<lean::Name, lean::StructuralEqnInfo>>, module: u32) -> Result<(Name, StructuralEqnInfo), String> {
    let info = e.snd();
    let (num_fixed, perms, rev_deps) = perms(info.fixed_param_perms())?;
    Ok((native_name_ref(h, info.decl_name()), StructuralEqnInfo { lparams: names(h, info.level_params()),
        ty: expr(h, info.type_())?, value: expr(h, info.value())?, rec_arg_pos: count(info.rec_arg_pos(), "recArgPos")?,
        decl_names: name_array(h, info.decl_names()), num_fixed, perms, rev_deps, module }))
}

/// `FixedParamPerms`, as the native equation infos hold them: the number of fixed parameters, each function's
/// permutation of them, and their reverse dependencies.
fn perms(p: Ref<lean::ElabFixedParamPerms>) -> Result<(u32, Vec<Vec<Option<u32>>>, Vec<Vec<Vec<u32>>>), String> {
    let perms = p.perms().iter().map(|perm| perm.iter().map(|x: Ref<Opt<Nat>>| match x.get() {
        None => Ok(None),
        Some(n) => count(n, "a fixed parameter's position").map(Some),
    }).collect::<Result<Vec<_>, _>>()).collect::<Result<Vec<_>, _>>()?;
    let rev_deps = p.rev_deps().iter().map(|ds| ds.iter().map(|d| d.iter().map(|n| count(n, "a reverse dependency"))
        .collect::<Result<Vec<_>, _>>()).collect::<Result<Vec<_>, _>>()).collect::<Result<Vec<_>, _>>()?;
    Ok((count(p.num_fixed(), "numFixed")?, perms, rev_deps))
}

/// The module whose verified parts are `image`'s: `olean` of them its `.olean` parts (exported, server, private; one
/// for a module outside the module system), the `module`-th of the build's layout ([`StockModule`]).
pub(super) fn read<C: Core>(rt: &mut Rt<H<C>>, image: &Image, olean: usize, module: u32) -> Result<StockModule, String> {
    let root = |i: usize| image.module_data(i).map_err(|e| format!("part {i}: {e}"));
    let (public, private) = (root(0)?, root(olean - 1)?);
    let h = &mut rt.host;
    let mut consts = Vec::with_capacity(private.constants().len());
    for info in private.constants().iter() { consts.push(constant(h, info)?); }
    let is_module = private.is_module();
    let (mut absent, mut axioms) = (Vec::new(), Vec::new());
    if is_module {
        let mut exported: FxHashMap<Name, bool> = FxHashMap::default();
        for c in public.constants().iter() {
            let axiom = matches!(c.view(), lean::ConstantInfoView::AxiomInfo(_));
            let n = match c.view() {
                lean::ConstantInfoView::AxiomInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::DefnInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::ThmInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::OpaqueInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::QuotInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::InductInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::CtorInfo(x) => x.val().to_constant_val().name(),
                lean::ConstantInfoView::RecInfo(x) => x.val().to_constant_val().name(),
            };
            exported.insert(native_name_ref(h, n), axiom);
        }
        for c in &consts {
            match exported.get(&c.name) {
                None => absent.push(c.name),
                Some(true) if !matches!(c.kind, Kind::Axiom) => axioms.push(c.name),
                Some(_) => {}
            }
        }
    }
    let mut wf = Vec::new();
    let mut wf_packers = Vec::new();
    for e in entries_of::<Prod<lean::Name, lean::WfEqnInfo>>(private, "Lean.Elab.WF.eqnInfoExt")? {
        let info = e.snd();
        let (num_fixed, perms, rev_deps) = perms(info.fixed_param_perms())?;
        let decl_name = native_name_ref(h, info.decl_name());
        let var_namess: Vec<Vec<Name>> = info.args_packer().iter().map(|ns| name_array(h, ns)).collect();
        wf.push((decl_name, WfEqnInfo { lparams: names(h, info.level_params()),
            ty: expr(h, info.type_())?, value: expr(h, info.value())?, decl_names: name_array(h, info.decl_names()),
            non_rec: native_name_ref(h, info.decl_name_non_rec()), num_fixed, perms, rev_deps, module }));
        wf_packers.push((decl_name, var_namess));
    }
    let mut structural = Vec::new();
    for e in entries_of::<Prod<lean::Name, lean::StructuralEqnInfo>>(private, "Lean.Elab.Structural.eqnInfoExt")? {
        structural.push(structural_eqn_entry(h, e, module)?);
    }
    let mut parser = Vec::new();
    for e in entries_of::<lean::ScopedEntry<lean::ParserOLeanEntry>>(public, "Lean.Parser.parserExtension")? {
        use crate::parse::state::Entry;
        let (ns, e) = match e.view() {
            lean::ScopedEntryView::Global(g) => (None, g.field0()),
            lean::ScopedEntryView::Scoped(s) => (Some(native_name_ref(h, s.field0())), s.field1()),
        };
        let entry = match e.view() {
            lean::ParserOLeanEntryView::Token(t) => Entry::Token(t.val().as_str().into()),
            lean::ParserOLeanEntryView::Kind(k) => Entry::Kind(native_name_ref(h, k.val())),
            lean::ParserOLeanEntryView::Category(c) => Entry::Category { cat: native_name_ref(h, c.cat_name()),
                decl: native_name_ref(h, c.decl_name()), behavior: match c.behavior() {
                    0 => crate::parse::engine::Behavior::Default,
                    1 => crate::parse::engine::Behavior::Symbol,
                    2 => crate::parse::engine::Behavior::Both,
                    b => return Err(format!("a parser category's behavior {b}")),
                } },
            lean::ParserOLeanEntryView::Parser(p) => Entry::Parser { cat: native_name_ref(h, p.cat_name()),
                decl: native_name_ref(h, p.decl_name()), prio: count(p.prio(), "a parser's priority")? },
        };
        parser.push((ns, entry));
    }
    let st = rt.elab().m.st_ref();
    let consts = order(st, consts)?;
    let json = |ns: &[Name]| ns.iter().map(|&n| crate::record::name_json(&st.names, n)).collect::<Vec<_>>();
    let visibility = if is_module {
        serde_json::json!({"module": true, "absent": json(&absent), "axioms": json(&axioms)})
    } else {
        serde_json::json!({"module": false})
    };
    Ok(StockModule { consts, parser, visibility, wf, wf_packers, structural, ir_uses: Vec::new(), own_ir: Vec::new(), compiler_uses: (Vec::new(), Vec::new()) })
}

/// `consts` in an order the kernel admits them in: each unit after the module's own constants its members mention,
/// where a unit is a constant alone, or a block admitted together: an inductive block's types and constructors, a
/// mutual block of definitions (`all`), the recursors of one inductive block. Within a unit, types come first, then
/// constructors, then the rest. A `.olean` holds its constants in the order of a hash map.
fn order(st: &crate::env::Store, consts: Vec<Const>) -> Result<Vec<Const>, String> {
    let index: FxHashMap<Name, usize> = consts.iter().enumerate().map(|(i, c)| (c.name, i)).collect();
    // The units, as disjoint sets: each named by its lowest index once all blocks are joined.
    let mut parent: Vec<usize> = (0..consts.len()).collect();
    fn find(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i { parent[i] = parent[parent[i]]; i = parent[i]; }
        i
    }
    let join = |parent: &mut Vec<usize>, members: &[usize]| {
        for w in members.windows(2) {
            let (a, b) = (find(parent, w[0]), find(parent, w[1]));
            parent[a.max(b)] = a.min(b);
        }
    };
    let definition = |c: &Const| matches!(c.kind, Kind::Def { .. } | Kind::Thm { .. } | Kind::Opaque { .. });
    let mut recursors: FxHashMap<Vec<Name>, Vec<usize>> = FxHashMap::default();
    for (i, c) in consts.iter().enumerate() {
        let block: Vec<usize> = match &c.kind {
            Kind::Induct { all, ctors, .. } => all.iter().chain(ctors).filter_map(|n| index.get(n)).copied().collect(),
            // A mutual block of definitions; its `all` may also name other constants (an inductive type whose
            // recursor's compiled form it is), which are not of the block.
            Kind::Def { all: Block::Mutual(all), .. } | Kind::Thm { all: Block::Mutual(all), .. }
            | Kind::Opaque { all: Block::Mutual(all), .. } =>
                std::iter::once(i).chain(all.iter().filter_map(|n| index.get(n)).copied().filter(|&j| definition(&consts[j]))).collect(),
            Kind::Rec { all, .. } => { recursors.entry(all.clone()).or_default().push(i); continue }
            _ => continue,
        };
        join(&mut parent, &block);
    }
    for rs in recursors.values() { join(&mut parent, rs); }
    let unit: Vec<usize> = (0..consts.len()).map(|i| find(&mut parent, i)).collect();
    let mut members: Vec<Vec<usize>> = vec![Vec::new(); consts.len()];
    for i in 0..consts.len() { members[unit[i]].push(i); }
    let rank = |c: &Const| match c.kind { Kind::Induct { .. } => 0, Kind::Ctor { .. } => 1, _ => 2 };
    for m in &mut members { m.sort_by_key(|&i| rank(&consts[i])); }
    // The units each unit waits for: those of the module's constants its members mention.
    let mut waits: Vec<FxHashSet<usize>> = vec![FxHashSet::default(); consts.len()];
    let mut seen: FxHashSet<crate::expr::Expr> = FxHashSet::default();
    let mut todo: Vec<crate::expr::Expr> = Vec::new();
    for (i, c) in consts.iter().enumerate() {
        let ui = unit[i];
        todo.clear();
        todo.push(c.ty);
        if let Some(v) = c.eager_value() { todo.push(v); }
        if let Kind::Rec { rules, all, .. } = &c.kind {
            todo.extend(rules.iter().map(|r| r.rhs));
            waits[ui].extend(all.iter().filter_map(|n| index.get(n)).map(|&j| unit[j]));
        }
        if let Kind::Ctor { induct, .. } = &c.kind && let Some(&j) = index.get(induct) {
            waits[ui].insert(unit[j]);
        }
        seen.clear();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            use crate::expr::E;
            match st.ex.get(e) {
                E::Const(n, _) => if let Some(&j) = index.get(&n) { waits[ui].insert(unit[j]); },
                E::App(f, a) => todo.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
                E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
                _ => {}
            }
        }
    }
    let units: Vec<usize> = (0..consts.len()).filter(|&u| unit[u] == u).collect();
    let mut indeg = vec![0usize; consts.len()];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); consts.len()];
    for &u in &units {
        waits[u].remove(&u);
        indeg[u] = waits[u].len();
        for &w in &waits[u] {
            dependents[w].push(u);
        }
    }
    // Kahn's order over units: exact wave-by-wave ascending `.olean` sweep (units unblocked earlier in a wave are
    // placed in the same pass if their index > u, otherwise in the next pass — identical to the original sweep).
    let mut placed = vec![false; consts.len()];
    let mut out_order = Vec::with_capacity(consts.len());
    let mut cur: std::collections::BinaryHeap<std::cmp::Reverse<usize>> =
        units.iter().copied().filter(|&u| indeg[u] == 0).map(std::cmp::Reverse).collect();
    let mut next: Vec<usize> = Vec::new();
    let mut left = units.len();
    while !cur.is_empty() {
        while let Some(std::cmp::Reverse(u)) = cur.pop() {
            placed[u] = true;
            left -= 1;
            out_order.extend(members[u].iter().copied());
            for &d in &dependents[u] {
                indeg[d] -= 1;
                if indeg[d] == 0 {
                    if d > u {
                        cur.push(std::cmp::Reverse(d));
                    } else {
                        next.push(d);
                    }
                }
            }
        }
        for d in next.drain(..) {
            cur.push(std::cmp::Reverse(d));
        }
    }
    if left > 0 {
        let stuck = units.iter().find(|&&u| !placed[u]).copied().expect("a unit left");
        let n = consts[stuck].name;
        return Err(format!("its constants mention each other in a cycle (one: {})", st.names.display(n)));
    }
    let mut slots: Vec<Option<Const>> = consts.into_iter().map(Some).collect();
    Ok(out_order.into_iter().map(|i| slots[i].take().expect("each constant once")).collect())
}

/// Lean's PhaseExt exports sorted arrays of pure declarations and impure signatures.
fn phase_entry<'a, T: 'a>(entries: Ref<'a, Array<T>>, name: Ref<'_, lean::Name>,
    key: impl Fn(Ref<'a, T>) -> Ref<'a, lean::Name>) -> Option<Ref<'a, T>>
{
    let entries = entries.as_slice();
    let i = entries.binary_search_by(|&e| lean_rt::name::name_quick_cmp(key(e).erase(), name.erase())).ok()?;
    Some(entries[i])
}

/// As Leap.lcnfUses, on the local copy. No name from a temporary provider image
/// may enter the host's address-keyed caches.
fn lcnf_uses<C: Core>(h: &mut H<C>, decl: Ref<lean::LcnfDecl>, uses: &mut Vec<Name>) {
    use lean::{LcnfAltView as A, LcnfCodeView as K, LcnfLetValueView as V};
    let lean::LcnfDeclValueView::Code(body) = decl.value().view() else { return };
    let mut todo = vec![body.code()];
    while let Some(code) = todo.pop() {
        match code.view() {
            K::Let(l) => {
                todo.push(l.k());
                let n = match l.decl().value().view() {
                    V::Const(c) => c.decl_name(),
                    V::Fap(c) => c.fn_(),
                    V::Pap(c) => c.fn_(),
                    _ => continue,
                };
                uses.push(native_name_ref(h, n));
            }
            K::Jp(j) => todo.extend([j.k(), j.decl().value()]),
            K::Fun(f) => todo.extend([f.k(), f.decl().value()]),
            K::Cases(c) => todo.extend(c.cases().alts().iter().map(|alt| match alt.view() {
                A::Alt(a) => a.code(), A::CtorAlt(a) => a.code(), A::Default(a) => a.code(),
            })),
            _ => {}
        }
    }
}

/// Check the definitions a compiler importing a converted module can inline or
/// specialize, including their types, attributes, transparency and visibility.
pub(super) fn helper_lcnf<C: Core>(rt: &mut Rt<H<C>>, image: &Image, definer: Name, functions: &[Name])
    -> Result<Vec<Result<Vec<Name>, String>>, String>
{
    let last = image.hashes().len() - 1;
    let private = image.module_data(last)?;
    let exported = if last == 0 { private } else { image.module_data(0)? };
    let mut results = vec![Ok(Vec::new()); functions.len()];
    let names: Vec<_> = functions.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n)).collect();
    for ext in ["Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt", "Lean.Compiler.LCNF.impureSigExt"] {
        let signature = ext == "Lean.Compiler.LCNF.impureSigExt";
        let local = super::env::provider_entries(rt, definer, ext)?;
        let key = lean_rt::obj::Obj::<lean::Name>::of_str(ext);
        for (i, data) in [exported, private].into_iter().enumerate() {
            if i == 1 && last == 0 && local[0].same(local[1]) { continue; }
            let stock = data.entries().iter().find(|p| p.fst().eq(key.borrow())).map(|p| p.snd().erase())
                .unwrap_or(lean_rt::obj::empty_array());
            let mismatch = || format!("different {} {ext} entries", ["exported", "private"][i]);
            if signature {
                let ours = local[i].downcast::<Array<lean::LcnfSignature>>()?;
                let stock = stock.check_shape::<Array<lean::LcnfSignature>>()?;
                for (n, result) in names.iter().zip(&mut results) {
                    let a = phase_entry(ours, n.borrow(), |s| s.name());
                    let b = phase_entry(stock, n.borrow(), |s| s.name());
                    match (a, b) {
                        (None, None) => {}
                        (Some(a), Some(b)) if super::ir_compare::same(a.erase(), b.erase()) => {}
                        _ => *result = Err(mismatch()),
                    }
                }
            } else {
                let ours = local[i].downcast::<Array<lean::LcnfDecl>>()?;
                let stock = stock.check_shape::<Array<lean::LcnfDecl>>()?;
                for (n, result) in names.iter().zip(&mut results) {
                    let Ok(uses) = result else { continue };
                    let a = phase_entry(ours, n.borrow(), |d| d.to_signature().name());
                    let b = phase_entry(stock, n.borrow(), |d| d.to_signature().name());
                    match (a, b) {
                        (None, None) => {}
                        (Some(a), Some(b)) if super::ir_compare::same(a.erase(), b.erase()) => lcnf_uses(&mut rt.host, a, uses),
                        _ => *result = Err(mismatch()),
                    }
                }
            }
        }
    }
    for deps in results.iter_mut().flatten() {
        deps.sort_unstable();
        deps.dedup();
    }
    Ok(results)
}

/// Check parameter types, borrow flags and body, then collect calls from leap's copy.
pub(super) fn helper_ir<C: Core>(rt: &mut Rt<H<C>>, image: &Image, module: Name, definer: Name, functions: &[Name])
    -> Result<Vec<Result<Vec<Name>, String>>, String>
{
    let data = image.module_data(image.hashes().len() - 1)?;
    let ext = lean_rt::obj::Obj::<lean::Name>::of_str("Lean.IR.declMapExt");
    let entry = data.entries().iter().find(|p| p.fst().eq(ext.borrow())).ok_or("no stock IR declarations")?;
    let stock = entry.snd().check_shape::<Array<lean::IrDecl>>()?;
    let ours = super::env::module_functions(rt, definer).ok_or("no local compiled code")?;
    let env = super::env::environment(rt, module).map_err(|t| t.0)?;
    Ok(functions.iter().map(|&f| {
        let name = super::syntax::lean_name_owned(&mut rt.host, f);
        let lookup = |decls| super::env::lookup_ir_decl(decls, name.borrow().erase());
        let a = lookup(ours).ok_or("no local compiled code")?.downcast::<lean::IrDecl>()?;
        let b = lookup(stock.erase()).ok_or("no stock compiled code")?;
        if !matches!(a.view(), lean::IrDeclView::Fdecl(_)) || !super::ir_compare::same(a.erase(), b) {
            return Err("different compiled bodies".into());
        }
        let calls = lean_rt::calls::ir_uses(rt, env.ref_handle(), a.to_owned()).map_err(|t| t.0)?;
        Ok(calls.borrow().iter().map(|n| native_name_ref(&mut rt.host, n)).collect())
    }).collect())
}
