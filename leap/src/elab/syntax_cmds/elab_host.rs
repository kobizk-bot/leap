//! The syntax commands and quotations inside `elab_command`: the [`Host`] over the elaborator and the parser
//! state the driver gives it, and a command's [`Out`] turned into the command's effects.
use std::sync::Arc;
use super::{Host, Out, R};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::command::ParserEffect;
use crate::env::Const;
use crate::name::Name;
use crate::parse::engine::Scope;
use crate::parse::module::Kind;
use crate::parse::parsers::AliasInfo;
use crate::parse::stx::Stx;
use crate::syntax::Syntax;
use rustc_hash::FxHashMap;

/// The declaration ranges of the definitions a syntax command makes, as Lean's elaboration of the `def`s its
/// expansion makes gives them (the syntax's reference positions): the parser definitions', the category
/// declaration's (with its name), and the other definitions', each a range and a selection, or none.
#[derive(Clone, Default)]
pub struct SyntaxRanges {
    pub parser: Option<(Syntax, Syntax)>,
    pub category: Option<(Name, Syntax, Syntax)>,
    pub other: Option<(Syntax, Syntax)>,
}

/// What the elaborator sees of the parser while it elaborates a command: the parser state the command was
/// parsed in, the parser aliases, and the file's text. The driver sets it before each command.
#[derive(Clone)]
pub struct ParserView {
    pub scope: Arc<Scope>,
    pub aliases: Arc<FxHashMap<Name, AliasInfo>>,
    pub src: std::sync::Arc<str>,
}

struct ElabHost<'a, C: Core> {
    e: &'a mut Elab<C>,
    view: ParserView,
}

impl<C: Core> ElabHost<'_, C> {
    fn quotation_vars_in(&mut self, scope: u64) -> [Name; 3] {
        ["info", "scp", "quotCtx"].map(|base| {
            let name = self.e.m.st().names.of(base);
            self.e.add_scope(name, scope)
        })
    }
}

/// `base._@.module._hyg.k`, Lean's macro-scoped name.
fn hygienic(names: &mut crate::name::Names, base: &str, module: Name, k: u64) -> Name {
    let b = names.str(Name::ANON, base);
    let at = names.str(b, "_@");
    let m = names.append(at, module);
    let hyg = names.str(m, "_hyg");
    names.num(hyg, k)
}

impl<C: Core> Host for ElabHost<'_, C> {
    fn log_error(&mut self, reference: &Syntax, message: String) -> R<()> {
        self.e.log_at(reference, crate::elab::log::Severity::Error, message.into()).map_err(|e| format!("{e:?}").into())
    }
    fn st(&mut self) -> &mut crate::env::Store {
        self.e.m.st()
    }
    fn st_ref(&self) -> &crate::env::Store {
        self.e.m.st_ref()
    }
    fn find(&self, n: Name) -> Option<&Const> {
        self.e.m.find(n)
    }
    fn finish_syntax(&mut self, out: &mut Out) -> R<()> {
        for (entry, _) in &out.parser {
            if let crate::parse::state::Entry::Kind(k) = entry {
                Arc::make_mut(&mut self.view.scope).kinds.insert(*k);
            }
        }
        self.e.apply_out(std::mem::take(out)).and_then(|()| self.e.finish_command()).map_err(|e| match e.report_message() {
            Ok(m) => super::Error { at: None, message: m },
            Err(_) => "syntax command elaboration postponed or out of fuel".into(),
        })
    }
    fn namespace(&self) -> Name {
        self.e.command.scope.ns
    }
    fn module(&self) -> Name {
        self.e.module
    }
    fn parser_scope(&self) -> &Scope {
        &self.view.scope
    }
    fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<String>)> {
        let r = self.e.resolve_global(id);
        r.into_iter().map(|(n, fs)| (n, fs.iter().map(|f| self.e.m.st_ref().names.display(*f)).collect())).collect()
    }
    fn resolve_namespace(&mut self, id: Name) -> Vec<Name> {
        self.e.resolve_namespace(id).unwrap_or_default()
    }
    fn section_var_uid(&self, id: Name) -> Option<Name> {
        self.e.command.scope.vars.iter().rev().find(|v| v.name == id).map(|v| v.uid)
    }
    fn source(&self) -> &str {
        &self.view.src
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        self.e.macro_scoped(base)
    }
    fn quoted_name(&mut self, base: &str) -> Name {
        let b = self.e.m.st().names.of(base);
        self.e.add_scope(b, self.e.command_scope)
    }
    fn take_macro_scopes(&mut self, n: usize) {
        self.e.take_macro_scopes(n);
    }
    fn take_section_variable_scopes(&mut self) {
        self.e.take_section_variable_scopes();
    }
    type DeclContext = crate::elab::hygiene::DeclQuotOuter;
    fn enter_decl_context(&mut self, decl: Name) -> Self::DeclContext {
        let names = &mut self.e.m.st().names;
        let last = names.last_str(decl).expect("an auxiliary definition's name").to_string();
        let id = names.str(Name::ANON, &last);
        let hint = crate::elab::hygiene::names_hash(names, &[id]);
        self.e.enter_decl_quot_context(hint)
    }
    fn leave_decl_context(&mut self, outer: Self::DeclContext) {
        self.e.leave_decl_quot_context(outer);
    }
    fn hygiene(&self) -> bool {
        self.e.m.opts().hygiene
    }
    fn quot_vars(&mut self) -> [Name; 3] {
        let scope = self.e.fresh_macro_scope();
        self.quotation_vars_in(scope)
    }
    fn is_node_kind(&self, n: Name) -> bool {
        self.view.scope.kinds.contains(&n)
    }
    fn elab_value(&mut self, v: &crate::syntax::Syntax, ty: Name, decl: Name, attrs: &Stx) -> R<super::Definition> {
        self.e.syntax_value(v, ty, decl, attrs)
    }
    fn decl_export(&self, c: &Const, attrs: &Stx) -> crate::modules::Exported {
        self.e.syntax_export(c, attrs)
    }
    fn regular_hints(&self, value: crate::expr::Expr) -> crate::env::Hints {
        self.e.regular_hints(value)
    }
    fn expand_macro(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.e.lean_meta_expand_macro(&stx.to_syntax()).map(|r| r.map(|x| Stx::of_syntax(&x)).map_err(super::Error::from))
    }
    fn expand_macro_reporting_deprecated(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.e.expand_macro_reporting_deprecated(&stx.to_syntax()).map(|r| r.map(|x| Stx::of_syntax(&x)).map_err(super::Error::from))
    }
    fn with_macro_stack_entry<T>(&mut self, stx: &Stx, new: &Stx, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.e.term_reader.expansions.push_back((stx.to_syntax(), new.to_syntax()));
        let r = f(self);
        self.e.term_reader.expansions.pop_back();
        r
    }
    fn has_cdot(&self, stx: &Stx) -> bool {
        self.e.has_cdot(&stx.to_syntax(), None)
    }
    fn expand_cdot(&mut self, e: &Stx, info: Option<Name>) -> R<Option<Stx>> {
        Ok(self.e.expand_cdot(&e.to_syntax(), info)?.map(|s| Stx::of_syntax(&s)))
    }
    fn precheck_notation(&mut self, qrhs: &Stx, local: bool) -> R<()> {
        let decl = if local { "Leap.precheckLocalNotationCommand" } else { "Leap.precheckNotationCommand" };
        self.e.lean_builtin_command(decl, "notation", false, qrhs).map_err(|e| format!("{e:?}").into())
    }
    fn set_exporting(&mut self, exporting: bool) -> bool {
        let old = self.e.exporting();
        self.e.set_exporting(exporting);
        old
    }
    fn scope_public(&self) -> bool {
        self.e.command.scope.public
    }
    fn record_extra_mod_use_from_decl(&mut self, decl: Name, is_meta: bool) -> R<()> {
        self.e.record_extra_mod_use_from_decl(decl, is_meta).map_err(super::Error::from)
    }
    fn alias(&self, n: Name) -> Option<AliasInfo> {
        self.view.aliases.get(&n).copied()
    }
    fn check_deprecated_const(&mut self, stx: &Stx, c: Name) -> R<()> {
        let e = self.e.m.st().cnst(c, &[]);
        self.e.check_term_deprecation(&stx.to_syntax(), e, None, crate::elab::lean_meta::DeprecationHint::Ident).map_err(super::Error::from)
    }
    fn with_deprecation_context<T>(&mut self, deprecated: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.e.check_deprecated;
        if deprecated {
            self.e.check_deprecated = crate::elab::DeprecationCheck::None;
        }
        let r = f(self);
        self.e.check_deprecated = prev;
        r
    }
    fn is_deprecated_syntax(&mut self, kind: Name) -> bool {
        self.e.syntax_is_deprecated(kind).unwrap_or(false)
    }
}

impl<C: Core> Elab<C> {
    /// `runTermElabM`'s elaboration of the section variables, the elaboration's state left as it was: only the scopes
    /// it takes stay taken.
    fn take_section_variable_scopes(&mut self) {
        if self.command.scope.vars.is_empty() {
            return;
        }
        let saved = self.save_elab();
        let lctx = self.m.lctx();
        let errors = std::mem::take(&mut self.errors);
        let univs = std::mem::replace(&mut self.level_names, self.command.scope.univs.clone());
        let vars = self.command.scope.vars.clone();
        let messages = self.messages.clone();
        let _ = self.elab_section_vars(&vars, vars.len());
        self.messages = messages;
        self.restore_elab(&saved);
        self.m.set_lctx(lctx);
        self.errors = errors;
        self.level_names = univs;
    }

    /// The definition `decl : ty := value` as `meta def` elaborates it: the auxiliary declarations the elaboration
    /// makes (matchers), then the definition, metavariables instantiated, with the regular hints Lean gives it.
    /// Term macros expand after quotation compilation, as in an ordinary definition. The elaboration's terms
    /// are discarded by the next elaboration unless persisted; auxiliary metadata stays as the command commits it.
    pub(super) fn syntax_value(&mut self, value: &crate::syntax::Syntax, ty: Name, decl: Name, attrs: &Stx) -> R<super::Definition> {
        self.with_fresh_aux_name_base(decl, |me| me.syntax_value_inner(value, ty, decl, attrs))
    }

    fn syntax_value_inner(&mut self, value: &crate::syntax::Syntax, ty: Name, decl: Name, attrs: &Stx) -> R<super::Definition> {
        self.reset();
        self.command.scope.sync(&mut self.m);
        // `elabMutualDef`'s context: the declaration name for auxiliary names, exported unless private or the body
        // is not exposed (a generated `meta def` outside an `@[expose] meta section`).
        self.decl_name = decl;
        // Generated syntax definitions are meta, including auxiliary code emitted while elaborating their bodies.
        self.mark_meta(decl);
        self.let_recs_to_lift.clear();
        let private = self.m.st_ref().names.display(self.m.st_ref().names.root(decl)) == "_private";
        self.set_exporting(!private && self.syntax_exposed(attrs));
        let ty = self.m.st().cnst(ty, &[]);
        let value = self.expand_term_macros(value)?;
        // Retain the instantiated body (`mkBodyInfo`) for consumers of the info tree, as `elabFunValues` does.
        let r: crate::meta::R<_> = self.with_body_info(&value, |me| {
            let x = me.elab(&value, Some(ty))?;
            // `elabMutualDef`'s `synthesizeSyntheticMVarsNoPostponing`.
            me.synthesize(crate::elab::Postpone::No)?;
            Ok(me.m.instantiate_mvars(x))
        });
        let mut x = match r {
            Ok(x) => x,
            Err(e) => return Err(match e.report_message() {
                Ok(m) => format!("elaboration: {}", self.error_text(&m)),
                Err(_) => "elaboration: postponed or out of fuel".into(),
            }.into()),
        };
        let (mut lparams, mut ty, mut aux_before, mut custom_hints) = (Vec::new(), ty, None, None);
        let mut groups = Vec::new();
        if !self.let_recs_to_lift.is_empty() {
            let main = crate::elab::let_rec::MainDef {
                ref_: self.get_ref().clone(),
                declaration: crate::syntax::Syntax::missing(),
                name: decl,
                kind: crate::elab::decl::DeclKind::Def,
                example: false,
                header: ty,
                value: x,
                fun_local: None,
                var_ids: Vec::new(),
                used: None,
                user_univs: Vec::new(),
                modifiers: crate::elab::predef::Modifiers {
                    compute_kind: crate::elab::predef::ComputeKind::Meta,
                    ..Default::default()
                },
                termination: crate::elab::predef::TerminationHints::none(),
            };
            let elab = match self.with_command_aux_names(|me| me.let_rec_closure(vec![main])) {
                Ok(elab) => elab,
                Err(e) => return Err(match e.report_message() {
                    Ok(m) => format!("elaboration: {}", self.error_text(&m)),
                    Err(_) => "elaboration: postponed or out of fuel".into(),
                }.into()),
            };
            lparams = elab.lparams;
            ty = elab.ty;
            x = elab.value;
            aux_before = Some(elab.aux_before);
            custom_hints = elab.hints;
            groups = elab.groups;
        }
        let mut out = Vec::new();
        let aux_all = self.aux_decls.take();
        let split = aux_before.unwrap_or(aux_all.len()).min(aux_all.len());
        let mut kernel_replacements = Vec::new();
        let mut check_limits = rustc_hash::FxHashMap::default();
        let mut push_aux = |me: &mut Self, a: crate::elab::decl::AuxDecl, out: &mut Vec<(Const, crate::modules::Exported)>| -> R<()> {
            let (ty, value) = (crate::env::strip_unexported_mdata(me.m.st(), a.ty), crate::env::strip_unexported_mdata(me.m.st(), a.value));
            let st = me.m.st_ref();
            let unclosed = [ty, value].iter().any(|&e| st.ex.has_any_mvar(e) || st.has_fvar(e));
            let kind = a.const_kind(value);
            let mut c = Const { name: a.name, lparams: a.lparams, ty, kind, unsafe_: a.unsafe_ };
            if let Some(limit) = a.check_limit { check_limits.insert(a.name, limit); }
            if let Some(mut axiom) = a.kernel_replacement {
                axiom.ty = me.m.st().persist(axiom.ty).expect("the persistent segment is full");
                let preliminary = if unclosed {
                    let info = me.preliminary_decl_info(&c)?;
                    c = (*axiom).clone();
                    Some(info)
                } else {
                    None
                };
                kernel_replacements.push(super::KernelRecovery { axiom: *axiom, preliminary });
            } else {
                if unclosed {
                    return Err("elaboration: an auxiliary declaration is not closed".into());
                }
                // `addDecl`'s `warnIfUsesSorry`, at the command.
                let reference = me.get_ref().clone();
                me.warn_if_uses_sorry(&reference, &[&c])?;
            }
            out.push((c, a.exported));
            Ok(())
        };
        let mut aux_iter = aux_all.into_iter();
        for a in aux_iter.by_ref().take(split) {
            push_aux(self, a, &mut out)?;
        }
        self.commit_aux_info();
        if self.m.st_ref().ex.has_any_mvar(x) {
            return Err("elaboration: the value has metavariables left".into());
        }
        let probe = Const { name: decl, lparams, ty, kind: crate::env::Kind::Def { value: x, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        let exported = self.syntax_export(&probe, attrs);
        let hints = custom_hints.unwrap_or_else(|| {
            let outer = self.replace_exporting(exported == crate::modules::Exported::AsIs);
            let h = self.regular_hints(x);
            self.set_exporting(outer);
            h
        });
        let c = Const { kind: crate::env::Kind::Def { value: x, hints, all: crate::env::Block::Alone, partial: false }, ..probe };
        let reference = self.get_ref().clone();
        self.warn_if_uses_sorry(&reference, &[&c])?;
        out.push((c, exported));
        for a in aux_iter {
            push_aux(self, a, &mut out)?;
        }
        Ok(super::Definition { consts: out, kernel_replacements, check_limits, groups })
    }

    /// The generated `meta def`'s body exposure, including its explicit declaration attributes.
    fn syntax_exposed(&self, attrs: &Stx) -> bool {
        let attrs = attrs.to_syntax();
        let attrs = attrs.arg(0).arg(1);
        let has = |name: &str| attrs.args().iter().any(|a| self.attr_named(a, name));
        if has("no_expose") { false } else if has("expose") { true } else { self.command.scope.expose && self.command.scope.meta }
    }

    pub(super) fn syntax_export(&self, c: &Const, attrs: &Stx) -> crate::modules::Exported {
        use crate::modules::Exported;
        if let Some(export) = self.private_decl_export(c.name) {
            export
        } else if !self.module_file {
            Exported::AsIs
        } else if matches!(c.kind, crate::env::Kind::Thm { .. }) || !self.syntax_exposed(attrs) {
            Exported::Axiom
        } else {
            Exported::AsIs
        }
    }

    /// The parser view the next commands are elaborated with.
    pub fn set_parser_view(&mut self, v: ParserView) {
        self.parser_view = Some(v);
    }

    fn host(&mut self) -> crate::meta::R<ElabHost<'_, C>> {
        let Some(view) = self.parser_view.clone() else { return crate::meta::err("the parser view is not set (set_parser_view)") };
        Ok(ElabHost { e: self, view })
    }

    /// `stx` as the elaborator's tree, its quotations and syntax matches expanded.
    pub fn command_syntax(&mut self, stx: &Stx) -> crate::meta::R<crate::syntax::Syntax> {
        let r = {
            let mut h = self.host()?;
            super::quot::to_syntax(&mut h, stx)
        };
        r.or_else(|e| self.syntax_error(e))
    }

    /// `stxQuot.expand` uses the scope already reserved by `elabTermAux`.
    pub(in crate::elab) fn term_quotation(&mut self, stx: &Stx) -> crate::meta::R<Syntax> {
        let scope = self.command_scope;
        let result = {
            let mut host = self.host()?;
            super::quot::Q::new(&mut host).expand_quotation(stx, |host| host.quotation_vars_in(scope))
        };
        result.or_else(|error| self.syntax_error(error))
    }

    /// `match_syntax.expand` on a term `match` with quotation patterns, made by the `do` elaborator: its patterns as
    /// written, its right-hand sides as they are.
    pub(crate) fn expand_syntax_match(&mut self, m: &crate::syntax::Syntax) -> crate::meta::R<crate::syntax::Syntax> {
        let r = {
            let mut h = self.host()?;
            super::quot::Q::new(&mut h).match_syntax_of(m)
        };
        r.or_else(|e| self.syntax_error(e))
    }

    /// A syntax-extending command, its effects added to the command's; `None` when `stx` is none of them.
    pub fn syntax_command(&mut self, stx: &Stx) -> Option<crate::meta::R<()>> {
        if self.m.opts().trace_elab_command && let Some(r) = self.lean_syntax_command(stx) {
            return Some(r);
        }
        let ranges = self.syntax_command_ranges(stx);
        let outer = std::mem::replace(&mut self.syntax_ranges, ranges);
        let r = self.syntax_command_with_ranges(stx);
        self.syntax_ranges = outer;
        r
    }

    /// With `trace.Elab.command`, which shows the commands a syntax-extending command expands to, Lean's own
    /// elaboration of it: the `syntax` command elaborators make their definitions' commands and the macros expand into
    /// commands, each elaborated as a command. `None` for other commands.
    fn lean_syntax_command(&mut self, stx: &Stx) -> Option<crate::meta::R<()>> {
        let kind = self.m.st_ref().names.display(stx.node_kind()?);
        let elaborator = match kind.as_str() {
            "Lean.Parser.Command.syntax" => "Leap.elabSyntaxCommand",
            "Lean.Parser.Command.syntaxAbbrev" => "Lean.Elab.Command.elabSyntaxAbbrev",
            "Lean.Parser.Command.notation" | "Lean.Parser.Command.mixfix" | "Lean.Parser.Command.macro"
            | "Lean.Parser.Command.macro_rules" | "Lean.Parser.Command.elab" | "Lean.Parser.Command.elab_rules" => {
                return self.lean_meta_core_command(stx);
            }
            _ => return None,
        };
        Some(self.lean_builtin_command(elaborator, &kind, false, stx))
    }

    /// `SyntaxRanges` of the syntax command `stx`. `syntax`: the parser definition's range is the command's, its
    /// selection the `(name := n)` identifier, else the keyword. `macro` quotes its parser and rules from the
    /// keyword through the right-hand side. `declare_syntax_cat c` selects `c` for the category. Standalone
    /// `macro_rules` sets its own ranges for each group.
    fn syntax_command_ranges(&mut self, stx: &Stx) -> SyntaxRanges {
        let both = || {
            let whole = stx.to_syntax();
            Some((whole.clone(), whole))
        };
        let kind = stx.node_kind().map(|k| self.m.st_ref().names.display(k)).unwrap_or_default();
        match kind.as_str() {
            "Lean.Parser.Command.syntax" | "Lean.Parser.Command.macro" | "Lean.Parser.Command.notation"
            | "Lean.Parser.Command.elab" => {
                let range = if kind == "Lean.Parser.Command.macro" {
                    let tail = super::arg(stx, 8);
                    Syntax::node(self.k.null, vec![super::arg(stx, 3).to_syntax(), super::arg(&tail, 3).to_syntax()])
                } else {
                    stx.to_syntax()
                };
                let named = super::arg(stx, 5);
                let selection = if !named.args().is_empty() {
                    let id = super::arg(&super::arg(&named, 0), 3).to_syntax();
                    if id.ident_name().and_then(|n| self.decl_namespace(n)).is_some() { range.clone() } else { id }
                } else if matches!(kind.as_str(), "Lean.Parser.Command.syntax" | "Lean.Parser.Command.elab") {
                    super::arg(stx, 3).to_syntax()
                } else {
                    range.clone()
                };
                let other = (kind != "Lean.Parser.Command.syntax").then(|| (range.clone(), range.clone()));
                SyntaxRanges { parser: Some((range, selection)), other, ..Default::default() }
            }
            "Lean.Parser.Command.syntaxAbbrev" => {
                let id = super::arg(stx, 3);
                let selection = if super::ident(&id).and_then(|n| self.decl_namespace(n)).is_some() { stx.clone() } else { id };
                SyntaxRanges { other: Some((stx.to_syntax(), selection.to_syntax())), ..Default::default() }
            }
            "Lean.Parser.Command.elab_rules" | "Lean.Parser.Command.mixfix" => SyntaxRanges { other: both(), ..Default::default() },
            "Lean.Parser.Command.syntaxCat" => {
                let cat = super::ident(&super::arg(stx, 2)).unwrap_or(Name::ANON);
                let category = self.m.st().names.of("Lean.Parser.Category");
                let decl = self.m.st().names.append(category, cat);
                SyntaxRanges { parser: both(), category: Some((decl, stx.to_syntax(), super::arg(stx, 2).to_syntax())), other: both() }
            }
            _ => SyntaxRanges::default(),
        }
    }

    fn syntax_command_with_ranges(&mut self, stx: &Stx) -> Option<crate::meta::R<()>> {
        let mut h = match self.host() {
            Ok(h) => h,
            Err(e) => return Some(Err(e)),
        };
        let out = match super::command(&mut h, stx)? {
            Ok(out) => out,
            Err(e) => return Some(self.syntax_error(e)),
        };
        Some(self.apply_out(out))
    }

    /// A syntax command's error, at its syntax.
    pub(crate) fn syntax_error<T>(&mut self, e: super::Error) -> crate::meta::R<T> {
        match &e.at {
            Some(at) => self.with_ref(at, |_| Err(crate::meta::Ex::error(e.message))),
            None => Err(crate::meta::Ex::error(e.message)),
        }
    }

    /// The attribute instance `$kind $attr $arg`.
    fn attr_instance(&mut self, attr: &str, arg: crate::name::Name, kind: Kind) -> crate::syntax::Syntax {
        use crate::syntax::Syntax;
        let mut n = |s: &str| self.m.st().names.of(s);
        let null = n("null");
        let modifier = match kind {
            Kind::Global => Vec::new(),
            Kind::Scoped(_) => vec![Syntax::node(n("Lean.Parser.Term.scoped"), vec![Syntax::atom("scoped")])],
            Kind::Local => vec![Syntax::node(n("Lean.Parser.Term.local"), vec![Syntax::atom("local")])],
        };
        let attr_kind = Syntax::node(n("Lean.Parser.Term.attrKind"), vec![Syntax::node(null, modifier)]);
        let simple = Syntax::node(n("Lean.Parser.Attr.simple"), vec![Syntax::ident(n(attr)), Syntax::node(null, vec![Syntax::ident(arg)])]);
        Syntax::node(n("Lean.Parser.Term.attrInstance"), vec![attr_kind, simple])
    }

    fn apply_out(&mut self, out: Out) -> crate::meta::R<()> {
        // `elabDeclareSyntaxCat` registers the category (`registerParserCategory`) before it elaborates anything.
        let (categories, entries): (Vec<_>, Vec<_>) =
            out.parser.iter().cloned().partition(|(e, _)| matches!(e, crate::parse::state::Entry::Category { .. }));
        self.lean_meta_parser_entries(&categories)?;
        // Parser declaration attributes may inspect whether the declaration already exists.
        let mut after_attrs = Vec::new();
        for (decl, attrs) in out.attrs {
            let attrs = self.command_syntax(&attrs)?;
            let insts = self.elab_decl_attrs(&attrs)?;
            let deprecated = insts.iter().any(|a| self.attr_named(a, "deprecated"));
            for inst in insts {
                let attr = self.attr_inst_name(&inst);
                let name = self.m.st().names.str(Name::ANON, &attr);
                if self.lean_attr_time(name) == crate::elab::lean_meta::AttrTime::BeforeElaboration {
                    let before = self.aux_decls.len();
                    self.with_deprecation_context(deprecated, |me| me.with_aux_name_base(decl, |me| me.apply_attr(decl, &inst)))?;
                    self.commit_aux_since(before)?;
                } else {
                    after_attrs.push((decl, inst, deprecated));
                }
            }
        }
        // `addPreDefinitions`' `Elab.definition.body` for the definitions of the commands this one expands to.
        if self.m.opts().trace_definition_body {
            let lctx = self.m.lctx();
            self.m.set_lctx(crate::meta::Ctx(0));
            let traced = out.metas.iter().try_for_each(|name| {
                let Some((c, _)) = out.consts.iter().find(|(c, _)| c.name == *name) else { return Ok(()) };
                let crate::env::Kind::Def { value, .. } = c.kind else { return Ok(()) };
                use crate::elab::lean_meta::traces::Part;
                self.capture_trace("Elab.definition.body", &[
                    Part::Name(c.name), Part::Text(" : "), Part::Expr(c.ty), Part::Text(" :=\n"), Part::Expr(value),
                ])
            });
            self.m.set_lctx(lctx);
            traced?;
        }
        let mut kernel_replacements: rustc_hash::FxHashMap<_, _> =
            out.kernel_replacements.into_iter().map(|r| (r.axiom.name, r)).collect();
        for (c, export) in out.consts {
            let name = c.name;
            if let Some(recovery) = kernel_replacements.remove(&name) {
                self.publish_decl(c, export, Some(recovery.axiom), out.check_limits.get(&name).copied())?;
                if let Some(info) = recovery.preliminary {
                    self.retain_preliminary_decl(name, info, export)?;
                }
            } else {
                self.install_const(c.clone(), export)?;
                self.effects.consts.push(c);
                // `addDecl`'s `registerNamePrefixes`.
                self.apply_aux_limit(name, out.check_limits.get(&name).copied());
                self.register_name_prefixes(name)?;
            }
        }
        // Each compiled as its `meta def` command is elaborated.
        let parsers: Vec<Name> = out.parser.iter().filter_map(|(e, _)| match e {
            crate::parse::state::Entry::Parser { decl, .. } => Some(*decl),
            _ => None,
        }).collect();
        let mut ranges = out.ranges;
        for name in out.metas {
            self.mark_meta(name);
            if !out.groups.iter().any(|g| g.members.iter().any(|(m, _)| *m == name)) {
                // A lifted let-rec group queues its own pre-definitions.
                self.fork_command_aux_names(1);
                self.with_command_aux_names(|me| me.compile_later(&[name]));
            }
            let r = &self.syntax_ranges;
            let declaration_range = match &r.category {
                Some((decl, range, selection)) if *decl == name => Some((range.clone(), selection.clone())),
                _ if parsers.contains(&name) => r.parser.clone(),
                _ => r.other.clone(),
            };
            if let Some((range, selection)) = declaration_range {
                ranges.push((name, range, selection));
            }
        }
        let previous = std::mem::replace(&mut self.decl_attrs, true);
        let publication = out.groups.into_iter().try_for_each(|group| {
            self.apply_predef_group_attrs(&group, |me, name, attrs| me.apply_decl_attrs_at(name, attrs, false))?;
            self.finish_predef_realizations(&group.realizations)?;
            for (name, attrs) in &group.members {
                self.apply_decl_attrs_at(*name, attrs, true)?;
            }
            Ok(())
        });
        self.decl_attrs = previous;
        publication?;
        // `declareSyntaxCatQuotParser` elaborates the category's quotation parser, compiled and registered, before the
        // category's definition, which `addPreDefDocs` documents once it is compiled.
        let registered = !categories.is_empty();
        if registered {
            self.compile_queued(self.compile_queue.len())?;
            self.lean_meta_parser_entries(&entries)?;
        }
        // The doc comments, as the elaboration of the definitions the command expands to adds them.
        // Compile before Verso docstrings (`addAndCompileNonRec` compiles before `addPreDefDocs`).
        let docs: Vec<(Name, Syntax)> = out.docs.into_iter().map(|(decl, doc)| Ok((decl, self.command_syntax(&doc)?))).collect::<crate::meta::R<_>>()?;
        let verso = self.m.n("Lean.Parser.Command.versoCommentBody");
        if !registered && docs.iter().any(|(_, doc)| doc.arg(1).kind() == verso) {
            let saved_aux = (self.aux_name_base, self.aux_name_idx, self.aux_name_parents.clone(), self.command_aux_name_idx);
            let r = self.compile_queued(self.compile_queue.len());
            (self.aux_name_base, self.aux_name_idx, self.aux_name_parents, self.command_aux_name_idx) = saved_aux;
            r?;
        }
        for (decl, doc) in docs {
            // A syntax declaration's comment documents no parameters.
            let binders = Syntax::node(self.k.null, Vec::new());
            self.add_doc_comment(decl, doc, binders)?;
        }
        // The declarations' other attributes after type checking, before the parser attributes (applied after
        // compilation) register the parsers and their kinds.
        for (decl, inst, deprecated) in after_attrs {
            self.with_deprecation_context(deprecated, |me| me.with_aux_name_base(decl, |me| {
                if me.attr_after_compilation(&inst) {
                    me.defer_attribute(decl, &inst);
                    Ok(())
                } else {
                    me.apply_attr(decl, &inst)
                }
            }))?;
        }
        // Otherwise Lean's parser extension takes up a parser and the node kinds it adds once the parser's
        // declaration is compiled: the parser attribute applies after compilation, and adds them.
        if !registered && !entries.is_empty() {
            self.after_compile.push(crate::elab::AfterCompilation::ParserEntries(entries));
        }
        for (e, k) in out.parser {
            if matches!(e, crate::parse::state::Entry::Kind(_)) {
                continue;
            }
            let layer = self.m.local_entry_layer();
            self.effects.parser.push(ParserEffect::Register(e, k, layer));
        }
        // The generated parser definition publishes its range after the parser attribute.
        let mut other_ranges = Vec::new();
        for (name, range, selection) in ranges {
            if parsers.contains(&name) {
                self.after_compile.push(crate::elab::AfterCompilation::DeclarationRange(name, range, selection));
            } else {
                other_ranges.push((name, range, selection));
            }
        }
        // `@[macro k] decl`; a local one is not in the module's records.
        for (kind, m) in out.native_macros {
            self.add_native_macro(kind, m);
        }
        for (k, decl, kind) in out.macros {
            // Lean's `[macro k]` entry, which Lean code and the importers' macro expansion read, once `decl` is compiled.
            let inst = self.attr_instance("macro", k, kind);
            let deprecated = self.syntax_is_deprecated(k)?;
            self.with_deprecation_context(deprecated, |me| me.defer_attribute(decl, &inst));
            let scope = match kind {
                Kind::Global => None,
                Kind::Scoped(ns) => Some(ns),
                Kind::Local => continue,
            };
            let rec = crate::record::Record::Macro { name: k, decl, scope };
            self.m.add_entry(&rec);
            self.effects.entries.push(rec);
        }
        // `@[app_unexpander c] decl`, Lean's entry the pretty printer reads, once `decl` is compiled.
        // Lean 4.37 `elabNotation`: `delabDecl` (including its `@[app_unexpander]` attribute) runs under `withoutCheckDeprecated`.
        self.with_deprecation_context(true, |me| {
            for (c, decl, kind) in out.unexpanders {
                let inst = me.attr_instance("app_unexpander", c, kind);
                me.defer_attribute(decl, &inst);
            }
        });
        for (name, range, selection) in other_ranges {
            self.after_compile.push(crate::elab::AfterCompilation::DeclarationRange(name, range, selection));
        }
        if !out.deprecated_syntaxes.is_empty() && crate::elab::lean_meta::in_file_build() {
            let null = self.k.null;
            for (kind, text, since) in out.deprecated_syntaxes {
                let opt_str = |s: Option<Stx>| match s {
                    Some(stx) => Syntax::node(null, vec![stx.to_syntax()]),
                    None => Syntax::node(null, Vec::new()),
                };
                let args = Syntax::node(null, vec![Syntax::ident(kind), opt_str(text), opt_str(since)]);
                self.lean_builtin_command("Leap.addDeprecatedSyntaxCommand", "deprecatedSyntax", false, &Stx::of_syntax(&args))?;
            }
            self.forget_deprecated_syntax();
        }
        // What the command made stays, after the errors Lean logs, each at its syntax.
        for e in out.errors {
            let at = e.at.unwrap_or_else(|| self.get_ref().clone());
            self.log_at(&at, crate::elab::log::Severity::Error, e.message)?;
        }
        Ok(())
    }

    /// A native macro the module declared (`native_macro`), in force as `kind` says.
    fn add_native_macro(&mut self, kind: Kind, m: super::native_macro::NativeMacro) {
        let command = &mut *self.command;
        command.macro_seq += 1;
        let m = std::sync::Arc::new(m);
        match kind {
            Kind::Local => command.scope.local_macros.push((command.macro_seq, m), self.m.local_entry_layer()),
            Kind::Scoped(ns) => command.module_macros.push((command.macro_seq, Some(ns), m), self.m.local_entry_layer()),
            Kind::Global => command.module_macros.push((command.macro_seq, None, m), self.m.local_entry_layer()),
        }
    }

    pub(in crate::elab) fn module_macros_for(&self, k: Name) -> Vec<std::sync::Arc<super::native_macro::NativeMacro>> {
        let mut ms: Vec<_> = self.command.scope.local_macros.iter().filter(|(_, m)| m.kind == k).cloned().collect();
        let active = &self.command.scope.active;
        ms.extend(self.command.module_macros.iter().filter(|(_, ns, m)| m.kind == k && ns.is_none_or(|ns| active.contains(&ns))).map(|(s, _, m)| (*s, m.clone())));
        ms.sort_by_key(|(seq, _)| std::cmp::Reverse(*seq));
        ms.into_iter().map(|(_, m)| m).collect()
    }

    pub(in crate::elab) fn expand_module_macro(&mut self, m: &super::native_macro::NativeMacro, stx: &crate::syntax::Syntax) -> Option<crate::syntax::Syntax> {
        let scope = self.fresh_macro_scope();
        self.expand_module_macro_at(m, stx, scope)
    }

    pub(in crate::elab) fn expand_module_macro_at(&mut self, m: &super::native_macro::NativeMacro, stx: &crate::syntax::Syntax, scope: u64) -> Option<crate::syntax::Syntax> {
        for (p, t) in &m.alts {
            let mut binds = Vec::new();
            if super::native_macro::matches(&mut self.m.st().names, p, stx, &mut binds) {
                return Some(super::native_macro::instantiate(t, &binds, stx.synth_info(), &mut |n| self.add_scope(n, scope)));
            }
        }
        None
    }

    /// Expand the first applicable local or module macro in registration order.
    pub(in crate::elab) fn module_macro_expand(&mut self, stx: &crate::syntax::Syntax) -> Option<crate::syntax::Syntax> {
        self.module_macros_for(stx.kind()).into_iter().find_map(|m| self.expand_module_macro(&m, stx))
    }
}
