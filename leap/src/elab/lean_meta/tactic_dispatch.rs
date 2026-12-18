//! Lean.Elab.Tactic.Basic's ordered macro and tactic handler search.
#![forbid(unsafe_code)]
use super::*;
use crate::elab::syntax_cmds::native_macro::NativeMacro;
use crate::meta::Ex;
use std::rc::Rc;

enum Handler {
    Module(Rc<NativeMacro>),
    Macro(u32, bool),
    /// A tactic elaborator: its function, whether Lean's own, whether builtin.
    Tactic(u32, bool, bool),
}

struct TacticFailure<S> {
    exception: Ex,
    branch: crate::elab::app::ElabBranch<S>,
    goals: Goals,
    lctx: crate::meta::Ctx,
    trees: Vec<crate::elab::info_tree::Tree>,
    holes: crate::elab::info_tree::InfoAssignment,
}

impl<C: Core> Meta<C> {
    fn no_fallback(&mut self, decl: Name) -> R<bool> {
        let rt = &mut self.rt;
        let module = rt.elab().module;
        let env = env::environment(rt, module).map_err(|Trap(t)| Ex::error(t))?;
        let attr = lean_rt::calls::no_fallback_attr(rt).map_err(|Trap(t)| Ex::error(t))?;
        let decl = syntax::lean_name_owned(&mut rt.host, decl);
        lean_rt::calls::has_tag(rt, attr.borrow(), env.into_obj(), decl).map_err(|Trap(t)| Ex::error(t))
    }

    fn tactic_handler(&mut self, kind: &str, f: u32, core: bool, stx: &Stx, goals: &mut Goals) -> R<Option<R<()>>> {
        let core_state = self.rt.host.core_state();
        if let Some(s) = &core_state { frame::take_macro_scope(s.borrow()).map_err(|Trap(s)| Ex::error(s))?; }
        let caller = self.rt.host.sync.suspend();
        let tactic = syntax::to_lean_owned(&mut self.rt.host, stx);
        let reference = if stx.head_pos().is_some() {
            tactic.clone()
        } else {
            let reference = self.rt.elab().reference.clone();
            syntax::to_lean_owned(&mut self.rt.host, &reference)
        };
        let el = self.rt.elab();
        let floor = el.m.level_floor();
        let (lctx, transparency, depth) = (el.m.lctx(), el.m.transparency(), el.m.mctx_depth());
        let result = self.core_run(core, kind, |m| m.run_tactic(f, tactic, reference, goals));
        self.rt.host.sync.resume(caller);
        let el = self.rt.elab();
        el.m.set_mctx_depth(depth);
        el.m.set_level_floor(floor);
        el.m.set_transparency(transparency);
        el.m.set_lctx(lctx);
        if let Some(s) = &core_state { frame::give_macro_scope(&mut self.rt, s.borrow()).map_err(crate::meta::Ex::trap)?; }
        Ok(result?.map(|out| {
            *goals = out.goals;
            out.result
        }))
    }
}

impl<C: Core> Meta<C> {
    /// Lean's tactic handler search for `stx` (`evalTactic`'s `expandEval`): the macros, then the tactic elaborators
    /// of its kind, each tried in order on the elaborator the layer works for.
    pub(super) fn lean_meta_tactic_go(&mut self, kind: &str, stx: &Stx, goals: &mut Goals) -> Option<R<()>> {
        let key = NameRef(syntax::lean_name_ref(&mut self.rt.host, stx.kind()));
        let locals = self.rt.elab().module_macros_for(stx.kind());
        let mut entries = Vec::new();
        let table = std::mem::take(&mut self.rt.host.macros);
        for f in self.applicable(Table::Macros, &table, key) {
            let name = self.decl_name(f);
            let h = match locals.iter().find(|m| m.decl == name) {
                Some(m) => Handler::Module(m.clone()),
                None => Handler::Macro(f, self.is_core(&table, key, f)),
            };
            entries.push((name, h));
        }
        self.rt.host.macros = table;
        // A freshly elaborated macro can run natively before its compiled function enters the runtime.
        let mut local_entries: Vec<_> = locals.into_iter().filter(|m| !entries.iter().any(|(n, _)| *n == m.decl))
            .map(|m| (m.decl, Handler::Module(m))).collect();
        local_entries.append(&mut entries);
        let table = std::mem::take(&mut self.rt.host.tactics);
        for f in self.applicable(Table::Tactics, &table, key) {
            let name = self.decl_name(f);
            let builtin = table.get(&key).into_iter().flatten().any(|e| e.0 == f && e.2 == usize::MAX);
            local_entries.push((name, Handler::Tactic(f, self.is_core(&table, key, f), builtin)));
        }
        self.rt.host.tactics = table;
        if local_entries.is_empty() { return None; }
        Some(self.eval_handlers(kind, stx, goals, local_entries))
    }

    fn eval_handlers(&mut self, kind: &str, stx: &Stx, goals: &mut Goals, entries: Vec<(Name, Handler)>) -> R<()> {
        let el = self.rt.elab();
        let base = el.save_elab();
        let base_goals = goals.clone();
        let base_lctx = el.m.lctx();
        let tree_start = el.info.trees.len();
        let holes = el.info.assignment.clone();
        let mut last = None;
        let mut entries = entries.into_iter().peekable();
        while let Some((decl, h)) = entries.next() {
            // The tactic's node names no handler an attempt before this one made its elaborator.
            self.rt.elab().info.tactic_elaborator = None;
            let result = self.run_entry(kind, decl, h, stx, goals)?;
            match result {
                Some(Ok(())) => return Ok(()),
                Some(Err(ex)) if ex.is_error() || ex.is_abort_tactic() => {
                    if entries.peek().is_none() || self.no_fallback(decl)? { return Err(ex); }
                    // Only the most recent real failure can be selected by throwExs.
                    let el = self.rt.elab();
                    last = Some(TacticFailure {
                        exception: ex,
                        branch: el.elab_branch(&base),
                        goals: goals.clone(),
                        lctx: el.m.lctx(),
                        trees: el.info.trees.split_off(tree_start),
                        holes: el.info.assignment.clone(),
                    });
                }
                Some(Err(ex)) => return Err(ex),
                None => {}
            }
            let el = self.rt.elab();
            el.restore_elab(&base);
            goals.clone_from(&base_goals);
            el.m.set_lctx(base_lctx);
            el.info.trees.truncate(tree_start);
            el.info.assignment = holes.clone();
        }
        if let Some(failed) = last {
            let el = self.rt.elab();
            el.goto_elab(&base, &failed.branch);
            *goals = failed.goals;
            el.m.set_lctx(failed.lctx);
            el.info.trees.extend(failed.trees);
            el.info.assignment = failed.holes;
            return Err(failed.exception);
        }
        // `throwExs`' `throwNotAccepted m!"Unexpected syntax{indentD stx}"`.
        use crate::meta::msg_data::MsgData;
        self.rt.elab().with_ref(stx, |el| el.throw_msg(crate::md!["Unexpected syntax", MsgData::Nest(2, Box::new(crate::md![MsgData::Line, MsgData::Syntax(stx.clone())]))]))
    }

    /// A declined handler leaves no failure for throwExs. Runtime faults in the bridge
    /// escape the search independently of ordinary errors from Lean handlers.
    fn run_entry(&mut self, kind: &str, decl: Name, h: Handler, stx: &Stx, goals: &mut Goals) -> R<Option<R<()>>> {
        let scope = self.rt.elab().command_scope;
        let expansion = match h {
            Handler::Tactic(f, core, builtin) => {
                let r = self.tactic_handler(kind, f, core, stx, goals)?;
                // `expandEval` records a tactic elaborator that is not builtin once it succeeded.
                if !builtin && matches!(r, Some(Ok(()))) {
                    self.rt.elab().record_extra_mod_use_from_decl(decl, true)?;
                }
                return Ok(r);
            }
            Handler::Module(m) => Ok(self.rt.elab().expand_module_macro_at(&m, stx, scope)),
            Handler::Macro(f, core) => match self.rt.elab().native_macro(decl) {
                Some(native) => native(self.rt.elab(), stx),
                None => {
                    let input = syntax::to_lean_owned(&mut self.rt.host, stx);
                    let scope = crate::elab::hygiene::QuotationScope::Current(scope);
                    match self.core_run(core, kind, |m| m.expand_one_in(f, input, scope)) {
                        Ok(out) => out.map(|out| syntax::of_lean(&mut self.rt.host, out.borrow().erase())
                            .map_err(|Trap(message)| crate::meta::Ex::error(message))).transpose(),
                        Err(e) if e.is_trap() => return Err(e.into_ex()),
                        Err(e) => Err(e.into_ex()),
                    }
                }
            }
        };
        Ok(match expansion {
            Ok(Some(s)) => {
                // `expandEval` records the macro once it expanded, before running the expansion, which it runs within
                // the tactic's own node, naming the macro its elaborator.
                self.rt.elab().record_extra_mod_use_from_decl(decl, true)?;
                let el = self.rt.elab();
                if el.info.enabled { el.info.tactic_elaborator = Some(decl); }
                Some(el.eval_tactic(&s, goals))
            }
            Ok(None) => None,
            Err(e) => Some(Err(e)),
        })
    }
}

impl<C: Core> Elab<C> {
    /// Query the active layer of the scoped reflexivity extension, including local entries.
    pub(in crate::elab) fn matching_refl_lemmas(&mut self, rel: crate::expr::Expr) -> R<Vec<Name>> {
        let (reference, lctx) = (self.get_ref().clone(), self.m.lctx());
        let Some(mut meta) = Meta::enter(self) else {
            // Standalone native elaboration gets the imported entries from its metadata.
            let mut trie = crate::meta::discr::Trie::new();
            for (i, (_, keys, _)) in self.m.info().refl_lemmas.iter().enumerate() {
                trie.insert(keys, i as u32);
            }
            let mut hits = self.m.dt_get_match(&trie, rel)?;
            let info = self.m.info();
            info.entry_rank.sort(&mut hits, |&i| info.refl_lemmas[i as usize].2);
            return Ok(hits.into_iter().map(|i| self.m.info().refl_lemmas[i as usize].0).collect());
        };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &[rel], |rt, spec| {
            let expr = handles::term(&mut rt.host, rel);
            lean_rt::calls::matching_refl_lemmas(rt, spec, expr, lean_rt::typed::Erased)
        }).map(|out| out.borrow().iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect());
        drop(meta);
        result
    }

    /// Lean's `findDeprecatedArg? env decl arg`'s new parameter: `None` when `arg` is no deprecated parameter of
    /// `decl`, `Some(None)` when it was removed. Each declaration's entries are read once per module (and again after
    /// its `[deprecated_arg]` attribute); without the meta layer no parameter is deprecated.
    pub(in crate::elab) fn deprecated_arg_of(&mut self, decl: Name, arg: Name) -> R<Option<Option<Name>>> {
        Ok(self.deprecated_args_of(decl)?.iter().find(|(old, _)| *old == arg).map(|&(_, new)| new))
    }

    /// `decl`'s `[deprecated_arg]` entries (`deprecatedArgExt`): each deprecated parameter and its new parameter, read
    /// once per module (and again after its `[deprecated_arg]` attribute).
    pub(in crate::elab) fn deprecated_args_of(&mut self, decl: Name) -> R<Vec<(Name, Option<Name>)>> {
        let (reference, lctx) = (self.get_ref().clone(), self.m.lctx());
        let Some(mut meta) = Meta::enter(self) else { return Ok(Vec::new()) };
        if let Some(entries) = meta.rt.host.deprecated_args.get(&decl) {
            return Ok(entries.clone());
        }
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
            let d = syntax::lean_name_owned(&mut rt.host, decl);
            lean_rt::calls::deprecated_args_of(rt, spec, d, lean_rt::typed::Erased)
        }).map(|out| out.borrow().iter().map(|pair| {
            let new = pair.snd().get().map(|n| syntax::native_name_ref(&mut rt.host, n));
            (syntax::native_name_ref(&mut rt.host, pair.fst()), new)
        }).collect::<Vec<_>>());
        let entries = result?;
        meta.rt.host.deprecated_args.insert(decl, entries.clone());
        Ok(entries)
    }

    /// `deprecatedSyntaxExt`'s entry for syntax kind `kind`: `None` when `kind` is not deprecated, else its deprecation
    /// text; without the meta layer no syntax is deprecated.
    pub(in crate::elab) fn deprecated_syntax_of(&mut self, kind: Name) -> R<Option<Option<Rc<str>>>> {
        if self.deprecated_syntax.is_none() {
            let entries = self.deprecated_syntax_entries()?;
            self.deprecated_syntax = Some(entries);
        }
        Ok(self.deprecated_syntax.as_ref().and_then(|m| m.get(&kind)).cloned())
    }

    fn deprecated_syntax_entries(&mut self) -> R<rustc_hash::FxHashMap<Name, Option<Rc<str>>>> {
        let (reference, lctx) = (self.get_ref().clone(), self.m.lctx());
        let Some(mut meta) = Meta::enter(self) else { return Ok(Default::default()) };
        let rt = &mut meta.rt;
        let out = messages::run_frame(rt, &reference, lctx, &[], |rt, spec| lean_rt::calls::deprecated_syntax_entries(rt, spec, lean_rt::typed::Erased))?;
        Ok(out.borrow().iter().map(|pair| {
            let text = pair.snd().get().map(|t| Rc::from(t.as_str()));
            (syntax::native_name_ref(&mut rt.host, pair.fst()), text)
        }).collect())
    }

    /// The module's `deprecated_syntax` entries change.
    pub(in crate::elab) fn forget_deprecated_syntax(&mut self) {
        self.deprecated_syntax = None;
    }

    /// `decl`'s `[deprecated_arg]` entries change.
    pub(in crate::elab) fn forget_deprecated_args(&mut self, decl: Name) {
        if let Some(mut meta) = Meta::enter(self) {
            meta.rt.host.deprecated_args.remove(&decl);
        }
    }

    pub(in crate::elab) fn lean_builtin_tactic(&mut self, decl: &str, goals: &mut Goals) -> R<()> {
        let Some(mut meta) = Meta::enter(self) else { return err(format!("{decl} needs the meta layer")) };
        let Some(f) = meta.rt.find_str(decl) else { return err(format!("meta layer: no IR for {decl}")) };
        let result = meta.tactic_handler(decl, f, true, &Stx::missing(), goals);
        drop(meta);
        result?.unwrap_or_else(|| err(format!("unsupported syntax {decl}")))
    }
}
