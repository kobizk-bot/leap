//! Lean's `warnIfUsesSorry` (`AddDecl.lean`), which `addDecl` runs on the declaration it adds: with `warn.sorry` and
//! no error logged yet, a declaration that mentions `sorryAx` gets the warning "declaration uses `s`", tagged
//! `hasSorry`, for its first synthetic `sorry`, else its first one, in `Declaration.forEachSorryM`'s order.
use super::Elab;
use crate::core::Core;
use crate::env::{Const, Kind};
use crate::expr::{BI, E, Expr};
use crate::meta::msg_data::MsgData;
use crate::meta::{Ctx, R};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `addDecl`'s `warnIfUsesSorry` at `reference` for the declaration of the constants `consts`.
    pub(crate) fn warn_if_uses_sorry(&mut self, reference: &Syntax, consts: &[&Const]) -> R<()> {
        self.warn_if_declaration_uses_sorry(reference, consts, false)
    }

    /// `warn_if_uses_sorry` for the constant `c` a `realizeConst` adds at the current reference: the realization
    /// starts a message log of its own (`realizeAndReport`), so the messages logged before it do not count.
    pub(crate) fn warn_if_realization_uses_sorry(&mut self, c: &Const) -> R<()> {
        let reference = self.get_ref().clone();
        self.warn_if_declaration_uses_sorry(&reference, &[c], true)
    }

    fn warn_if_declaration_uses_sorry(&mut self, reference: &Syntax, consts: &[&Const], realized: bool) -> R<()> {
        if !self.m.opts().warn_sorry || (!realized && self.has_errors()?) {
            return Ok(());
        }
        let exprs: Vec<Expr> = consts.iter().flat_map(|c| std::iter::once(c.ty).chain(self.m.const_value(c))).collect();
        if !exprs.iter().any(|&e| self.has_sorry(e)) {
            return Ok(());
        }
        // A realization reports its messages as a snapshot task (`realizeValue`'s `logSnapshotTask`), and so does an
        // `addDecl` of a theorem, definition, opaque or axiom under `Elab.async` (`addDeclCore`'s): its log is the
        // command's as it stands now, and its messages come after the command's own (`elab_command` reports them).
        let async_decl = consts.len() == 1 && matches!(consts[0].kind, Kind::Thm { .. } | Kind::Def { .. } | Kind::Opaque { .. } | Kind::Axiom);
        if realized || (async_decl && self.m.opts().elab_async) {
            return self.in_task_log(|me| me.log_uses_sorry(reference, exprs));
        }
        self.log_uses_sorry(reference, exprs)
    }

    /// `f` logging into the message log of a snapshot task the command started, which `report_task_logs` reports
    /// after the command's own messages; outside a command, into the log itself. The snapshot tasks `f` starts are the
    /// task's own, reported after its messages, and those Lean code started before it come before it. The traces `f`
    /// records are the task's too: they become messages at its end, after its others (`wrapAsyncAsSnapshot`'s
    /// `addTraceAsMessages`).
    pub(crate) fn in_task_log<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.in_task_log_of(None, f)
    }

    /// [`Self::in_task_log`] for the proof task of the asynchronous theorem `decl`, whose kernel check its log keeps
    /// after its messages.
    pub(crate) fn in_decl_task_log<T>(&mut self, decl: crate::name::Name, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.in_task_log_of(Some(decl), f)
    }

    fn in_task_log_of<T>(&mut self, decl: Option<crate::name::Name>, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.commands_running == 0 {
            return f(self);
        }
        self.retain_meta_traces()?;
        let mut outer = self.messages.clone();
        let lean_caller = self.isolate_task_messages()?;
        if !lean_caller && let Some(tasks) = outer.snapshot_tasks.take() {
            let mut log = super::log::MessageLog::default();
            log.snapshot_tasks = Some(tasks);
            self.task_logs.push(log);
        }
        let outer_traces = std::mem::take(&mut self.traces);
        let slot = (!lean_caller).then(|| {
            let slot = self.task_logs.len();
            self.task_logs.push(super::log::MessageLog::default());
            slot
        });
        let output = self.start_output(self.get_ref().head_pos().unwrap_or(0));
        let r = f(self);
        let flushed = self.retain_meta_traces().and_then(|()| {
            let reference = self.get_ref().clone();
            let traces = std::mem::take(&mut self.traces);
            self.flush_traces(&reference, traces)
        });
        self.traces = outer_traces;
        let printed = self.finish_output(output);
        let r = r.and_then(|v| flushed.and(printed).map(|()| v));
        let task = std::mem::replace(&mut self.messages, outer);
        if lean_caller {
            self.append_native_snapshot_task(task)?;
        } else {
            self.task_logs[slot.expect("reserved task log slot")] = task;
            if let Some(decl) = decl {
                self.note_decl_kernel(decl);
            }
        }
        r
    }

    /// Whether the file command's linters run in place (`runLintersAsync` without `Elab.async` in the command's scope,
    /// whatever a `set_option … in` it ran left in the options), before its snapshot tasks are done: its task logs
    /// are reported after them.
    pub(crate) fn lints_in_place(&self) -> bool {
        self.scope_option("Elab.async").as_deref() == Some("false")
    }

    /// The logs of the snapshot tasks the command started since `start` of `task_logs`, after the command's own
    /// messages (`#guard_msgs`'s and the frontend's reporting order): each one's messages, then the snapshot tasks Lean
    /// code started in it.
    pub(crate) fn report_task_logs(&mut self, start: usize) -> R<()> {
        self.report_task_logs_with(start, Vec::new(), &mut Vec::new())
    }

    /// [`Self::report_task_logs`] with the kernel's refusals of the command's asynchronous declarations, each placed
    /// at its `addDecl` task's position in snapshot preorder (`decl_kernel`), and any unplaced refusals after them all.
    pub(crate) fn report_task_logs_with(&mut self, start: usize, mut refusals: Vec<crate::kernel::worker::Refusal>, consts: &mut Vec<crate::env::Const>) -> R<()> {
        let mut placed: Vec<(usize, u64, crate::kernel::worker::Refusal)> = Vec::new();
        for r in std::mem::take(&mut refusals) {
            let name = r.name(self.m.st());
            match self.declared_after_tasks(name) {
                Some((at, seq)) if at >= start => placed.push((at - start, seq, r)),
                _ => refusals.push(r),
            }
        }
        placed.sort_by_key(|&(at, seq, _)| (at, seq));
        let mut placed = placed.into_iter().peekable();
        for (i, mut log) in self.task_logs.split_off(start).into_iter().enumerate() {
            let mut due = Vec::new();
            while placed.peek().is_some_and(|&(at, _, _)| at <= i) {
                due.push(placed.next().unwrap().2);
            }
            if !due.is_empty() {
                self.report_kernel_refusals_in_command(due, consts)?;
            }
            let tasks = log.snapshot_tasks.take();
            self.append_task_messages(log)?;
            if let Some(tasks) = tasks {
                self.report_snapshot_tasks(tasks).map_err(crate::meta::Ex::error)?;
            }
        }
        refusals.splice(0..0, placed.map(|(_, _, r)| r));
        if !refusals.is_empty() {
            self.report_kernel_refusals_in_command(refusals, consts)?;
        }
        Ok(())
    }

    /// The warning for the first synthetic sorry of `exprs`, else their first one.
    fn log_uses_sorry(&mut self, reference: &Syntax, exprs: Vec<Expr>) -> R<()> {
        // `Declaration.forEachSorryM`, each sorry with the local context it was found in.
        let saved = self.m.lctx();
        let mut found: Vec<(Expr, Ctx, bool)> = Vec::new();
        let mut visited = rustc_hash::FxHashSet::default();
        for e in exprs {
            self.collect_sorries(e, &mut visited, &mut found);
            self.m.set_lctx(saved);
        }
        // Prefer a synthetic sorry: it stands for an error the user should look at first.
        let Some(&(s, lctx, _)) = found.iter().find(|f| f.2).or(found.first()) else { return Ok(()) };
        let has_sorry = self.m.n("hasSorry");
        self.m.set_lctx(lctx);
        let msg = self.msg(MsgData::Tagged(has_sorry, Box::new(crate::md!["declaration uses `", s, "`"])));
        self.m.set_lctx(saved);
        self.log_at(reference, super::log::Severity::Warning, msg)
    }

    /// `Meta.forEachSorryM` (`forEachExpr'`): the sorries of `e` in visiting order, binder types before the bodies
    /// under a local for each binder, a function before its argument; a sorry's own arguments are not visited.
    fn collect_sorries(&mut self, e: Expr, visited: &mut rustc_hash::FxHashSet<Expr>, found: &mut Vec<(Expr, Ctx, bool)>) {
        if !visited.insert(e) {
            return;
        }
        if let Some(s) = self.get_sorry(e) {
            let synthetic = self.is_synthetic_sorry(s);
            found.push((s, self.m.lctx(), synthetic));
            return;
        }
        match self.m.st_ref().get(e) {
            E::Lam(n, bi, d, b) | E::Pi(n, bi, d, b) => {
                self.collect_sorries(d, visited, found);
                let x = self.m.push_local(n, d, None, bi, false);
                let b = self.m.st().instantiate1(b, x);
                self.collect_sorries(b, visited, found);
            }
            E::Let(n, d, v, b, nondep) => {
                self.collect_sorries(d, visited, found);
                self.collect_sorries(v, visited, found);
                let x = self.m.push_local(n, d, Some(v), BI::Default, nondep);
                let b = self.m.st().instantiate1(b, x);
                self.collect_sorries(b, visited, found);
            }
            E::App(f, a) => {
                self.collect_sorries(f, visited, found);
                self.collect_sorries(a, visited, found);
            }
            E::MData(_, b) | E::Proj(_, _, b) => self.collect_sorries(b, visited, found),
            _ => {}
        }
    }

    /// Lean's `Expr.getSorry?`: a `sorryAx` application without the arguments it stands for as a function (beyond
    /// a labeled sorry's three, any other's two).
    fn get_sorry(&mut self, e: Expr) -> Option<Expr> {
        let sorry = self.m.k().sorry_ax;
        let (f, args) = self.m.st_ref().app_args(e);
        if !self.m.st_ref().is_const_of(f, sorry) {
            return None;
        }
        let keep = if self.is_labeled_sorry(&args) { 3 } else { 2 }.min(args.len());
        Some(self.m.st().apps(f, &args[..keep]))
    }

    /// Lean's `Expr.isSyntheticSorry`: `sorryAx _ true …`.
    fn is_synthetic_sorry(&self, s: Expr) -> bool {
        let st = self.m.st_ref();
        let (_, args) = st.app_args(s);
        args.len() >= 2 && st.is_const_of(args[1], self.m.k().bool_true)
    }

    /// Lean's `isLabeledSorry?` on `sorryAx`'s arguments: its third a `SorryLabelView` label, as a `Name` literal or
    /// under `Function.const Unit Name ()`.
    fn is_labeled_sorry(&mut self, args: &[Expr]) -> bool {
        let Some(&arg) = args.get(2) else { return false };
        if let Some(tag) = self.name_literal(arg) {
            return self.is_sorry_label(tag);
        }
        let (f, xs) = self.m.st_ref().app_args(arg);
        let (function_const, unit) = (self.m.n("Function.const"), self.m.n("Unit.unit"));
        if !self.m.st_ref().is_const_of(f, function_const) || xs.len() != 4 || !self.m.st_ref().is_const_of(xs[2], unit) {
            return false;
        }
        self.name_literal(xs[3]).is_some_and(|tag| self.is_sorry_label(tag))
    }

    /// Lean's `SorryLabelView.decode?` succeeds: a macro-scoped `module.line.col.endLine.endCol.utf16.endUtf16._sorry`.
    fn is_sorry_label(&self, tag: Name) -> bool {
        let names = &self.m.st_ref().names;
        if !names.has_macro_scopes(tag) {
            return false;
        }
        let erased = names.erase_macro_scopes(tag);
        if names.last_str(erased) != Some("_sorry") {
            return false;
        }
        let parts = names.parts(names.prefix(erased));
        parts.len() >= 7 && parts[parts.len() - 6..].iter().all(|p| matches!(p, crate::name::Part::Num(_)))
    }

    /// Lean's `Expr.name?`: the `Name` a literal of `Name.anonymous`, `Name.str`, `Name.num` and `Name.mkStr1`…`8`
    /// denotes.
    fn name_literal(&mut self, e: Expr) -> Option<Name> {
        let (f, args) = self.m.st_ref().app_args(e);
        let head = self.m.st_ref().const_name(f)?;
        let head_str = self.m.st_ref().names.display(head);
        let string = |me: &Self, e: Expr| match me.m.st_ref().get(e) {
            E::Str(i) => Some(me.m.st_ref().ex.strs[i as usize].to_string()),
            _ => None,
        };
        match (head_str.as_str(), args.len()) {
            ("Lean.Name.anonymous", 0) => Some(Name::ANON),
            ("Lean.Name.str", 2) => {
                let p = self.name_literal(args[0])?;
                let s = string(self, args[1])?;
                Some(self.m.st().names.str(p, &s))
            }
            ("Lean.Name.num", 2) => {
                let p = self.name_literal(args[0])?;
                let k = self.nat_literal(args[1])?;
                Some(self.m.st().names.num(p, k))
            }
            (s, n) if s.strip_prefix("Lean.Name.mkStr").is_some_and(|k| k.parse() == Ok(n)) && (1..=8).contains(&n) => {
                let parts: Vec<String> = args.iter().map(|&a| string(self, a)).collect::<Option<_>>()?;
                Some(parts.iter().fold(Name::ANON, |p, s| self.m.st().names.str(p, s)))
            }
            _ => None,
        }
    }

    /// Lean's `rawNatLit? <|> nat?`: a raw natural number literal, or `OfNat.ofNat _ n _` of one.
    fn nat_literal(&self, e: Expr) -> Option<u64> {
        let st = self.m.st_ref();
        if let E::Nat(k) = st.get(e) {
            return Some(k);
        }
        let (f, args) = st.app_args(e);
        let of_nat = st.const_name(f).is_some_and(|n| st.names.display(n) == "OfNat.ofNat");
        match (of_nat, args.len()) {
            (true, 3) => match st.get(args[1]) { E::Nat(k) => Some(k), _ => None },
            _ => None,
        }
    }
}
