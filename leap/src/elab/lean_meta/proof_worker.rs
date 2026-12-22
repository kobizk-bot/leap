//! An asynchronous theorem body reads the command version at its signature.
//! Only the result and work local to this proof travel back to the owner.
#![forbid(unsafe_code)]
use super::lend::Lend;
use super::{Elab, Meta, PendingCommandLint, command_runtime, env, info, options, lint_worker::LogRoots};
use crate::core::Core;
use crate::branch_terms::{BranchDeclaration, BranchDeclarations, BranchRealizations, BranchSyntax, BranchTerms, TermRoots};
use crate::env::Block;
use crate::modules::Exported;
use crate::record::Record;
use crate::elab::{command_state::PublishedCommand, decl::ProofBody, hygiene};
use crate::env::{Const, Proof};
use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::sync::Arc;
type Runtime = lean_rt::interp::Rt<super::MetaHost<Native>>;
use crate::meta::Meta as Native;
use crate::name::Name;
use lean_rt::containers::SendObjs;
use lean_rt::interp::Trap;
use lean_rt::obj::Obj;
use lean_rt::typed::Erased;
use lean_rt::view::Nat;

type Result<T> = std::result::Result<T, String>;

struct Frame {
    command: PublishedCommand,
    opts: crate::meta::Opts,
    position: u32,
    scope: u64,
    quotation: hygiene::SavedQuotScope,
    reference: crate::syntax::Syntax,
    suppress: bool,
    parser: Option<crate::elab::syntax_cmds::elab_host::ParserView>,
    messages: LogRoots,
    frozen: usize,
    info_epoch: usize,
}

pub(in crate::elab) struct Input {
    version: command_runtime::Prepared,
    roots: Vec<env::State>,
    frame: Frame,
    options: options::PublishedOptions,
    tasks_before: usize,
}

pub(crate) struct Pending {
    pub(crate) index: usize,
    pub(crate) kernel_position: usize,
    pub(crate) header_records: usize,
    pub(crate) header_revision: usize,
    pub(in crate::elab) name: Name,
    pub(in crate::elab) goals_accomplished: Option<crate::syntax::Syntax>,
    owner: Rc<Owner>,
    tasks_before: usize,
    installed: Option<Box<Report>>,
}

/// The native declarations must be installed before a declaration
/// attribute can query the kernel. The task log and trees still belong
/// to the enclosing command, reported at its position in the file.
struct Report {
    finished: Finished,
    tasks: Option<super::LeanSnapshotTasks>,
    trees: Vec<Obj<lean_rt::views::InfoTree>>,
    goals_accomplished: bool,
}

pub(crate) struct Published {
    pub(crate) constants: Vec<Const>,
    pub(crate) records: Vec<Record>,
    /// A declaration seen by the owner can still be awaiting submission
    /// in an attribute or a later command. Its first use owns the check.
    pub(crate) reused: Vec<Reused>,
    /// Computed after the attributes, like the enclosing command's
    /// no_index records. They are emitted at the end of the command.
    pub(crate) no_index: Vec<Record>,
}

pub(crate) struct Reused {
    pub(crate) position: usize,
    /// An adopted constant already has a check, so the two positions
    /// in an outstanding command need not advance together.
    pub(crate) check_at: usize,
    pub(crate) name: Name,
}

pub(crate) struct Finished {
    pub(crate) refused_result: bool,
    pub(crate) published: Published,
    /// Only a completion produced by the reader returns roots to it.
    pub(crate) recycle: Option<Recycle>,
}

/// The owner uses these roots through the command's last info-tree reader.
/// Dispose of them back on the producing thread after the lint completes.
pub(crate) struct Recycle {
    release: std::sync::mpsc::Sender<SendObjs>,
    roots: Option<SendObjs>,
}

impl Drop for Recycle {
    fn drop(&mut self) {
        if let Some(roots) = self.roots.take() { let _ = self.release.send(roots); }
    }
}

struct Check {
    marker_id: Option<u64>,
    seq: u64,
    msg_pos: usize,
    inherited: Option<usize>,
}

struct Output {
    value: Option<BranchTerms>,
    goals_accomplished: bool,
    trees: Vec<usize>,
    messages: LogRoots,
    effects: Effects,
}

/// Only a result that crossed runtimes needs to rebind its inputs.
/// A resumed proof may also refer to the owner's other saved scopes.
enum Values {
    Local(Vec<Obj>),
    Reader(env::reader::Returned),
}

/// Only declarations made in the proof. Names and terms in the published
/// prefix keep their original indices. Private indices are packet-local.
struct Auxiliary {
    limit: Option<crate::kernel::worker::CheckLimit>,
    reference: Option<BranchSyntax>,
    suppressed: bool,
    realized: bool,
    refusal: Option<Box<crate::elab::command::Refusal<CheckedAxiom, usize>>>,
}

/// Lean's addAsAxiom can preserve the original type or use a closed
/// sorry type with no universe parameters. Keep the actual checked form.
struct CheckedAxiom {
    levels: std::ops::Range<usize>,
    ty: usize,
}

impl CheckedAxiom {
    fn capture(c: Const, terms: &mut TermRoots) -> Self {
        debug_assert!(matches!(c.kind, crate::env::Kind::Axiom) && !c.unsafe_);
        let start = terms.names.len();
        terms.names.extend(c.lparams);
        let ty = terms.exprs.len();
        terms.exprs.push(c.ty);
        Self { levels: start..terms.names.len(), ty }
    }

    fn read(&self, name: Name, terms: &TermRoots) -> Const {
        Const {
            name, lparams: terms.names[self.levels.clone()].to_vec(), ty: terms.exprs[self.ty],
            kind: crate::env::Kind::Axiom, unsafe_: false,
        }
    }
}

struct Realized {
    packet: Arc<BranchRealizations>,
    memos: Vec<Memo>,
    owners: Vec<(usize, usize)>,
    names: Vec<(usize, bool, bool)>,
}

struct Memo {
    key: usize,
    constants: Vec<usize>,
    records: Vec<(bool, serde_json::Value)>,
    task: Option<usize>,
}

impl Realized {
    fn capture(e: &Elab<Native>, terms: &mut TermRoots, roots: &mut env::reader::Roots) -> Result<Self> {
        use crate::elab::RealizationRecord;
        let mut name = |n: Name| {
            let at = terms.names.len();
            terms.names.push(n);
            at
        };
        let mut memos = Vec::new();
        let mut owners = Vec::new();
        let mut names = Vec::new();
        let mut exports = Vec::new();
        for n in &e.unlinted_realizations {
            // A backtracked attempt may still have a memo. It did not
            // contribute a declaration to this branch.
            if e.command.dropped_realized.contains(n)
                || (e.command.held_realizations.contains_key(n) && !e.branch_realized.contains(n))
            {
                continue;
            }
            names.push((name(*n), e.command.branch_only_realized.contains(n), e.command.private_realizations.contains(n)));
            if let Some(owner) = e.realization_owner(*n, e.m.env.index_of(*n)) {
                owners.push((name(*n), name(owner.name)));
            }
            if let Some(r) = e.command.realized_by.get(n) {
                let records = r.records.iter().map(|record| {
                    let (installed, record) = match record {
                        RealizationRecord::Installed(record) => (true, record),
                        RealizationRecord::Pending(record) => (false, record),
                    };
                    (installed, record.to_json(&e.m.st.names))
                }).collect();
                let task = e.command.realized_by.snapshot(n).map(|t| roots.add(t.borrow()));
                memos.push(Memo { key: name(*n), constants: r.consts.iter().map(|n| name(*n)).collect(), records, task });
            }
        }
        let constants = if e.effects.consts.is_empty() { Vec::new() } else {
            let modules = e.m.modules.as_ref().ok_or("proof outside a module")?;
            let module = modules.current.ok_or("proof has no module")?;
            for c in &e.effects.consts {
                let i = e.m.env.index_of(c.name).ok_or("missing proof declaration")?;
                exports.push(modules.exported_form(module, i).ok_or("missing proof export")?);
            }
            let declarations = e.effects.consts.iter().collect::<Vec<_>>();
            crate::build::const_section::write(&e.m.st, &declarations, &e.m.env)
        };
        let packet = Arc::new(BranchRealizations { constants, exports });
        Ok(Self { packet, memos, owners, names })
    }

    fn declarations(&self, e: &mut Elab<Native>) -> Result<Vec<Const>> {
        if self.packet.constants.is_empty() { return Ok(Vec::new()); }
        let current = e.m.modules.as_ref().and_then(|ms| ms.current).ok_or("no current module")?;
        let (decls, wf, structural) = crate::build::const_section::read_all(
            &mut e.m.st, current, &self.packet.constants, &Default::default(), false,
        );
        if !wf.is_empty() || !structural.is_empty() { return Err("recursive realization in proof".into()); }
        Ok(decls)
    }

    fn install_constants(&self, e: &mut Elab<Native>) -> Result<Published> {
        let mut reused = Vec::new();
        let mut replayed = Vec::new();
        let mut made = Vec::with_capacity(self.packet.exports.len());
        if !self.packet.constants.is_empty() {
            let current = e.m.modules.as_ref().and_then(|ms| ms.current).ok_or("no current module")?;
            let decls = self.declarations(e)?;
            for (c, export) in decls.into_iter().zip(self.packet.exports.iter().copied()) {
                // A main-branch attribute can realize a name first
                // projected from this proof. Its public view takes
                // precedence over the complete realization.
                let on_main = e.command.main_projections.contains(&c.name);
                let export = if on_main && e.module_file && !e.m.st.names.is_private(c.name)
                    && matches!(c.kind, crate::env::Kind::Thm { .. }) { Exported::Axiom } else { export };
                // An adoption makes the current module a holder, not
                // the originating module. Both are one installation.
                let held = !e.m.branch_hides(c.name) && e.m.env.index_of(c.name)
                    .and_then(|i| e.m.modules.as_ref()?.exported_form(current, i)).is_some();
                // A discarded command can leave a memo and an installation
                // without a module entry. A proof that restores it owns the
                // entry at this position, just as on the command branch.
                if held && let Some(previous) = e.command.held_realizations.get(&c.name)
                    && previous.consts.iter().any(|d| d.name == c.name)
                {
                    if !e.m.adopt_const(&c, export) {
                        return Err(format!("conflicting held proof realization {}", e.m.st.names.display(c.name)));
                    }
                    e.resume_realization_check(c.name);
                    replayed.push(c.name);
                    made.push(c);
                    continue;
                }
                if held || e.m.sees_name_in_view(c.name) {
                    let other = e.m.env.get(&e.m.st, c.name).ok_or("missing installed proof realization")?;
                    let ty = e.m.current_adopted_exact_ty(c.name).unwrap_or(other.ty);
                    if !crate::meta::alpha_eq(&e.m.st, c.ty, ty, &mut Default::default()) {
                        return Err(format!("conflicting proof realization {}", e.m.st.names.display(c.name)));
                    }
                    reused.push(Reused { position: made.len(), check_at: e.m.kernel_pending.len(), name: c.name });
                    continue;
                }
                e.publish_realized_const(c, export).map_err(|ex| e.failure_text(ex))?;
                made.push(e.effects.consts.pop().expect("published realization"));
            }
        }
        if !replayed.is_empty() {
            // compileDecls checks membership in the Lean constants map.
            // A discarded request's binding belongs to an earlier branch.
            let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
            env::bind_replayed(&mut layer.rt, &replayed);
        }
        Ok(Published { constants: made, reused, no_index: Vec::new(), records: Vec::new() })
    }

    fn install(self, e: &mut Elab<Native>, mut lint: Option<&mut PendingCommandLint>, terms: &TermRoots, values: &[Obj]) -> Result<()> {
        use crate::elab::{Realization, RealizationRecord};
        for (i, branch, private) in self.names {
            let n = terms.names[i];
            if let Some(lint) = &mut lint {
                lint.frame.linter_realized.insert(n);
            } else {
                e.unlinted_realizations.insert(n);
            }
            for command in std::iter::once(&mut e.command).chain(lint.as_deref_mut().map(|l| &mut l.command)) {
                // A memo survives backtracking independently of branch
                // membership. Replaying a dropped installation in a proof
                // makes it visible on that proof's branch alone.
                let dropped = command.dropped_realized.remove(&n).is_some();
                let held = command.held_realizations.remove(&n).is_some();
                let on_main = command.main_projections.remove(&n).is_some() || (!dropped && !held
                    && !command.async_realized.contains(&n)
                    && (command.realized_by.contains_key(&n) || command.realized_consts.contains(&n)));
                if on_main { continue; }
                command.async_realized.insert(n);
                if branch { command.branch_only_realized.insert(n); }
                if private { command.private_realizations.insert(n); }
            }
        }
        for memo in self.memos {
            let key = terms.names[memo.key];
            let records = memo.records.into_iter().map(|(installed, value)| {
                let record = Record::from_value(&mut e.m.st.names, &value)?;
                Ok(if installed { RealizationRecord::Installed(record) } else { RealizationRecord::Pending(record) })
            }).collect::<Result<Vec<_>>>()?;
            let realization = Realization {
                consts: memo.constants.into_iter().map(|i| terms.names[i]).collect(), records: records.into(),
            };
            for command in std::iter::once(&mut e.command).chain(lint.as_deref_mut().map(|l| &mut l.command)) {
                if command.realized_by.contains_key(&key) { continue; }
                command.realized_consts.extend(realization.consts.iter().copied());
                command.realized_by.insert(key, realization.clone(), memo.task.map(|i| values[i].clone()));
            }
        }
        for (n, owner) in self.owners {
            e.note_realization_owner(terms.names[n], terms.names[owner]);
        }
        Ok(())
    }
}

struct Compilation {
    groups: Vec<(std::ops::Range<usize>, crate::elab::CompileErrors, BranchSyntax, Option<usize>, Option<crate::elab::CompileGenerator<usize>>)>,
    inlines: Vec<(usize, u8, bool)>,
    implementations: Vec<(usize, usize)>,
}

impl Compilation {
    fn capture(e: &Elab<Native>, terms: &mut TermRoots) -> Self {
        let groups = e.compile_queue.iter().map(|g| {
            let at = terms.names.len();
            terms.names.extend_from_slice(&g.names);
            let names = at..terms.names.len();
            let owner = g.realized_for.map(|n| { terms.names.push(n); terms.names.len() - 1 });
            let generator = g.generator.clone().map(|g| g.map(|n| { terms.names.push(n); terms.names.len() - 1 }));
            (names, g.errors, BranchSyntax::capture(&g.reference, &e.m.st, &e.file_text), owner, generator)
        }).collect();
        let inlines = e.inline_marks.iter().map(|&(n, k, b)| {
            terms.names.push(n);
            (terms.names.len() - 1, k, b)
        }).collect();
        let implementations = e.implemented_by.iter().map(|&(n, imp)| {
            let at = terms.names.len();
            terms.names.extend([n, imp]);
            (at, at + 1)
        }).collect();
        Self { groups, inlines, implementations }
    }

    fn finish(self, e: &mut Elab<Native>, lint: Option<&mut PendingCommandLint>, terms: &TermRoots, made: &[Const]) -> Result<()> {
        if self.groups.is_empty() && self.inlines.is_empty() && self.implementations.is_empty() { return Ok(()); }
        // If two proofs realized the same declaration against the same
        // snapshot, only its first publication applies compiler attributes
        // and generates code. Treat the declaration group as a unit.
        let published = |n: &Name| made.iter().any(|c| c.name == *n);
        let groups: Vec<_> = self.groups.into_iter().filter_map(|(range, errors, reference, owner, generator)| {
            let names = terms.names[range].to_vec();
            if !names.iter().any(published) { return None; }
            Some(crate::elab::CompileGroup {
                names, errors, reference: reference.replay(&mut e.m.st), realized_for: owner.map(|i| terms.names[i]),
                generator: generator.map(|g| g.map(|i| terms.names[i])),
            })
        }).collect();
        let inline = self.inlines.into_iter().filter(|(i, _, _)| published(&terms.names[*i]))
            .map(|(i, k, b)| (terms.names[i], k, b)).collect();
        let implemented = self.implementations.into_iter().filter(|(i, _)| published(&terms.names[*i]))
            .map(|(i, j)| (terms.names[i], terms.names[j])).collect();
        let Some(lint) = lint else {
            // Still in the declaring command, before its compiler phase.
            e.compile_queue.extend(groups);
            e.inline_marks.extend(inline);
            e.implemented_by.extend(implemented);
            return Ok(());
        };
        let queue = std::mem::replace(&mut e.compile_queue, groups);
        let marks = std::mem::replace(&mut e.inline_marks, inline);
        let implementations = std::mem::replace(&mut e.implemented_by, implemented);
        let pos = std::mem::replace(&mut e.command_pos, lint.frame.command_pos);
        let scope = std::mem::replace(&mut e.command_scope, lint.frame.command_scope);
        std::mem::swap(&mut e.messages, &mut lint.messages);
        std::mem::swap(&mut e.task_logs, &mut lint.task_logs);
        let result = hygiene::with_quot_scope(lint.frame.quot, || lint.saved_options.with(|| {
            e.with_ref(&lint.frame.top_ref, |e| e.lean_meta_compile())
        }));
        std::mem::swap(&mut e.task_logs, &mut lint.task_logs);
        std::mem::swap(&mut e.messages, &mut lint.messages);
        e.command_pos = pos;
        e.command_scope = scope;
        e.compile_queue = queue;
        e.inline_marks = marks;
        e.implemented_by = implementations;
        result.map_err(|ex| e.failure_text(ex))
    }
}

fn declaration_entry(record: &Record) -> Option<Name> {
    match record {
        Record::Tag(_, name) | Record::Reducibility { name, scope: None, .. }
        | Record::NoConfusion { name, .. } | Record::SparseCasesOn { name, .. }
        | Record::Matcher { name, .. } | Record::CongrKinds { name, .. }
        | Record::FunIndInfo { name, .. } | Record::StructuralRec { name, .. }
        | Record::MethodSpecs { name, .. } | Record::DeclRanges { name, .. } => Some(*name),
        _ => None,
    }
}

struct Effects {
    realized: Realized,
    compilation: Compilation,
    declarations: Arc<BranchDeclarations>,
    checks: Vec<(usize, Check)>,
    aux: Vec<Auxiliary>,
    main: usize,
}

/// Lean can add a dependency, run a native callback that adds another,
/// then report its own entry when the callback returns. The journal
/// records completion order. Preserve the checked extension's insertion
/// order within the proof as well as between proof branches.
fn proof_records(e: &mut Elab<Native>) -> Result<Vec<serde_json::Value>> {
    let mut logged: Vec<_> = e.effects.entries.iter().filter_map(Record::module_use).collect();
    let mut uses = Vec::new();
    if logged.len() > 1 {
        logged.reverse();
        let checked = e.checked_module_uses(logged.len()).map_err(|ex| e.failure_text(ex))?;
        if super::same_module_uses(&logged, &checked) { uses = checked; }
    }
    Ok(e.effects.entries.iter().map(|r| {
        if let Record::ExtraModUse { .. } = r && let Some((module, exported, meta)) = uses.pop() {
            Record::ExtraModUse { module, exported, meta }.to_json(&e.m.st.names)
        } else {
            r.to_json(&e.m.st.names)
        }
    }).collect())
}

impl Effects {
    fn capture(e: &mut Elab<Native>, main: usize, roots: &mut env::reader::Roots) -> Result<Self> {
        e.publish_pending_entries();
        if !e.effects.parser.is_empty() || !e.effects.commands.is_empty() {
            return Err("proof branch produced a frontend command".into());
        }
        let mut terms = TermRoots::default();
        let realized = Realized::capture(e, &mut terms, roots)?;
        let compilation = Compilation::capture(e, &mut terms);
        let mut aux = Vec::new();
        let mut entries = Vec::new();
        for mut a in e.aux_decls.take() {
            a.ty = crate::env::strip_unexported_mdata(&mut e.m.st, a.ty);
            a.value = crate::env::strip_unexported_mdata(&mut e.m.st, a.value);
            let (c, refusal) = e.prepare_publication(a.constant(), a.kernel_replacement.take().map(|r| *r))
                .map_err(|ex| e.failure_text(ex))?;
            let refusal = refusal.map(|r| Box::new(r.map(
                |axiom| CheckedAxiom::capture(axiom, &mut terms), |v| roots.add(v.ref_handle()),
            )));
            let name = terms.names.len();
            terms.names.push(c.name);
            let start = terms.names.len();
            terms.names.extend(c.lparams.iter().copied());
            let levels = start..terms.names.len();
            let start = terms.names.len();
            let kind = if matches!(c.kind, crate::env::Kind::Axiom) {
                crate::elab::decl::AuxKind::Axiom
            } else {
                if let Block::Mutual(all) = a.all { terms.names.extend(all); }
                a.kind
            };
            let block = start..terms.names.len();
            let ty = terms.exprs.len();
            terms.exprs.push(c.ty);
            let value = terms.exprs.len();
            terms.exprs.push(c.eager_value().unwrap_or(c.ty));
            let reference = e.command.decl_refs.get(&a.name).map(|r| BranchSyntax::capture(r, &e.m.st, &e.file_text));
            entries.push(BranchDeclaration { name, levels, block, kind, ty, value,
                unsafe_: c.unsafe_, partial: a.partial, exported: a.exported });
            aux.push(Auxiliary {
                limit: a.check_limit, reference, refusal,
                suppressed: e.command.suppressed_decls.contains(&a.name),
                realized: e.branch_realized.contains(&a.name),
            });
        }
        let checks = e.decl_kernel.iter().map(|(&n, pos)| {
            let name = terms.names.len();
            terms.names.push(n);
            (name, Check {
                marker_id: pos.marker_id, seq: pos.seq, msg_pos: pos.msg_pos,
                inherited: pos.inherited_log.as_ref().map(|l| roots.add(l.0.borrow().erase())),
            })
        }).collect();
        let records = proof_records(e)?;
        let declarations = Arc::new(BranchDeclarations {
            terms: BranchTerms::relative(&e.m.st, &terms), entries, records, realizations: Arc::clone(&realized.packet),
        });
        Ok(Self { realized, compilation, declarations, checks, aux, main })
    }

    fn install(self, e: &mut Elab<Native>, mut lint: Option<&mut PendingCommandLint>, index: usize, owner: &Owner,
        limit: crate::kernel::worker::CheckLimit, returned: Values) -> Result<(Published, Vec<Obj>, Option<SendObjs>)> {
        let name = owner.name;
        let Published { mut constants, reused, mut no_index, mut records } = self.realized.install_constants(e)?;
        let terms = self.declarations.terms.replay(&mut e.m.st);
        constants.reserve(self.aux.len() + 1);
        let mut aux = self.declarations.entries.iter().zip(self.aux);
        let mut refusals = Vec::new();
        let private = e.m.modules.as_ref().is_some_and(|m| m.current.and_then(|id| m.exported_form(id, index)) == Some(Exported::Absent));
        for position in 0..=aux.len() {
            if position == self.main {
                if e.m.finish_theorem(index) {
                    e.m.limit_pending_declarations(&[name], limit.heartbeats, limit.max_rec_depth);
                }
                constants.push(e.m.env.at_eager(index).clone());
                continue;
            }
            let (entry, a) = aux.next().ok_or("missing auxiliary")?;
            let c = entry.constant(&terms);
            let n = c.name;
            if !a.realized && e.m.sees_name_in_view(n) { return Err(format!("proof auxiliary already exists: {}", e.m.st.names.display(n))); }
            if let Some(r) = a.reference {
                let r = r.replay(&mut e.m.st);
                e.command.decl_refs.insert(n, r.clone());
                if let Some(lint) = &mut lint { lint.command.decl_refs.insert(n, r); }
            }
            if a.suppressed {
                e.command.suppressed_decls.insert(n);
                if let Some(lint) = &mut lint { lint.command.suppressed_decls.insert(n); }
            }
            let export = if private && !a.realized { Exported::Absent } else { entry.exported };
            if let Some(refusal) = a.refusal {
                refusals.push((constants.len(), export, refusal));
            }
            // The proof already captured the declaration's source site,
            // task log and namespace entries. Publish just its constant.
            if a.realized {
                e.publish_realized_const(c, export).map_err(|ex| e.failure_text(ex))?;
                constants.push(e.effects.consts.pop().expect("published realization"));
            } else {
                e.m.add_const(c, export);
                constants.push(e.m.env.get_eager(n).expect("published auxiliary").clone());
            }
            let limit = a.limit.unwrap_or(limit);
            e.m.limit_pending_declarations(&[n], limit.heartbeats, limit.max_rec_depth);
        }
        let (values, shared) = match returned {
            Values::Local(values) => (values, None),
            Values::Reader(returned) => {
                let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
                let (values, shared) = returned.install(&mut layer.rt, &owner.roots)?;
                (values, Some(shared))
            }
        };
        for (position, export, refusal) in refusals {
            let n = constants[position].name;
            let refusal = refusal.map(|axiom| axiom.read(n, &terms), |v| env::State::of(values[v].borrow()));
            if let Some(axiom) = e.apply_refusal(n, export, refusal).map_err(|ex| e.failure_text(ex))? {
                constants[position] = axiom;
            }
        }
        let checks = match &mut lint {
            Some(lint) => &mut lint.decl_kernel,
            None => &mut e.decl_kernel,
        };
        for (i, check) in self.checks {
            checks.insert(terms.names[i], crate::elab::DeclKernelPos {
                async_check: true, task_logs_at: 0, marker_id: check.marker_id, seq: check.seq,
                msg_pos: check.msg_pos,
                inherited_log: check.inherited.map(|i| values[i].clone().downcast().map(super::LeanMessageLog)).transpose()?,
            });
        }
        self.realized.install(e, lint.as_deref_mut(), &terms, &values)?;
        let branch: std::sync::Arc<[Name]> = constants.iter().map(|c| c.name).collect();
        e.command.proof_branches.insert(name, branch.clone());
        if let Some(lint) = &mut lint { lint.command.proof_branches.insert(name, branch); }
        for raw in &self.declarations.records {
            let record = Record::from_value(&mut e.m.st.names, raw)?;
            // A declaration registration travels with its installation.
            // Replaying it for a second proof duplicates the extension
            // entry, even if the native lookup happens to be a map.
            if let Some(owner) = declaration_entry(&record)
                && reused.iter().any(|r| r.name == owner) {
                // A later command can already have installed the native
                // entry. The first request in source order still owns the
                // position of the exported map or tag registration.
                if record.declaration_key().is_some() || matches!(record, Record::Reducibility { scope: None, .. }) {
                    records.push(record);
                }
                continue;
            }
            if let Record::ExtraModUse { module, exported, meta } = record {
                let key = (module, exported, meta);
                let start = owner.job.frame.command.mod_uses();
                e.command.mod_uses.merge_proof(key, name, start);
                if let Some(lint) = &mut lint { lint.command.mod_uses.merge_proof(key, name, start); }
                e.m.log_entry(&record);
                e.m.meta_env_modified();
            } else {
                e.m.add_entry(&record);
            }
            if e.command.exports_declaration_entry(&record) { records.push(record); }
        }
        self.compilation.finish(e, lint, &terms, &constants)?;
        // The header and its attributes were indexed by the owner at
        // command end. Index the auxiliaries as soon as they are visible.
        for n in e.no_index_theorems(&constants) {
            if n == name { continue; }
            let keys = e.no_index_records(n).map_err(|ex| e.failure_text(ex))?;
            no_index.extend(keys);
        }
        Ok((Published { constants, reused, no_index, records }, values, shared))
    }
}

impl Input {
    pub(in crate::elab) fn capture<C: Core>(e: &mut Elab<C>) -> Result<Self> {
        let command = e.command.publish().ok_or("pending realization diagnostics")?;
        let module = e.module;
        let mut roots = env::reader::Roots::default();
        let tasks_before = e.messages.snapshot_tasks.as_ref().map_or(0, |t| t.len());
        let opts = *e.m.opts();
        let position = e.command_pos;
        let scope = e.command_scope;
        let reference = e.get_ref().clone();
        let suppress = e.suppress_elab_errors;
        let parser = e.parser_view.clone();
        let quotation = hygiene::save_quot_scope();
        let mut layer = Meta::<C>::enter(e).ok_or("no proof runtime")?;
        let rt = &mut layer.rt;
        let options = options::SavedOptions::capture().publish(rt).map_err(|Trap(t)| t)?;
        let frozen = env::freeze_current(rt, module).map_err(|Trap(t)| t)?;
        let frame = Frame {
            command, opts, position, scope, quotation, reference, suppress, parser,
            messages: LogRoots::proof_parent(&rt.elab().messages, &mut roots),
            frozen: roots.add(frozen.borrow()),
            info_epoch: info::reserve_epoch(rt),
        };
        let version = command_runtime::Version::capture(rt, frozen.borrow(), &mut roots)?.prepare(rt)?;
        Ok(Self { version, roots: roots.into_values(), frame, options, tasks_before })
    }

    pub(in crate::elab) fn submit<C: Core>(
        self, e: &mut Elab<C>, body: ProofBody, index: usize, name: Name,
    ) -> Result<(Proof, Pending)> {
        let lane = e.proof_readers.clone().expect("proof pool");
        let (proof, writer) = Proof::channel();
        let limit = crate::kernel::worker::Limits::from_options(e.m.opts()).check_limit();
        let kernel_position = e.m.engine().kernel_pending.len();
        let header_records = e.effects.entries.iter().count();
        let header_revision = super::record_revision();
        let epoch = self.frame.info_epoch;
        let job = Arc::new(Job { frame: self.frame, body });
        let options = options::SavedOptions::capture();
        let reader = Arc::clone(&job);
        let result = lane.submit_then(self.version, move |e, values| {
            reader.read(e, values, self.options.install())
        }, move |response| match response {
            Ok((output, _)) => writer.finish(output.take_proof()),
            Err(command_runtime::Decline::Retired(_) | command_runtime::Decline::Capture(_)) => writer.request_owner(),
            Err(_) => drop(writer),
        }).map_err(|d| d.to_string())?;
        let owner = Rc::new(Owner {
            name, index, limit, job, file: Arc::clone(&lane.file), roots: self.roots, proof: proof.clone(), verify: lane.verify,
            header: e.m.engine().kernel_pending.clone(), options, completed: RefCell::default(),
            reply: RefCell::new(Some(result)),
        });
        let mut layer = Meta::<C>::enter(e).ok_or("no proof runtime")?;
        layer.rt.host.proofs.add(&owner);
        drop(layer);
        e.info.proof_epoch = Some(epoch);
        Ok((proof, Pending {
            index, name, kernel_position, header_records, header_revision, owner, goals_accomplished: None,
            tasks_before: self.tasks_before, installed: None,
        }))
    }
}

/// Each proof has one immutable input. Its owning runtime retains the
/// original roots until the last demand for the command has completed.
struct Job {
    frame: Frame,
    body: ProofBody,
}

impl Job {
    fn setup(&self, e: &mut Elab<Native>, values: &[Obj]) -> Result<()> {
        let frame = &self.frame;
        e.command = frame.command.clone().into_local();
        e.command_pos = frame.position;
        e.command_scope = frame.scope;
        e.commands_running = 1;
        e.defer_task_logs = true;
        e.info_readers = 1;
        e.messages = frame.messages.read(values)?;
        e.suppress_elab_errors = frame.suppress;
        e.parser_view = frame.parser.clone();
        e.replace_ref(frame.reference.clone());
        e.m.opts = frame.opts;
        Ok(())
    }

    fn read(&self, e: &mut Elab<Native>, values: Vec<Obj>, options: options::SavedOptions)
        -> std::result::Result<(Output, env::reader::Returned), command_runtime::Decline> {
        self.setup(e, &values)?;
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        env::with_reader_context(&mut layer.rt, values[self.frame.frozen].borrow(),
            |rt| {
                let (out, roots) = self.run(rt, &options).map_err(Trap)?;
                let data = env::reader::Returned::capture(rt, &roots, &values, self.frame.frozen);
                Ok(data.map(|v| (out, v)).map_err(command_runtime::Decline::Capture))
            },
        ).map_err(|Trap(t)| t)?
    }

    fn run(&self, rt: &mut Runtime, options: &options::SavedOptions) -> Result<(Output, env::reader::Roots)> {
        let position = Obj::<Nat>::small(self.frame.position as usize);
        drop(lean_rt::calls::set_command_pos(rt, position, Erased).map_err(|Trap(t)| t)?);
        hygiene::with_quot_scope(self.frame.quotation, || options.with(|| {
            let e = rt.elab();
            let proof = self.body.run(e).map_err(|x| e.failure_text(x))?;
            // A proof's matcher declarations enter the environment before
            // the enclosing clique registers its recursive tags.
            e.commit_aux_info();
            e.publish_pending_entries();
            if let Some(proof) = &proof {
                for group in &proof.groups {
                    e.begin_predef_group(group).map_err(|ex| e.failure_text(ex))?;
                }
            }
            let main = proof.as_ref().map_or(e.aux_decls.len(), |p| p.aux_before);
            let (mut output, roots) = Output::capture(e, self.frame.info_epoch, main)?;
            if let Some(proof) = proof {
                output.goals_accomplished = self.frame.opts.in_server && !e.task_had_err_or_sorry
                    && !e.has_sorry(proof.ty) && !e.has_sorry(proof.value);
                let value = crate::env::strip_unexported_mdata(e.m.st(), proof.value);
                output.value = Some(BranchTerms::relative(e.m.st_ref(), &TermRoots {
                    exprs: vec![value], ..Default::default()
                }));
            }
            Ok((output, roots))
        }))
    }
}

/// Only the owner retains the original objects and can touch initialized
/// references. A full declaration lookup can demand a body before its
/// source-order turn to submit the check.
struct Owner {
    name: Name,
    index: usize,
    limit: crate::kernel::worker::CheckLimit,
    reply: RefCell<Option<command_runtime::Reply<(Output, env::reader::Returned)>>>,
    verify: bool,
    job: Arc<Job>,
    file: Arc<command_runtime::File>,
    header: crate::shared::Shared<Vec<Name>>,
    roots: Vec<env::State>,
    options: options::SavedOptions,
    proof: Proof,
    completed: RefCell<Option<Result<(Output, Vec<Obj>)>>>,
}

impl Owner {
    fn resolve(&self, rt: &mut Runtime) -> Result<()> {
        if let Some(result) = self.completed.borrow().as_ref() {
            return result.as_ref().map(|_| ()).map_err(Clone::clone);
        }
        let previous = rt.host.proofs.running.replace(self.index);
        let mut result = self.run(rt);
        rt.host.proofs.running = previous;
        let value = result.as_mut().ok().and_then(|(out, _)| out.take_proof());
        self.proof.finish_on_owner(value);
        let status = result.as_ref().map(|_| ()).map_err(Clone::clone);
        *self.completed.borrow_mut() = Some(result);
        status
    }

    /// Only the kernel may advance ahead of the driver. Read the same
    /// immutable packet that publication will consume, without installing
    /// resources or touching the caller's command, messages or extension log.
    fn submit(&self, e: &mut Elab<Native>) -> Result<()> {
        use crate::elab::command::Refusal;
        e.m.select_kernel_branch();
        let Some(kernel) = &e.m.kernel else { return Ok(()) };
        if kernel.proof_staged(&e.m.env, self.name, self.index) { return Ok(()); }
        let local = self.completed.borrow();
        let mut reply = self.reply.borrow_mut();
        let output = if let Some(result) = local.as_ref() {
            &result.as_ref().map_err(Clone::clone)?.0
        } else {
            let Some(reply) = reply.as_mut() else { return Ok(()) };
            &reply.peek()?.0
        };
        let effects = &output.effects;
        let mut realized = effects.realized.declarations(e)?;
        for c in &mut realized {
            // A realization can also be present in a later header.
            if e.m.sees_name_in_view(c.name) {
                let i = e.m.branch_installation(c.name).ok_or("missing proof realization")?;
                *c = e.m.env.at(&e.m.st, i as usize).clone();
            }
        }
        let mut staged = Vec::new();
        let terms = effects.declarations.terms.read(&e.m.st);
        let mut aux = effects.declarations.entries.iter().zip(&effects.aux);
        for position in 0..=aux.len() {
            if position == effects.main {
                if !e.m.env.is_commit_abandoned(self.index) {
                    let theorem = e.m.env.completed_theorem(&e.m.st, self.index).ok_or("missing proof value")?;
                    staged.push((theorem, self.limit));
                }
                continue;
            }
            let (entry, a) = aux.next().ok_or("missing auxiliary")?;
            let c = match a.refusal.as_deref() {
                Some(Refusal::Checked { axiom, .. } | Refusal::Malformed { replacement: Some(axiom), .. }) =>
                    axiom.read(terms.names[entry.name], &terms),
                _ => entry.constant(&terms),
            };
            staged.push((c, a.limit.unwrap_or(self.limit)));
        }
        let m = &mut e.m;
        let mut header = Vec::with_capacity(self.header.len());
        for &name in &self.header {
            let i = m.branch_installation(name).ok_or("missing statement auxiliary")?;
            header.push(m.env.at(&m.st, i as usize));
        }
        m.kernel.as_mut().expect("proof kernel").submit_proof(&mut m.st, &m.env, &header, &realized, &staged)
    }

    fn run(&self, rt: &mut Runtime) -> Result<(Output, Vec<Obj>)> {
        // An initialized cell cannot change until the speculative
        // readers, including jobs awaiting this proof, have released it.
        let (gate, _) = rt.shared_ref_state().ok_or("proof outside its reader pool")?;
        let gate = Arc::clone(gate);
        let active = rt.tasks.is_active();
        rt.tasks.set_active(false);
        gate.retire_and_wait();
        rt.tasks.set_active(active);
        let values = self.roots.iter().map(|s| s.ref_handle().to_owned()).collect::<Vec<_>>();
        with_owner_context(rt, &self.file, values[self.job.frame.frozen].borrow(), &self.header, |rt| {
            // This proof can perform synchronous kernel work before
            // the driver returns to its publication queue.
            Owners::submit_prefix(rt)?;
            self.job.setup(rt.elab(), &values).map_err(Trap)?;
            let (out, roots) = self.job.run(rt, &self.options).map_err(Trap)?;
            // Promote every root before closing the proof's handle
            // frame. Retain the graph as a unit to preserve sharing.
            let roots = Obj::array(roots.into_values().into_iter().map(env::State::into_obj));
            let roots = env::retain_value(rt, roots.borrow())?;
            let values = (0..roots.borrow().array_size()).map(|i| roots.borrow().array_get(i).to_owned()).collect();
            Ok((out, values))
        })
    }
}

fn command_position(rt: &mut Runtime) -> Result<Obj<Nat>> {
    let f = rt.find_str(super::COMMAND_POS_REF).ok_or("missing command position")?;
    let cell = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
    Ok(cell.borrow().as_any_ref().ok_or("invalid command position")?.get_owned().downcast::<Nat>()?)
}

/// The caller can be a realization with a fresh elaborator. Enter the
/// proof's file and restore the active Lean command on either exit.
pub(super) fn with_owner_context<T>(
    rt: &mut Runtime, file: &command_runtime::File, frozen: lean_rt::obj::Ref<'_>,
    header: &crate::shared::Shared<Vec<Name>>,
    run: impl FnOnce(&mut Runtime) -> lean_rt::interp::R<T>,
) -> Result<T> {
    let position = command_position(rt)?;
    let hb = rt.elab().m.enter_realization_heartbeats();
    let result = env::with_command_context(rt, frozen,
        |e, outer| {
            e.m.independent_proof_locals(&mut outer.m);
            // The statement's auxiliaries can reach a synchronous kernel
            // operation before the driver submits the command.
            e.m.kernel_pending = header.clone();
            file.install(e);
        },
        run,
        |_, _| {},
    );
    rt.elab().m.leave_realization_heartbeats(hb);
    drop(lean_rt::calls::set_command_pos(rt, position, Erased).map_err(|Trap(t)| t)?);
    result.map_err(|Trap(t)| t)
}

#[derive(Default)]
pub(super) struct Owners {
    jobs: std::collections::VecDeque<Weak<Owner>>,
    // A resumed body owns its original position, even inside a callback
    // using another environment. It can only demand its predecessors.
    running: Option<usize>,
}

enum Demand { Kernel, Effects }

pub(in crate::elab) fn resolve_nested<C: Core>(e: &mut Elab<C>, n: Name) {
    if !e.m.env().has_pending_theorems() || e.m.st_ref().names.is_reader()
        || e.m.branch_installation(n).is_some() || e.m.proof_parent(n).is_none()
    {
        return;
    }
    if let Some(mut layer) = Meta::<C>::enter(e) {
        // The task retains any error for its own command. Resolution
        // itself reports candidates, including on failure.
        let _ = Owners::nested(&mut layer.rt, n);
    }
}

impl Owners {
    fn add(&mut self, owner: &Rc<Owner>) {
        while self.jobs.front().is_some_and(|job| job.strong_count() == 0) { self.jobs.pop_front(); }
        self.jobs.push_back(Rc::downgrade(owner));
    }

    /// A prefix lookup needs the branch even when an exact lookup only
    /// wants a signature. Do this before borrowing the native name index.
    pub(super) fn nested<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>, name: Name,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() || rt.host.elab_ref().m.branch_installation(name).is_some() { return Ok(()); }
        Self::demand(rt, name, false)
    }

    /// The public view of a theorem can be just an axiom. Neither it nor
    /// a signature lookup forces the body.
    pub(super) fn demand<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>, name: Name, public: bool,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() { return Ok(()); }
        let m = &rt.host.elab_ref().m;
        if !m.env().has_pending_theorems() { return Ok(()); }
        let (name, index) = match m.branch_installation(name) {
            Some(i) if m.env().pending_theorem(i as usize).is_some() && (!public || m.has_exposed_body(name)) => (name, i as usize),
            None if let Some(parent) = m.proof_parent(name) => parent,
            _ => return Ok(()),
        };
        let interrupted = rt.host.proofs.jobs.iter().filter_map(Weak::upgrade)
            .find(|j| j.index == index && j.name == name).is_some_and(|job| job.proof.needs_owner());
        if interrupted { Self::resume(rt)?; }
        Ok(())
    }

    /// A later command can switch environments or roll back a header at
    /// any time. It can demand checked declarations, never the publication
    /// of earlier commands' records, diagnostics and compiler work.
    pub(super) fn submit_prefix<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() || !rt.host.elab_ref().m.env().has_pending_theorems() { return Ok(()); }
        let rt = (rt as &mut dyn std::any::Any).downcast_mut::<Runtime>().expect("a native proof pool");
        Self::advance(rt, Demand::Kernel).map_err(Trap)
    }

    /// Interruption retires the pool. Finish the bodies on their original
    /// branches in source order before allowing another owner effect.
    pub(super) fn resume<C: Core>(
        rt: &mut lean_rt::interp::Rt<super::MetaHost<C>>,
    ) -> lean_rt::interp::R<()> {
        if rt.host.proofs.jobs.is_empty() { return Ok(()); }
        let rt = (rt as &mut dyn std::any::Any).downcast_mut::<Runtime>().expect("a native proof pool");
        Self::advance(rt, Demand::Effects).map_err(Trap)
    }

    fn advance(rt: &mut Runtime, demand: Demand) -> Result<()> {
        let submit = matches!(demand, Demand::Kernel);
        let before = rt.host.proofs.running.unwrap_or(usize::MAX);
        let jobs: Vec<_> = rt.host.proofs.jobs.iter().filter_map(Weak::upgrade)
            .take_while(|job| job.index < before).collect();
        for job in jobs {
            // A kernel operation observes only the selected installations.
            // Initialized cells are shared across scopes, so a write must
            // also wait for proofs absent from the caller's environment.
            if submit {
                let m = &rt.elab().m;
                if m.branch_installation(job.name) != Some(job.index as u32)
                    || m.env.pending_theorem(job.index).is_none() { continue; }
            }
            if job.proof.needs_owner() { job.resolve(rt)?; }
            if submit { job.submit(rt.elab())?; }
        }
        Ok(())
    }
}

impl Output {
    fn take_proof(&mut self) -> Option<crate::env::ProofValue> {
        let value = self.value.take()?;
        let declarations = &self.effects.declarations;
        let nested = (!declarations.entries.is_empty() || !declarations.records.is_empty()
            || !declarations.realizations.constants.is_empty()).then(|| Arc::clone(declarations));
        Some(crate::env::ProofValue { value, nested })
    }

    fn capture(e: &mut Elab<Native>, info_epoch: usize, main: usize) -> Result<(Self, env::reader::Roots)> {
        e.freeze_diagnostics();
        let mut roots = env::reader::Roots::default();
        let effects = Effects::capture(e, main, &mut roots)?;
        // The header's diagnostics stay with its owner. Only tasks
        // spawned in the proof are inserted into the command's log.
        let messages = LogRoots::proof_output(&e.messages, &mut roots)?;
        let (trees, holes) = (std::mem::take(&mut e.info.trees), std::mem::take(&mut e.info.assignment));
        let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
        // A binder in the header and its uses in the body have one Lean
        // variable id. The two halves convert in the same command epoch.
        let trees = info::convert_keeping(&mut layer.rt, &trees, &holes, None, info_epoch).map_err(|Trap(t)| t)?;
        let trees = trees.iter().map(|t| roots.add(t.0.borrow().erase())).collect();
        Ok((Self { value: None, goals_accomplished: false, trees, messages, effects }, roots))
    }
}

impl Pending {
    pub(crate) fn ready(&mut self) -> bool {
        self.owner.reply.borrow_mut().as_mut().is_none_or(|r| r.ready())
    }

    pub(in crate::elab) fn before_attributes<C: Core>(self, e: &mut Elab<C>) -> Result<Self> {
        let e = (e as &mut dyn std::any::Any).downcast_mut::<Elab<Native>>().expect("native proof owner");
        let report = self.publish(e, None)?;
        if let Some(kernel) = &mut e.m.kernel {
            kernel.order_proof(&e.m.env, self.index, &report.finished.published.constants);
        }
        Ok(Self { installed: Some(Box::new(report)), ..self })
    }

    /// When the command is still live its linter will capture the new
    /// entries. Otherwise update the command's frozen view as well.
    fn publish(&self, e: &mut Elab<Native>, lint: Option<&mut PendingCommandLint>) -> Result<Report> {
        let owner = &*self.owner;
        let reply = owner.reply.take().expect("one publication per proof");
        let release = reply.release();
        let response = reply.finish(e);
        let refused_result = matches!(response, Err(command_runtime::Decline::Capture(_)));
        let (output, returned) = match response {
            Ok((output, values)) => (output, Values::Reader(values)),
            Err(command_runtime::Decline::Retired(_) | command_runtime::Decline::Capture(_))
                if !refused_result || !owner.verify => {
                let mut layer = Meta::<Native>::enter(e).ok_or("no proof runtime")?;
                // The driver publishes only the front command. Its
                // successors cannot query the kernel until this check
                // has been submitted.
                owner.resolve(&mut layer.rt)?;
                drop(layer);
                let (output, values) = owner.completed.borrow_mut().take().expect("resumed proof")?;
                (output, Values::Local(values))
            }
            Err(d) => return Err(format!("proof of {}: {d}", e.m.st.names.display(owner.name))),
        };
        let (published, values, shared) = output.effects.install(e, lint, self.index, owner, owner.limit, returned)?;
        let tasks = output.messages.read(&values)?.snapshot_tasks;
        let trees = output.trees.into_iter().map(|i| values[i].clone().downcast()).collect::<Result<Vec<_>>>()?;
        let recycle = shared.map(|roots| Recycle { release, roots: Some(roots) });
        Ok(Report { finished: Finished { published, recycle, refused_result }, tasks, trees, goals_accomplished: output.goals_accomplished })
    }

    pub(crate) fn finish(self, e: &mut Elab<Native>, lint: &mut PendingCommandLint) -> Result<Finished> {
        let Report { finished, tasks, trees, goals_accomplished } = match self.installed {
            None => {
                let later = e.m.kernel_pending.split_off(self.kernel_position);
                let result = self.publish(e, Some(lint));
                e.m.kernel_pending.extend(later);
                result?
            }
            Some(report) => *report,
        };
        lint.frame.all.extend(finished.published.constants.iter().map(|c| c.name).filter(|n| *n != self.name));
        if let Some(tasks) = tasks {
            let outer = lint.messages.snapshot_tasks.take();
            let mut all: Vec<_> = outer.iter().flat_map(|t| (0..t.len()).map(|i| t.get_owned(i))).collect();
            let at = self.tasks_before;
            all.splice(at..at, (0..tasks.len()).map(|i| tasks.get_owned(i)));
            lint.messages.snapshot_tasks = Some(super::LeanSnapshotTasks::from_vec(all));
        }
        lint.info.finish_proof(trees)?;
        if goals_accomplished {
            lint.frame.goals_accomplished = self.goals_accomplished;
        }
        Ok(finished)
    }
}
