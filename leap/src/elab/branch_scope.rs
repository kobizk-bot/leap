//! The native command scope read by a proof body on a worker.
use super::{OpenDecl, Scope};
use std::sync::Arc;
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
use crate::elab::lean_meta::ScopeOp;
use crate::env::Store;
use crate::info::{InstanceScopeAction, UnificationHintAction};
use crate::name::Name;
use crate::syntax::Syntax;
use std::rc::Rc;

enum BranchOpenDecl {
    Simple(u32, Vec<u32>),
    Explicit(u32, u32),
}

struct BranchVar {
    name: u32,
    uid: u32,
    bi: crate::expr::BI,
    ty: BranchSyntax,
    anonymous: bool,
    tactic: Option<(usize, BranchSyntax)>,
}

enum BranchInstanceAction {
    Open(u32),
    Local(u32, crate::record::InstancePriority),
    Erase(u32),
    View {
        leaves: Vec<(Vec<String>, Vec<(u32, crate::record::InstancePriority, Vec<u32>)>)>,
        opened: Vec<u32>,
        closed: Vec<u32>,
        erased: Vec<u32>,
        restored: Vec<u32>,
    },
}

enum BranchHintAction {
    Open(u32),
    View {
        entries: Vec<(u32, Vec<String>)>,
        active: Vec<u32>,
    },
}

enum BranchRedChange {
    Open(u32),
    Local(u32, crate::info::Red),
}

/// A scope whose local ext, simproc and macro registrations are absent. Lean Options are carried by `BranchScopeOptions`.
/// The packet's names and syntax can be replayed against an independent worker store.
pub(super) struct BranchNativeScope {
    terms: BranchTerms,
    /// Registration prefixes that the native scope events index into.
    registrations: (usize, usize, usize),
    ns: u32,
    opens: Vec<BranchOpenDecl>,
    univs: Vec<u32>,
    includes: Vec<u32>,
    omits: Vec<u32>,
    active: Vec<u32>,
    instance_scope: Vec<(usize, BranchInstanceAction)>,
    hint_scope: Vec<(usize, BranchHintAction)>,
    red_scope: Vec<(usize, BranchRedChange)>,
    simp_depth: usize,
    expose: bool,
    meta: bool,
    noncomputable: bool,
    public: bool,
    var_decls: Vec<BranchSyntax>,
    var_uids: Vec<u32>,
    vars: Vec<BranchVar>,
}

enum BranchScopeOp {
    Push,
    Pop,
    Activate(u32),
    DelimitsLocal(usize),
}

/// Scope operations applied to Lean environment extensions from the module's start through the signature.
/// A fresh worker extension state replays the whole log, so its per-extension `scope_seen` starts at zero.
pub(super) struct BranchExtensionScope {
    terms: BranchTerms,
    ops: Vec<BranchScopeOp>,
}

impl BranchExtensionScope {
    pub(super) fn capture(st: &Store, ops: &[ScopeOp]) -> Self {
        let mut names = Vec::new();
        let ops = ops
            .iter()
            .map(|op| match op {
                ScopeOp::Push => BranchScopeOp::Push,
                ScopeOp::Pop => BranchScopeOp::Pop,
                ScopeOp::Activate(n) => {
                    let index = names.len() as u32;
                    names.push(*n);
                    BranchScopeOp::Activate(index)
                }
                ScopeOp::DelimitsLocal(depth) => BranchScopeOp::DelimitsLocal(*depth),
            })
            .collect();
        let terms = BranchTerms::capture(
            st,
            &TermRoots {
                names,
                levels: Vec::new(),
                exprs: Vec::new(),
            },
        );
        Self { terms, ops }
    }

    pub(super) fn replay(self, st: &mut Store) -> Vec<ScopeOp> {
        let names = self.terms.replay(st).names;
        self.ops
            .into_iter()
            .map(|op| match op {
                BranchScopeOp::Push => ScopeOp::Push,
                BranchScopeOp::Pop => ScopeOp::Pop,
                BranchScopeOp::Activate(index) => ScopeOp::Activate(names[index as usize]),
                BranchScopeOp::DelimitsLocal(depth) => ScopeOp::DelimitsLocal(depth),
            })
            .collect()
    }
}

impl BranchNativeScope {
    /// Capture the command scope at the proof's signature. Local ext, simproc and macro registrations require their own packet.
    pub(super) fn capture(
        scope: &Scope,
        st: &Store,
        info: &crate::info::Info,
        source: &Arc<str>,
    ) -> Result<Self, String> {
        if !scope.local_ext.is_empty()
            || !scope.ext_erasures.is_empty()
            || !scope.simproc_erasures.is_empty()
            || !scope.local_macros.is_empty()
        {
            return Err(
                "proof signature has native local registrations outside the scope packet".into(),
            );
        }
        let registrations = (
            info.instances.len(),
            info.unification_hints.entries.len(),
            info.red.extra_len(),
        );
        if scope
            .instance_scope
            .iter()
            .any(|event| event.after > registrations.0)
            || scope
                .unification_hint_scope
                .iter()
                .any(|event| event.after > registrations.1)
            || scope
                .red_scope
                .iter()
                .any(|event| event.after > registrations.2)
        {
            return Err("proof signature has a scope event beyond its registration prefix".into());
        }
        let mut roots = TermRoots {
            names: Vec::new(),
            levels: Vec::new(),
            exprs: Vec::new(),
        };
        let mut name = |n: Name| {
            let index = roots.names.len() as u32;
            roots.names.push(n);
            index
        };
        let syntax = |s: &Syntax| BranchSyntax::capture(s, st, source);
        let ns = name(scope.ns);
        let opens = scope
            .opens
            .iter()
            .map(|entry| match entry {
                OpenDecl::Simple(n, except) => BranchOpenDecl::Simple(
                    name(*n),
                    except.iter().copied().map(&mut name).collect(),
                ),
                OpenDecl::Explicit(n, rename) => BranchOpenDecl::Explicit(name(*n), name(*rename)),
            })
            .collect();
        let univs = scope.univs.iter().copied().map(&mut name).collect();
        let includes = scope.includes.iter().copied().map(&mut name).collect();
        let omits = scope.omits.iter().copied().map(&mut name).collect();
        let active = scope.active.iter().copied().map(&mut name).collect();
        let instance_scope = scope
            .instance_scope
            .iter()
            .map(|event| {
                let action = match &event.action {
                    InstanceScopeAction::Open(n) => BranchInstanceAction::Open(name(*n)),
                    InstanceScopeAction::Local(n, priority) => {
                        BranchInstanceAction::Local(name(*n), priority.clone())
                    }
                    InstanceScopeAction::Erase(n) => BranchInstanceAction::Erase(name(*n)),
                    InstanceScopeAction::View(view) => BranchInstanceAction::View {
                        leaves: view
                            .leaves
                            .iter()
                            .map(|leaf| {
                                (
                                    leaf.keys.clone(),
                                    leaf.values
                                        .iter()
                                        .map(|(n, priority, path)| {
                                            (name(*n), priority.clone(), path.clone())
                                        })
                                        .collect(),
                                )
                            })
                            .collect(),
                        opened: view.opened.iter().copied().map(&mut name).collect(),
                        closed: view.closed.iter().copied().map(&mut name).collect(),
                        erased: view.erased.iter().copied().map(&mut name).collect(),
                        restored: view.restored.iter().copied().map(&mut name).collect(),
                    },
                };
                (event.after, action)
            })
            .collect();
        let hint_scope = scope
            .unification_hint_scope
            .iter()
            .map(|event| {
                let action = match &event.action {
                    UnificationHintAction::Open(n) => BranchHintAction::Open(name(*n)),
                    UnificationHintAction::View(view) => BranchHintAction::View {
                        entries: view
                            .entries
                            .iter()
                            .map(|(n, keys)| (name(*n), keys.clone()))
                            .collect(),
                        active: view.active.iter().copied().map(&mut name).collect(),
                    },
                };
                (event.after, action)
            })
            .collect();
        let red_scope = scope
            .red_scope
            .iter()
            .map(|event| {
                let change = match event.change {
                    crate::info::RedScopeChange::Open(n) => BranchRedChange::Open(name(n)),
                    crate::info::RedScopeChange::Local(n, red) => {
                        BranchRedChange::Local(name(n), red)
                    }
                };
                (event.after, change)
            })
            .collect();
        let var_decls = scope.var_decls.iter().map(syntax).collect();
        let var_uids = scope.var_uids.iter().copied().map(&mut name).collect();
        let vars = scope
            .vars
            .iter()
            .map(|var| BranchVar {
                name: name(var.name),
                uid: name(var.uid),
                bi: var.bi,
                ty: syntax(&var.ty),
                anonymous: var.anonymous,
                tactic: var.tactic.as_ref().map(|(i, tac)| (*i, syntax(tac))),
            })
            .collect();
        Ok(Self {
            terms: BranchTerms::capture(st, &roots),
            registrations,
            ns,
            opens,
            univs,
            includes,
            omits,
            active,
            instance_scope,
            hint_scope,
            red_scope,
            simp_depth: scope.simp_depth,
            expose: scope.expose,
            meta: scope.meta,
            noncomputable: scope.noncomputable,
            public: scope.public,
            var_decls,
            var_uids,
            vars,
        })
    }

    pub(super) fn replay(
        self,
        st: &mut Store,
        info: &crate::info::Info,
        options: super::lean_meta::ScopeOptions,
    ) -> Scope {
        assert_eq!(
            (
                info.instances.len(),
                info.unification_hints.entries.len(),
                info.red.extra_len()
            ),
            self.registrations,
            "proof worker registration prefixes must match the signature",
        );
        let names = self.terms.replay(st).names;
        let at = |i: u32| names[i as usize];
        Scope {
            ns: at(self.ns),
            opens: Rc::new(
                self.opens
                    .into_iter()
                    .map(|entry| match entry {
                        BranchOpenDecl::Simple(n, except) => {
                            OpenDecl::Simple(at(n), except.into_iter().map(at).collect())
                        }
                        BranchOpenDecl::Explicit(n, rename) => {
                            OpenDecl::Explicit(at(n), at(rename))
                        }
                    })
                    .collect(),
            ),
            univs: self.univs.into_iter().map(at).collect(),
            includes: self.includes.into_iter().map(at).collect(),
            omits: self.omits.into_iter().map(at).collect(),
            active: super::local_entries::LocalEntries::of_module(
                self.active.into_iter().map(at).collect(),
            ),
            instance_scope: super::local_entries::LocalEntries::of_module(
                self.instance_scope
                    .into_iter()
                    .map(|(after, action)| crate::info::InstanceScopeEvent {
                        after,
                        action: match action {
                            BranchInstanceAction::Open(n) => InstanceScopeAction::Open(at(n)),
                            BranchInstanceAction::Local(n, priority) => {
                                InstanceScopeAction::Local(at(n), priority)
                            }
                            BranchInstanceAction::Erase(n) => InstanceScopeAction::Erase(at(n)),
                            BranchInstanceAction::View {
                                leaves,
                                opened,
                                closed,
                                erased,
                                restored,
                            } => InstanceScopeAction::View(Rc::new(
                                crate::info::InstanceViewChange {
                                    leaves: leaves
                                        .into_iter()
                                        .map(|(keys, values)| crate::info::InstanceLeafChange {
                                            keys,
                                            values: values
                                                .into_iter()
                                                .map(|(n, priority, path)| (at(n), priority, path))
                                                .collect(),
                                        })
                                        .collect(),
                                    opened: opened.into_iter().map(at).collect(),
                                    closed: closed.into_iter().map(at).collect(),
                                    erased: erased.into_iter().map(at).collect(),
                                    restored: restored.into_iter().map(at).collect(),
                                },
                            )),
                        },
                    })
                    .collect(),
            ),
            unification_hint_scope: super::local_entries::LocalEntries::of_module(
                self.hint_scope
                    .into_iter()
                    .map(|(after, action)| crate::info::UnificationHintScope {
                        after,
                        action: match action {
                            BranchHintAction::Open(n) => UnificationHintAction::Open(at(n)),
                            BranchHintAction::View { entries, active } => {
                                UnificationHintAction::View(Rc::new(
                                    crate::info::UnificationHintView {
                                        entries: entries
                                            .into_iter()
                                            .map(|(n, keys)| (at(n), keys))
                                            .collect(),
                                        active: active.into_iter().map(at).collect(),
                                    },
                                ))
                            }
                        },
                    })
                    .collect(),
            ),
            red_scope: super::local_entries::LocalEntries::of_module(
                self.red_scope
                    .into_iter()
                    .map(|(after, change)| crate::info::RedScopeEvent {
                        after,
                        change: match change {
                            BranchRedChange::Open(n) => crate::info::RedScopeChange::Open(at(n)),
                            BranchRedChange::Local(n, red) => {
                                crate::info::RedScopeChange::Local(at(n), red)
                            }
                        },
                    })
                    .collect(),
            ),
            simp_depth: self.simp_depth,
            expose: self.expose,
            meta: self.meta,
            noncomputable: self.noncomputable,
            public: self.public,
            var_decls: self.var_decls.into_iter().map(|s| s.replay(st)).collect(),
            var_uids: self.var_uids.into_iter().map(at).collect(),
            vars: self
                .vars
                .into_iter()
                .map(|var| super::decl::Var {
                    name: at(var.name),
                    uid: at(var.uid),
                    bi: var.bi,
                    ty: var.ty.replay(st),
                    anonymous: var.anonymous,
                    tactic: var.tactic.map(|(i, tac)| (i, tac.replay(st))),
                })
                .collect(),
            options,
            ..Scope::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::decl::Var;
    use crate::expr::BI;

    #[test]
    fn native_scope_crosses_a_store() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchNativeScope>();
        assert_send::<BranchExtensionScope>();
        let mut source = Store::empty();
        let ns = source.names.of("Proof.Scope");
        let opened = source.names.of("Std.Data");
        let var = source.names.of("x");
        let mut scope = Scope {
            ns,
            opens: Rc::new(vec![OpenDecl::Simple(opened, vec![var])]),
            univs: vec![source.names.of("u")],
            includes: vec![var],
            active: super::super::local_entries::LocalEntries::of_module(vec![opened]),
            instance_scope: super::super::local_entries::LocalEntries::of_module(vec![
                crate::info::InstanceScopeEvent {
                    after: 0,
                    action: InstanceScopeAction::Open(opened),
                },
            ]),
            unification_hint_scope: super::super::local_entries::LocalEntries::of_module(vec![
                crate::info::UnificationHintScope {
                    after: 0,
                    action: UnificationHintAction::Open(opened),
                },
            ]),
            red_scope: super::super::local_entries::LocalEntries::of_module(vec![
                crate::info::RedScopeEvent {
                    after: 0,
                    change: crate::info::RedScopeChange::Open(opened),
                },
            ]),
            expose: true,
            public: true,
            var_decls: vec![Syntax::ident(var)],
            var_uids: vec![var],
            vars: vec![Var {
                name: var,
                uid: var,
                bi: BI::Default,
                ty: Syntax::ident(var),
                anonymous: false,
                tactic: None,
            }],
            ..Scope::default()
        };
        let source_info = crate::info::Info::default();
        let packet =
            BranchNativeScope::capture(&scope, &source, &source_info, &Arc::from("")).unwrap();
        let mut worker = Store::empty();
        worker.names.of("unrelated");
        let worker_info = crate::info::Info::default();
        let replayed = packet.replay(&mut worker, &worker_info, Default::default());
        assert_eq!(worker.names.display(replayed.ns), "Proof.Scope");
        assert_eq!(worker.names.display(replayed.univs[0]), "u");
        assert_eq!(worker.names.display(replayed.vars[0].name), "x");
        assert!(replayed.expose && replayed.public);
        assert_eq!(replayed.opens.len(), 1);
        assert!(
            matches!(replayed.instance_scope[0].action, InstanceScopeAction::Open(n) if worker.names.display(n) == "Std.Data")
        );
        assert!(
            matches!(replayed.unification_hint_scope[0].action, UnificationHintAction::Open(n) if worker.names.display(n) == "Std.Data")
        );
        assert!(
            matches!(replayed.red_scope[0].change, crate::info::RedScopeChange::Open(n) if worker.names.display(n) == "Std.Data")
        );
        scope.local_ext.push(
            crate::info::ExtEntry {
                name: var,
                prio: 0,
                keys: Vec::new(),
                scope: None,
            },
            crate::record::MODULE_LAYER,
        );
        assert!(BranchNativeScope::capture(&scope, &source, &source_info, &Arc::from("")).is_err());

        let ops = [
            ScopeOp::Push,
            ScopeOp::Activate(opened),
            ScopeOp::DelimitsLocal(2),
            ScopeOp::Pop,
        ];
        let packet = BranchExtensionScope::capture(&source, &ops);
        let replayed = packet.replay(&mut worker);
        assert!(
            matches!(replayed.as_slice(), [ScopeOp::Push, ScopeOp::Activate(n), ScopeOp::DelimitsLocal(2), ScopeOp::Pop]
            if worker.names.display(*n) == "Std.Data")
        );
    }
}
