//! Declaration-local native context carried with an asynchronous body.
use super::{
    Ctx, CtxNode, Delayed, FVarDecl, LMVarDecl, LMVarOrder, LocalKind, MKind, MVarDecl, Meta,
};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::expr::{BI, Expr};
use crate::level::Level;
use crate::name::Name;
use rustc_hash::FxHashMap;

struct Roots {
    values: TermRoots,
}

impl Roots {
    fn new(values: TermRoots) -> Self {
        Self { values }
    }
    fn name(&mut self, name: Name) -> u32 {
        let index = self.values.names.len() as u32;
        self.values.names.push(name);
        index
    }
    fn expr(&mut self, expr: Expr) -> u32 {
        let index = self.values.exprs.len() as u32;
        self.values.exprs.push(expr);
        index
    }
    fn level(&mut self, level: Level) -> u32 {
        let index = self.values.levels.len() as u32;
        self.values.levels.push(level);
        index
    }
}

struct FreeVar {
    name: u32,
    ty: u32,
    val: Option<u32>,
    bi: BI,
    nondep: bool,
    home: Ctx,
    inst_class: Option<u32>,
    kind: FreeVarKind,
}

enum FreeVarKind {
    Default,
    ImplDetail,
    AuxDecl(Option<u32>),
}

struct MetaVar {
    ty: u32,
    lctx: Ctx,
    kind: MKind,
    depth: u32,
    user_name: u32,
    num_scope_args: u32,
    instance_typed: bool,
}

/// The local native state a proof branch reads, with every store handle in one term packet.
/// IDs of free variables, metavariables and context nodes are kept because expressions refer to them by number.
pub(crate) struct BranchContext {
    terms: BranchTerms,
    body_names: usize,
    body_levels: usize,
    body_exprs: usize,
    fvars: Vec<FreeVar>,
    ctx_nodes: Vec<(u32, u32, Ctx, u32, Ctx, Ctx, Ctx)>,
    ctx_names: Vec<(u32, Vec<(u32, u32)>)>,
    ctx_bis: Vec<(u32, BI)>,
    lctx: Ctx,
    mvars: Vec<MetaVar>,
    user_names: Vec<(u32, u32)>,
    massign: Vec<Option<u32>>,
    dassign: Vec<(u32, Delayed)>,
    lmvars: Vec<(u32, u32, u32)>,
    lassign: Vec<Option<u32>>,
    fvar_alias: FxHashMap<u32, u32>,
}

impl BranchContext {
    #[cfg(test)]
    pub(crate) fn capture(m: &Meta, body: TermRoots) -> Self {
        Self::capture_with(m, body, BranchTerms::capture)
    }

    pub(crate) fn publish(m: &Meta, body: TermRoots) -> Self {
        Self::capture_with(m, body, BranchTerms::relative)
    }

    fn capture_with(m: &Meta, body: TermRoots, packet: fn(&crate::env::Store, &TermRoots) -> BranchTerms) -> Self {
        let body_names = body.names.len();
        let body_levels = body.levels.len();
        let body_exprs = body.exprs.len();
        let mut roots = Roots::new(body);
        let fvars = m
            .fvars
            .iter()
            .skip(1)
            .map(|d| FreeVar {
                name: roots.name(d.name),
                ty: roots.expr(d.ty),
                val: d.val.map(|e| roots.expr(e)),
                bi: d.bi,
                nondep: d.nondep,
                home: d.home,
                inst_class: d.inst_class.map(|n| roots.name(n)),
                kind: match d.kind {
                    LocalKind::Default => FreeVarKind::Default,
                    LocalKind::ImplDetail => FreeVarKind::ImplDetail,
                    LocalKind::AuxDecl(name) => FreeVarKind::AuxDecl(name.map(|n| roots.name(n))),
                },
            })
            .collect();
        let ctx_nodes = m
            .ctx_nodes
            .iter()
            .map(|n| {
                (
                    n.fvar,
                    roots.name(n.name),
                    n.prev,
                    n.len,
                    n.last_inst,
                    n.run,
                    n.jump,
                )
            })
            .collect();
        let ctx_names = m
            .ctx_names
            .iter()
            .map(|(&ctx, names)| {
                (
                    ctx,
                    names
                        .iter()
                        .map(|(&name, &fvar)| (roots.name(name), fvar))
                        .collect(),
                )
            })
            .collect();
        let ctx_bis = m.ctx_bis.iter().map(|(&ctx, &bi)| (ctx, bi)).collect();
        let mvars = m
            .mvars
            .iter()
            .map(|d| MetaVar {
                ty: roots.expr(d.ty),
                lctx: d.lctx,
                kind: d.kind,
                depth: d.depth,
                user_name: roots.name(d.user_name),
                num_scope_args: d.num_scope_args,
                instance_typed: d.instance_typed,
            })
            .collect();
        let user_names = m
            .user_names
            .iter()
            .map(|(&name, &id)| (roots.name(name), id))
            .collect();
        let massign = m.massign.iter().map(|e| e.map(|e| roots.expr(e))).collect();
        let dassign = m.dassign.iter().map(|(&id, d)| (id, d.clone())).collect();
        let lmvars = m
            .lmvars
            .iter()
            .map(|d| {
                (
                    d.depth,
                    d.order.created_after,
                    roots.name(d.order.lean_name),
                )
            })
            .collect();
        let lassign = m
            .lassign
            .iter()
            .map(|l| l.map(|l| roots.level(l)))
            .collect();
        let terms = packet(&m.st, &roots.values);
        Self {
            terms,
            body_names,
            body_levels,
            body_exprs,
            fvars,
            ctx_nodes,
            ctx_names,
            ctx_bis,
            lctx: m.lctx,
            mvars,
            user_names,
            massign,
            dassign,
            lmvars,
            lassign,
            fvar_alias: m.st.fvar_alias.clone(),
        }
    }

    /// Install the context in a fresh branch Meta and return its body roots in capture order.
    pub(crate) fn replay(&self, m: &mut Meta) -> TermRoots {
        assert_eq!(m.fvars.len(), 1, "branch context needs a fresh Meta");
        assert_eq!(m.ctx_nodes.len(), 1, "branch context needs a fresh Meta");
        assert!(
            m.mvars.is_empty() && m.lmvars.is_empty(),
            "branch context needs a fresh Meta"
        );
        let roots = self.terms.replay(&mut m.st);
        // FVar IDs survive replay, but their expression nodes have indices in the receiving store.
        m.st.clear_fvar_aliases();
        for (&alias, &root) in &self.fvar_alias {
            m.st.add_fvar_alias(alias, root);
        }
        let names = &roots.names;
        let exprs = &roots.exprs;
        let levels = &roots.levels;
        m.fvars.truncate(1);
        m.fvars.extend(
            self.fvars
                .iter()
                .map(|d| FVarDecl {
                    name: names[d.name as usize],
                    ty: exprs[d.ty as usize],
                    val: d.val.map(|i| exprs[i as usize]),
                    bi: d.bi,
                    nondep: d.nondep,
                    home: d.home,
                    inst_class: d.inst_class.map(|n| names[n as usize]),
                    kind: match d.kind {
                        FreeVarKind::Default => LocalKind::Default,
                        FreeVarKind::ImplDetail => LocalKind::ImplDetail,
                        FreeVarKind::AuxDecl(name) => {
                            LocalKind::AuxDecl(name.map(|i| names[i as usize]))
                        }
                    },
                }),
        );
        // Aliases are indexed by local variable id, but their bounds
        // refer to expression slots. Recompute the latter in this store.
        m.st.clear_fvar_aliases();
        for (&alias, &root) in &self.fvar_alias {
            m.st.add_fvar_alias(alias, root);
        }
        m.clear_ctx_membership();
        let mut ctx_nodes: Vec<CtxNode> = Vec::with_capacity(self.ctx_nodes.len());
        let mut custom_inst_ctxs = rustc_hash::FxHashSet::default();
        for (i, (fvar, name, prev, len, last_inst, run, jump)) in self.ctx_nodes.iter().copied().enumerate() {
            let max_root = if i == 0 {
                0
            } else {
                if (last_inst == Ctx(i as u32)) != m.fvars[fvar as usize].inst_class.is_some()
                    || custom_inst_ctxs.contains(&prev.0)
                {
                    custom_inst_ctxs.insert(i as u32);
                }
                ctx_nodes[prev.0 as usize].max_root.max(m.st.fvar_root(fvar))
            };
            ctx_nodes.push(CtxNode {
                fvar,
                name: names[name as usize],
                prev,
                len,
                last_inst,
                run,
                jump,
                max_root,
            });
        }
        m.ctx_nodes = ctx_nodes;
        m.custom_inst_ctxs = custom_inst_ctxs;
        m.ctx_names = self
            .ctx_names
            .iter()
            .map(|&(ctx, ref values)| {
                (
                    ctx,
                    values
                        .iter().copied()
                        .map(|(name, fvar)| (names[name as usize], fvar))
                        .collect(),
                )
            })
            .collect();
        m.ctx_bis = self.ctx_bis.iter().copied().collect();
        m.lctx = self.lctx;
        m.mvars = self
            .mvars
            .iter()
            .map(|d| MVarDecl {
                ty: exprs[d.ty as usize],
                lctx: d.lctx,
                kind: d.kind,
                depth: d.depth,
                user_name: names[d.user_name as usize],
                num_scope_args: d.num_scope_args,
                instance_typed: d.instance_typed,
            })
            .collect();
        m.user_names = self
            .user_names
            .iter().copied()
            .map(|(name, id)| (names[name as usize], id))
            .collect();
        m.massign = self
            .massign
            .iter().copied()
            .map(|e| e.map(|i| exprs[i as usize]))
            .collect();
        m.dassign = self.dassign.iter().cloned().collect();
        m.lmvars = self
            .lmvars
            .iter().copied()
            .map(|(depth, created_after, lean_name)| LMVarDecl {
                depth,
                order: LMVarOrder {
                    created_after,
                    lean_name: names[lean_name as usize],
                },
            })
            .collect();
        m.lassign = self
            .lassign
            .iter().copied()
            .map(|l| l.map(|i| levels[i as usize]))
            .collect();
        m.assign_epoch += 1;
        m.delayed_wb_epoch += 1;
        m.last_lassign_change = m.imv_epoch();
        m.delayed_wb_prev.clear();
        m.wb_prev_undo.clear();
        m.compressed_from.clear();
        let ep = m.assign_epoch;
        m.massign_epoch = (0..m.massign.len())
            .map(|i| if m.massign[i].is_some() || m.dassign.contains_key(&(i as u32)) { ep } else { 0 })
            .collect();
        m.lassign_epoch = m.lassign.iter().map(|l| if l.is_some() { ep } else { 0 }).collect();
        m.clear_ctx_membership();
        TermRoots {
            names: roots.names.into_iter().take(self.body_names).collect(),
            levels: roots.levels.into_iter().take(self.body_levels).collect(),
            exprs: roots.exprs.into_iter().take(self.body_exprs).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::expr::E;
    use crate::info::Info;
    use crate::level::LNode;

    fn meta() -> Meta {
        Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())
    }

    #[test]
    fn replay_uses_the_receiving_stores_free_variable_indices() {
        let mut source = meta();
        let name = source.n("x");
        let ty = source.st.sort(Level(0));
        // The packet omits open terms from an unrelated context.
        let other = source.n("other");
        for _ in 0..16 {
            source.push_local(other, ty, None, BI::Default, false);
        }
        source.lctx = Ctx(0);
        let root = source.push_local(name, ty, None, BI::Default, false);
        let id = source.fvar_id(root);
        let original = source.lctx;
        source.lctx = Ctx(0);
        let alias = source.push_local_alias(original, id, ty, None, false);
        let changed = source.lctx;
        let body = TermRoots {
            names: vec![],
            levels: vec![],
            exprs: vec![alias, root],
        };
        let packet = BranchContext::capture(&source, body);
        let mut target = meta();
        let roots = packet.replay(&mut target);
        assert!(roots.exprs[1].0 < root.0);
        let (alias, root) = (roots.exprs[0], roots.exprs[1]);

        assert_eq!(target.fvars_in_context(original, alias), root);
        assert_eq!(target.fvars_in_context(changed, root), alias);
        let abstracted = target.abstract_fvars_newer(alias, &[id]);
        assert_eq!(target.st.get(abstracted), E::BVar(0));
    }

    #[test]
    fn alias_bounds_use_the_receiving_store() {
        let mut source = meta();
        for i in 0..100 { source.st.mk(E::Nat(i)); }
        let ty = source.st.mk(E::Sort(Level(0)));
        let x = source.push_local(Name::ANON, ty, None, BI::Default, false);
        let y = source.push_local(Name::ANON, ty, None, BI::Default, false);
        let (root, alias) = (source.fvar_id(x), source.fvar_id(y));
        source.st.add_fvar_alias(alias, root);
        let body = TermRoots { exprs: vec![y], ..Default::default() };
        let packet = BranchContext::capture(&source, body);
        let mut target = meta();
        let y = packet.replay(&mut target).exprs[0];
        let bound = target.abstract_fvars_newer(y, &[root]);
        assert_eq!(target.st.get(bound), E::BVar(0));
    }

    #[test]
    fn branch_context_round_trip_between_stores() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchContext>();
        let mut source = meta();
        let name = source.st.names.of("branch.local");
        let renamed = source.st.names.of("branch.renamed");
        let mname = source.st.names.of("branch.goal");
        let type_name = source.st.names.of("Nat");
        let ty = source.st.cnst(type_name, &[]);
        let fvar = source.push_local(name, ty, None, BI::Default, false);
        let fvar_id = source.fvar_id(fvar);
        source.lctx = source.push_named(Ctx(0), fvar_id, renamed);
        let goal = source.new_mvar_in(ty, source.lctx, MKind::Natural, mname);
        let E::MVar(goal_id) = source.st.get(goal) else {
            unreachable!()
        };
        source.assign(goal_id, fvar);
        let level = source.new_lmvar();
        let level_id = match source.st.lv.get(level) {
            LNode::MVar(id) => id,
            _ => unreachable!(),
        };
        source.lassign_set(level_id, Level(0));
        let body = TermRoots {
            names: vec![name],
            levels: vec![level],
            exprs: vec![goal],
        };
        let packet = BranchContext::capture(&source, body);

        let mut target = meta();
        target.st.names.of("unrelated.name");
        target.st.mk(E::Nat(47));
        let copied = packet.replay(&mut target);
        assert_eq!(
            target.st.names.display(target.fdecl(fvar_id).name),
            "branch.local"
        );
        assert_eq!(
            target
                .st
                .names
                .display(target.ctx_nodes[target.lctx.0 as usize].name),
            "branch.renamed"
        );
        assert_eq!(
            target.st.names.display(target.mdecl(goal_id).user_name),
            "branch.goal"
        );
        assert_eq!(
            target.massign[goal_id as usize],
            Some(target.st.fvar(fvar_id))
        );
        assert_eq!(target.lassignment(level_id), Some(Level(0)));
        assert_eq!(target.st.get(copied.exprs[0]), E::MVar(goal_id));
        assert_eq!(target.st.names.display(copied.names[0]), "branch.local");
        assert_eq!(target.st.lv.get(copied.levels[0]), LNode::MVar(level_id));
    }
}
