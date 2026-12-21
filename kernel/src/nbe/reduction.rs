//! Checkpoints for an outer weak-head reduction.
use super::*;

/// Admission only chooses whether to checkpoint an ordinary WHNF call. Learning
/// a head or disarming it after a miss never supplies a result, cached verdict
/// or error. Either checkpoint choice must be valid for the same input.
pub(super) struct Admission {
    pub(super) head: Option<Name>,
    pub(super) observe_at: usize,
}

impl Admission {
    pub(super) fn new(entry_values: usize) -> Self {
        Self {
            head: None,
            observe_at: entry_values.saturating_add(128 * 1024),
        }
    }
}

/// The latest successful evaluation at this hash position. Stored IDs are valid
/// until the surrounding reduction commits or restores its checkpoint.
#[derive(Clone, Copy)]
pub(super) struct Evaluation {
    env: EnvId,
    expr: Expr,
    value: V,
}

const WINDOW_BITS: u32 = 16;

/// Every semantic ID held by a caller or an outer frame precedes this checkpoint.
/// Immutable value, spine and environment edges point into the prefix they were
/// created in. The mutable edges are slot observations, pruning hints and the
/// interning and checking caches below, including the engine's local caches.
/// Reuse of suffix IDs is safe only after restoring all of those roots and
/// checking that the successful result is itself in the old prefix.
pub(super) struct ReductionCheckpoint {
    #[cfg(any(debug_assertions, test))]
    terms: crate::term::TermsCheckpoint,
    vals: Vec<Slot>,
    spines: usize,
    spine_args: usize,
    envs: Vec<EnvNode>,
    frame_values: usize,
    frame_ids: EnvIndex,
    exact_vars: FxHashMap<Expr, Vec<u32>>,
    sparse_envs: FxHashMap<(u32, Vec<(u32, V)>), EnvId>,
    sparse_keys: Table<EnvId>,
    complete_envs: Table<()>,
    sparse_bytes: usize,
    nats: usize,
    nats_bytes: usize,
    nat_ids: FxHashMap<Arc<BigUint>, V>,
    substs: usize,
    locals: usize,
    neus: NeuIndex,
    heads: Table<V>,
    vars: Table<V>,
    sorts: Table<V>,
    extended: EnvIndex,
    subst_ids: Table<u32>,
    local_ids: FxHashMap<(u32, u32, Expr, Option<Expr>), V>,
    literals: FxHashMap<Expr, V>,
    subst_levels: Table<Level>,
    subst_lists: Table<List>,
    eval: Table<V>,
    consts: Table<V>,
    const_infer: Table<(V, List, u32)>,
    const_subst_lists: Table<List>,
    const_types: FxHashMap<(Name, List), V>,
    unfolded: FxHashMap<(Name, List), V>,
    rules: FxHashMap<(Name, Expr, u32), V>,
    infer: Table<(V, u32)>,
    types: FxHashMap<V, V>,
    checked: Table<V>,
    props: FxHashMap<V, bool>,
    closed: Vec<Option<bool>>,
    equal: [Table<()>; 2],
    unequal: [Table<()>; 2],
    incongruent: [Table<()>; 2],
    local_infer: Table<V>,
    local_eval: Table<V>,
    local_values: Vec<Option<V>>,
}

impl ReductionCheckpoint {
    pub(super) fn new(en: &Engine<'_>) -> Self {
        // Levels, level lists and syntax-only facts keep their stable IDs on
        // either outcome. Classify every Store field here when the store changes.
        let Store {
            u: _,
            level_eqs: _,
            imported: _,
            vals,
            spines,
            spine_args,
            envs,
            frame_values,
            frame_ids,
            pruned_cache: _,
            exact_vars,
            sparse_envs,
            sparse_keys,
            complete_envs,
            sparse_bytes,
            lists: _,
            lists_bytes: _,
            list1: _,
            list2: _,
            list_ids: _,
            nats,
            nats_bytes,
            nat_ids,
            substs,
            locals,
            neus,
            heads,
            vars,
            insts: _,
            sorts,
            prop_val: _,
            extended,
            subst_ids,
            local_ids,
            context: _,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists: _,
            const_subst_lists,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes: _,
            last_scope: _,
            native: _,
            signatures: _,
            generation: _,
            verdict_known: _,
        } = &en.s;
        Self {
            #[cfg(any(debug_assertions, test))]
            terms: en.t.checkpoint(),
            vals: vals.clone(),
            spines: spines.len(),
            spine_args: spine_args.len(),
            envs: envs.clone(),
            frame_values: frame_values.len(),
            frame_ids: frame_ids.clone(),
            exact_vars: exact_vars.clone(),
            sparse_envs: sparse_envs.clone(),
            sparse_keys: sparse_keys.clone(),
            complete_envs: complete_envs.clone(),
            sparse_bytes: *sparse_bytes,
            nats: nats.len(),
            nats_bytes: *nats_bytes,
            nat_ids: nat_ids.clone(),
            substs: substs.len(),
            locals: locals.len(),
            neus: neus.clone(),
            heads: heads.clone(),
            vars: vars.clone(),
            sorts: sorts.clone(),
            extended: extended.clone(),
            subst_ids: subst_ids.clone(),
            local_ids: local_ids.clone(),
            literals: literals.clone(),
            subst_levels: subst_levels.clone(),
            subst_lists: subst_lists.clone(),
            eval: eval.clone(),
            consts: consts.clone(),
            const_infer: const_infer.clone(),
            const_subst_lists: const_subst_lists.clone(),
            const_types: const_types.clone(),
            unfolded: unfolded.clone(),
            rules: rules.clone(),
            infer: infer.clone(),
            types: types.clone(),
            checked: checked.clone(),
            props: props.clone(),
            closed: closed.clone(),
            equal: equal.clone(),
            unequal: unequal.clone(),
            incongruent: incongruent.clone(),
            local_infer: en.local_infer.clone(),
            local_eval: en.local_eval.clone(),
            local_values: en.local_values.clone(),
        }
    }

    pub(super) fn restore(mut self, en: &mut Engine<'_>, input: V, output: V) {
        debug_assert!((input.0 as usize) < self.vals.len());
        debug_assert!(
            (output.0 as usize) < self.vals.len(),
            "reduction result escapes its checkpoint"
        );
        let s = &mut en.s;
        self.neus.match_capacity(&s.neus, |id| {
            neu_hash_of(&self.vals, &s.spines, &s.spine_args, id)
        });
        self.eval.match_capacity(&s.eval);
        self.extended.match_capacity(&s.extended, |id| {
            let env = self.envs[id.0 as usize];
            binding_hash(env.parent, env.value)
        });
        self.frame_ids.match_capacity(&s.frame_ids, |id| {
            env_frame_hash(&self.envs, &s.frame_values, id)
        });
        s.vals.truncate(self.vals.len());
        s.vals.copy_from_slice(&self.vals);
        s.spines.truncate(self.spines);
        s.spine_args.truncate(self.spine_args);
        s.envs.truncate(self.envs.len());
        s.envs.copy_from_slice(&self.envs);
        s.frame_values.truncate(self.frame_values);
        s.frame_ids = self.frame_ids;
        s.pruned_cache.clear();
        s.exact_vars = self.exact_vars;
        s.sparse_envs = self.sparse_envs;
        s.sparse_keys = self.sparse_keys;
        s.complete_envs = self.complete_envs;
        s.sparse_bytes = self.sparse_bytes;
        s.nats.truncate(self.nats);
        s.nats_bytes = self.nats_bytes;
        s.nat_ids = self.nat_ids;
        s.substs.truncate(self.substs);
        s.locals.truncate(self.locals);
        s.neus = self.neus;
        s.heads = self.heads;
        s.vars = self.vars;
        s.insts.clear();
        s.sorts = self.sorts;
        s.prop_val = UNUSED;
        s.extended = self.extended;
        s.subst_ids = self.subst_ids;
        s.local_ids = self.local_ids;
        s.literals = self.literals;
        s.subst_levels = self.subst_levels;
        s.subst_lists = self.subst_lists;
        s.eval = self.eval;
        s.consts = self.consts;
        s.const_infer = self.const_infer;
        s.const_subst_lists = self.const_subst_lists;
        s.const_types = self.const_types;
        s.unfolded = self.unfolded;
        s.rules = self.rules;
        s.infer = self.infer;
        s.types = self.types;
        s.checked = self.checked;
        s.props = self.props;
        s.closed = self.closed;
        s.equal = self.equal;
        s.unequal = self.unequal;
        s.incongruent = self.incongruent;
        en.local_infer = self.local_infer;
        en.local_eval = self.local_eval;
        en.local_values = self.local_values;
        // Both endpoints are live in the restored prefix.
        s.vals[input.0 as usize].whnf_or_domain = output.0;
        #[cfg(any(debug_assertions, test))]
        en.assert_reduction_roots(self.terms);
    }
}

impl Engine<'_> {
    /// Check all surviving semantic edges against the restored arenas. Expression
    /// and term-level universe nodes are append-only and WHNF does no read-back:
    /// even the original term roots remain exactly the pre-reduction prefix.
    #[cfg(any(debug_assertions, test))]
    fn assert_reduction_roots(&self, terms: crate::term::TermsCheckpoint) {
        assert_eq!(self.t.checkpoint(), terms);
        assert_eq!(self.first_trial_env, NONE);
        assert!(self.trial_evals.is_empty());
        let s = &self.s;
        let value = |v: V| (v.0 as usize) < s.vals.len();
        let env = |e: EnvId| (e.0 as usize) < s.envs.len();
        let expr = |e: Expr| (e as usize) < terms.storage.packed;
        let level = |l: Level| (l as usize) < s.u.levels.len();
        let list = |l: List| (l.0 as usize) < s.lists.len();
        let subst = |k: u32| k == NONE || (k as usize) < s.substs.len();
        for slot in &s.vals {
            assert!(slot.red >= STUCK || value(V(slot.red)));
            assert!(slot.whnf_or_domain == NONE || value(V(slot.whnf_or_domain)));
            assert!(match slot.val {
                // Check every slot, independently of who returned it or whether it is interned.
                Val::Nat(i) => (i as usize) < s.nats.len(),
                Val::Neutral(head, spine) =>
                    (spine as usize) < s.spines.len()
                        && match head {
                            Head::Var(_, ty) => value(ty),
                            Head::Local(i) => (i as usize) < s.locals.len(),
                            Head::Let(val, ty) => value(val) && value(ty),
                            Head::Proj(_, _, r) => value(r),
                            Head::Stuck(f) => value(f),
                            Head::Const(_, l, _) => list(l),
                        },
                Val::Lam(d, e, b) | Val::Pi(d, e, b) => expr(d) && env(e) && expr(b),
                Val::LamType(d, e, b) => value(d) && env(e) && expr(b),
                Val::Sort(l) => level(l),
                Val::Str(e) => expr(e),
                Val::Unused => true,
            });
        }
        for n in &s.envs {
            assert!(env(n.parent) && env(n.pruned) && subst(n.subst));
            if n.is_cons() {
                assert!(env(n.base_env()));
                assert!(value(n.value));
            } else if n.is_dense() {
                assert_eq!(n.link & ENV_PRUNED, 0);
                let start = n.frame_start() as usize;
                assert!(start <= s.frame_values.len());
                assert!((n.len as usize) <= s.frame_values.len() - start);
            } else if n.presence.is_power_of_two() {
                assert!(value(n.value));
            } else {
                let start = n.frame_start() as usize;
                assert!(start <= s.frame_values.len());
                assert!(n.presence.count_ones() as usize <= s.frame_values.len() - start);
            }
        }
        assert!(s.frame_values.iter().copied().all(value));
        assert!(
            s.spines
                .iter()
                .all(|n| (n.start as usize) + (n.len as usize) <= s.spine_args.len())
        );
        assert!(s.spine_args.iter().copied().all(value));
        assert!(s.substs.iter().all(|x| env(x.root) && list(x.levels)));
        assert!(
            s.locals
                .iter()
                .all(|x| value(x.ty) && value(x.head) && x.value.is_none_or(expr))
        );
        assert!(s.nat_ids.iter().all(|(n,&v)| value(v) && matches!(s.vals[v.0 as usize].val, Val::Nat(i) if Arc::ptr_eq(&s.nats[i as usize], n))));
        assert_eq!(s.nats_bytes, s.expected_nats_bytes());

        // These tables keep additions made during WHNF. Their payloads belong to
        // the stable level/list and frozen syntax domains. Scopes, signatures
        // and arithmetic authorizations carry only names, flags, ordinals and masks.
        assert!(s.level_eqs.keys().all(|&(a, b)| level(a) && level(b)));
        assert!(
            s.imported
                .all_entries(|_, a, b| (a as usize) < terms.levels && level(b))
        );
        assert!(s.lists.iter().all(|ls| ls.iter().copied().all(level)));
        assert!(
            s.list_ids
                .iter()
                .all(|(ls, &l)| list(l) && ls == &s.lists[l.0 as usize])
        );
        assert!(s.const_lists.all_entries(|_, e, l| expr(e) && list(l)));
        assert!(
            s.const_subst_lists
                .all_entries(|k, e, l| subst(k) && expr(e) && list(l))
        );
        assert!(
            self.locals
                .iter()
                .all(|&(ty, e)| expr(ty) && e.is_none_or(expr))
        );
        assert!(self.local_binders.iter().all(|&(_, e)| expr(e)));

        // A packed key can hold a semantic ID on either side.
        let ev = |e, t, v| env(EnvId(e)) && expr(t) && value(v);
        assert!(
            s.eval.all_entries(ev)
                && self.local_eval.all_entries(ev)
                && self.local_infer.all_entries(ev)
        );
        assert!(self.local_values.iter().flatten().copied().all(value));
        assert!(s.neus.ids_below(s.vals.len()));
        assert!(s.extended.ids_below(s.envs.len()) && s.frame_ids.ids_below(s.envs.len()));
        assert!(
            s.sparse_keys
                .all_entries(|e, t, v| env(EnvId(e)) && expr(t) && env(v))
        );
        assert!(s.complete_envs.all_entries(|_, e, _| env(EnvId(e))));
        assert!(
            s.sparse_envs
                .iter()
                .all(|((k, vs), &e)| subst(*k) && env(e) && vs.iter().all(|&(_, v)| value(v)))
        );
        assert!(s.heads.all_entries(|_, l, v| list(List(l)) && value(v)));
        assert!(s.vars.all_entries(|_, t, v| value(V(t)) && value(v)));
        assert!(s.sorts.all_entries(|_, l, v| level(l) && value(v)));
        assert!(s.subst_ids.all_entries(|_, l, k| list(List(l)) && subst(k)));
        assert!(
            s.local_ids
                .iter()
                .all(|(&(_, _, t, e), &v)| expr(t) && e.is_none_or(expr) && value(v))
        );
        assert!(s.literals.iter().all(|(&e, &v)| expr(e) && value(v)));
        assert!(
            s.subst_levels
                .all_entries(|k, l, r| subst(k) && level(l) && level(r))
        );
        assert!(
            s.subst_lists
                .all_entries(|k, l, r| subst(k) && list(List(l)) && list(r))
        );
        assert!(
            s.consts
                .all_entries(|k, e, v| subst(k) && expr(e) && value(v))
        );
        assert!(
            s.const_infer
                .all_entries(|k, e, (v, l, _)| subst(k) && expr(e) && value(v) && list(l))
        );
        for table in [&s.const_types, &s.unfolded] {
            assert!(table.iter().all(|(&(_, l), &v)| list(l) && value(v)));
        }
        assert!(
            s.rules
                .iter()
                .all(|(&(_, e, l), &v)| expr(e) && list(List(l)) && value(v))
        );
        assert!(s.infer.all_entries(|e, t, (v, _)| ev(e, t, v)));
        assert!(s.types.iter().all(|(&a, &b)| value(a) && value(b)));
        assert!(s.checked.all_entries(|v, _, t| value(V(v)) && value(t)));
        assert!(s.props.keys().copied().all(value) && s.closed.len() <= s.vals.len());
        for table in s.equal.iter().chain(&s.unequal).chain(&s.incongruent) {
            assert!(table.all_entries(|a, b, _| value(V(a)) && value(V(b))));
        }
    }

    /// Execute the ordinary reduction with its usual exact interning and caches.
    /// A fresh result or a diagnostic can name suffix objects, so it commits
    /// the whole reduction. An old result can retain just the input's WHNF stamp.
    #[cold]
    pub(super) fn scoped_whnf(&mut self, v: V) -> Result<V> {
        debug_assert!(self.in_whnf && self.probe.is_none());
        let checkpoint = ReductionCheckpoint::new(self);
        self.first_trial_env = id(self.s.envs.len());
        self.trial_evals.resize(
            1 << WINDOW_BITS,
            Evaluation {
                env: EnvId(NONE),
                expr: 0,
                value: UNUSED,
            },
        );
        let result = self.whnf_walk(v, false);
        if !self.can_reclaim(checkpoint.vals.len(), &result) {
            self.admission.head = None;
        }
        self.first_trial_env = NONE;
        // A local created during the reduction keeps its row: a derivation of the
        // old result may have materialized it, so only local-free regions roll back.
        if let Ok(out) = &result
            && (out.0 as usize) < checkpoint.vals.len()
            && self.s.locals.len() == checkpoint.locals
        {
            self.trial_evals.clear();
            checkpoint.restore(self, v, *out);
        } else {
            for entry in self.trial_evals.drain(..) {
                if entry.env.0 != NONE {
                    self.s
                        .eval
                        .insert(pack(entry.env.0, entry.expr), entry.value);
                }
            }
        }
        result
    }

    /// New environments cannot hit the evaluation memo's pre-region rows.
    /// A collision forgets a successful evaluation. An exact key remains
    /// necessary for every hit; applications and environments still intern normally.
    pub(super) fn scoped_eval(&mut self, env: EnvId, expr: Expr, p: PackedNode) -> Result<V> {
        let hash = pack(env.0, expr).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let i = (hash >> (64 - WINDOW_BITS)) as usize;
        let entry = self.trial_evals[i];
        if entry.env == env && entry.expr == expr {
            return Ok(entry.value);
        }
        let value = self.guarded(|en| en.eval_compound(env, p))?;
        self.trial_evals[i] = Evaluation { env, expr, value };
        Ok(value)
    }
}

#[cfg(test)]
include!("../../tests/unit/nbe/reduction.rs");
