impl IndexMap {
    fn dense_values(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.len());
        let mut i = 0usize;
        while i < self.identity {
            out.push(i as u32);
            i += 1;
        }
        out.extend_from_slice(&self.dense);
        out
    }
}

impl Input {
    /// Commit a single line if it matches the fast reader (used by unit tests).
    fn fast_line(&mut self, rest: &[u8]) -> Option<usize> {
        let mut c = Exact::new(rest);
        let step = if self.exprs.sparse.is_empty() {
            let next_ie = DecimalCounter::new(self.exprs.len());
            self.fast_compound(&mut c, &next_ie, self.recording_deps)
        } else {
            FastStep::TryOther
        };
        match step {
            FastStep::Committed(more) => Some(rest.len() - c.remaining().len() - usize::from(more)),
            FastStep::TryOther => {
                let mut name_buf = String::new();
                let (next, more) = self.fast_line_other(rest, true, true, &mut name_buf)?;
                Some(rest.len() - next.len() - usize::from(more))
            }
            FastStep::Reject => None,
        }
    }

    /// Check all queued jobs synchronously using a stack-local batch: all workers are joined and
    /// every term and environment lease is retired before returning.
    fn check_queued(&mut self, store_budget: usize) -> Result<()> {
        self.check_queued_with_order((store_budget, store_budget), false)
    }
}

impl CheckingBudget {
    fn fixed(bytes: usize) -> Self {
        Self::new(bytes, bytes)
    }
}

mod tests {
    use super::*;

    fn input_with(threads: usize) -> Input {
        Input::new(NonZeroUsize::new(threads).unwrap())
    }

    /// `reorder_jobs` schedules each job once, after the jobs whose constants its declaration uses, from tables of the
    /// jobs' names and the nodes their declarations reach.
    #[test]
    fn reordered_jobs_are_a_topological_permutation() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for k in 0..10_000u32 {
            input.t.node(Node::Nat(std::sync::Arc::new(k.into())));
        }
        let mut uses = Vec::new();
        let mut previous: Option<Name> = None;
        for k in 0..2 * REORDER_MIN_JOBS {
            let name = input.env.name(&format!("d{k}"));
            let value = match previous {
                Some(p) if k % 3 != 0 => {
                    uses.push((name, p));
                    input.t.constant(p, &[])
                }
                _ => identity,
            };
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: arrow }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            previous = Some(name);
        }
        let order = reorder_jobs(&input.jobs, &input.t);
        let mut seen = vec![false; input.jobs.len()];
        for &i in &order {
            assert!(!std::mem::replace(&mut seen[i], true), "job {i} scheduled twice");
        }
        assert!(seen.iter().all(|&s| s), "every job scheduled");
        let position: FxHashMap<Name, usize> = order.iter().enumerate().map(|(at, &i)| (input.jobs[i].decl.name, at)).collect();
        for (user, used) in uses {
            assert!(position[&used] < position[&user]);
        }
    }

    /// A dependency memo over a large store holds the pages of the nodes a module's declarations reach, not the store.
    /// A rollback forgets the marks made since its checkpoint.
    #[test]
    fn the_dependency_memo_is_sized_by_what_a_module_reaches() {
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for k in 0..100_000u32 {
            input.t.node(Node::Nat(std::sync::Arc::new(k.into())));
        }
        axiom_named(&mut input, "z", prop);
        assert!(input.dependencies.get(prop as usize));
        let checkpoint = input.checkpoint().unwrap();
        axiom_named(&mut input, "a", arrow);
        assert!(input.dependencies.get(arrow as usize));
        assert_eq!(input.dependencies.len(), input.t.node_len());
        assert_eq!(input.dependencies.pages_held(), 1);
        let twice = input.t.node(Node::Pi(arrow, arrow));
        axiom_named(&mut input, "b", twice);
        assert!(input.dependencies.get(twice as usize));
        assert_eq!(input.dependencies.pages_held(), 2);
        input.rollback(checkpoint).unwrap();
        assert!(!input.dependencies.get(arrow as usize) && input.dependencies.get(prop as usize));
        assert!(input.dependencies.pages_held() <= 2);
        axiom_named(&mut input, "a", arrow);
        assert!(input.dependencies.get(arrow as usize));
    }

    /// Universe-scope checks give the verdicts of `params_within` for levels made before the level masks' memo started
    /// and after it, and for a level made again at a handle a rollback freed.
    #[test]
    fn universe_masks_cover_levels_made_before_and_after_the_memo_started() {
        use crate::declaration::{Declaration, Signature};
        let mut input = input_with(1);
        let [u, v, w] = ["u", "v", "w"].map(|n| input.env.name(n));
        let lu = input.t.level(Univ::Param(u));
        let lv = input.t.level(Univ::Param(v));
        let max = input.t.level(Univ::Max(lu, lv));
        let sort_max = input.t.node(Node::Sort(max));
        let axiom = |input: &mut Input, name: &str, params: Vec<Name>, ty: Expr| {
            let name = input.env.name(name);
            input.declare(Declaration::Axiom { signature: Signature { name, params, ty }, unsafe_: false })
        };
        // A refused declaration fails its transaction: each is tried under a checkpoint rolled back after it.
        let refused = |input: &mut Input, name: &str, params: Vec<Name>, ty: Expr| {
            let checkpoint = input.checkpoint().unwrap();
            assert!(axiom(input, name, params, ty).is_err(), "{name} is refused");
            input.rollback(checkpoint).unwrap();
        };
        assert!(axiom(&mut input, "both", vec![u, v], sort_max).is_ok());
        refused(&mut input, "only_u", vec![u], sort_max);
        let checkpoint = input.checkpoint().unwrap();
        let lw = input.t.level(Univ::Param(w));
        let succ_w = input.t.level(Univ::Succ(lw));
        let sort_succ = input.t.node(Node::Sort(succ_w));
        assert!(axiom(&mut input, "w_in", vec![w], sort_succ).is_ok());
        refused(&mut input, "w_out", vec![u], sort_succ);
        input.rollback(checkpoint).unwrap();
        // The handle of `w` now names `succ u`: its mask is computed again, not read from before the rollback.
        let succ_u = input.t.level(Univ::Succ(lu));
        assert_eq!(succ_u, lw);
        let sort_succ_u = input.t.node(Node::Sort(succ_u));
        assert!(axiom(&mut input, "u_in", vec![u], sort_succ_u).is_ok());
        refused(&mut input, "u_out", vec![w], sort_succ_u);
    }

    #[test]
    fn universe_masks_handle_127_params_over_256_subsets_and_overflow_fallback() {
        use crate::declaration::{Declaration, Signature};
        let mut input = input_with(1);
        let params: Vec<Name> = (0..130).map(|i| input.env.name(&format!("up_{i}"))).collect();
        let sorts: Vec<Expr> = params
            .iter()
            .map(|&p| {
                let l = input.t.level(Univ::Param(p));
                input.t.node(Node::Sort(l))
            })
            .collect();
        // Exercise >256 distinct subsets within the 127-bit mask capacity.
        for mask in 1u32..=270 {
            let mut ps = Vec::new();
            let mut ty = sorts[0];
            for bit in 0..9 {
                if (mask & (1 << bit)) != 0 {
                    ps.push(params[bit]);
                    ty = sorts[bit];
                }
            }
            let name = input.env.name(&format!("sub_{mask}"));
            input
                .declare(Declaration::Axiom { signature: Signature { name, params: ps, ty }, unsafe_: false })
                .unwrap();
        }
        assert!(input.param_mask_table.len() > 256);
        // Exercise parameters 64..127 (inside u128 mask) and 127..130 (overflow fallback to inductive::params_within).
        for i in 9..130 {
            let name = input.env.name(&format!("p_{i}"));
            input
                .declare(Declaration::Axiom { signature: Signature { name, params: vec![params[i]], ty: sorts[i] }, unsafe_: false })
                .unwrap();
        }
        assert_eq!(input.level_param_ids.len(), 127);
        // Overflowed parameter (index 129) must still be rejected when not declared in `params`:
        // both when `params` itself contains an overflowed name (early fallback) and when all
        // declared `params` fit in `0..127` (exercising the `LEVEL_MASK_OVERFLOW` walk branch).
        let cp = input.checkpoint().unwrap();
        let bad = input.env.name("bad_overflow");
        assert!(input
            .declare(Declaration::Axiom { signature: Signature { name: bad, params: vec![params[128]], ty: sorts[129] }, unsafe_: false })
            .is_err());
        input.rollback(cp).unwrap();
        let cp = input.checkpoint().unwrap();
        let bad_walk = input.env.name("bad_overflow_walk");
        assert!(input
            .declare(Declaration::Axiom { signature: Signature { name: bad_walk, params: vec![params[0]], ty: sorts[129] }, unsafe_: false })
            .is_err());
        input.rollback(cp).unwrap();
    }

    #[test]
    fn params_within_fast_shrinks_shared_masks_and_rolls_back_on_error() {
        for flat in [false, true] {
            let mut input = input_with(1);
            input.recording_deps = flat;
            let u = input.env.name("u");
            let v = input.env.name("v");
            let w = input.env.name("w");
            let lu = input.t.level(Univ::Param(u));
            let su = input.t.node(Node::Sort(lu));
            let prop = input.t.node(Node::Sort(0));
            let shared = input.t.node(Node::Pi(su, prop));

            // Check under [u, v]: `su` records exact `{u}`, `shared` records `{u, v}`.
            assert!(input.params_within_fast(shared, &[u, v]));
            let read_mask = |inp: &Input, e: Expr| {
                let id = if flat {
                    inp.stream_memo.param_ok.get(e as usize).copied().unwrap_or(0)
                } else if (e as usize) < inp.expr_param_ok.len() {
                    inp.expr_param_ok.get(e as usize)
                } else {
                    0
                };
                inp.param_mask_table[id as usize]
            };
            let bu = 1u128 << input.level_param_ids[&u];
            let bv = 1u128 << input.level_param_ids[&v];
            assert_eq!(read_mask(&input, su), bu);
            assert_eq!(read_mask(&input, shared), bu | bv);

            // Check under [u, w]: intersection shrinks `shared` to exact `{u}`.
            assert!(input.params_within_fast(shared, &[u, w]));
            assert_eq!(read_mask(&input, shared), bu);

            // Disjoint failing check under [v] must return false and clear speculative marks.
            assert!(!input.params_within_fast(shared, &[v]));
            assert_eq!(read_mask(&input, shared), 0);
            assert_eq!(read_mask(&input, su), 0);

            // Subsequent check under [u] passes and caches `{u}`, while empty params still rejects.
            assert!(input.params_within_fast(shared, &[u]));
            assert_eq!(read_mask(&input, shared), bu);
            assert!(!input.params_within_fast(shared, &[]));
            assert_eq!(read_mask(&input, shared), 0);

            // After `release_ingest_tables` empties `param_mask_table` and the param memos,
            // `params_within_fast` must re-seed sentinel slot 0 and still reject disallowed
            // universe parameters.
            input.release_ingest_tables();
            assert!(!input.params_within_fast(shared, &[v]));
            assert!(!input.params_within_fast(shared, &[]));
            assert!(input.params_within_fast(shared, &[u]));
            assert_eq!(input.param_mask_table[0], 0);
        }
    }

    /// The axiom `name : ty`.
    fn axiom_named(input: &mut Input, name: &str, ty: Expr) -> Name {
        use crate::declaration::{Declaration, Signature};
        let n = input.env.name(name);
        input.declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty }, unsafe_: false }).unwrap();
        n
    }

    /// `job` with value `value`.
    fn variant(job: &Job, value: Option<Expr>) -> Job {
        Job { decl: std::sync::Arc::clone(&job.decl), value, theorem: job.theorem, limits: job.limits, context: std::sync::Arc::clone(&job.context) }
    }

    #[test]
    fn validating_a_reserved_axiom_preserves_the_term_arenas() {
        let mut input = input_with(1);
        input.read(crate::fixtures::text!("tests/reserved/prelude").as_bytes(), None).unwrap();
        let context = input.context();
        let prop = input.t.node(Node::Sort(0));
        let mut decl = input.env.get(input.env.name_map()["propext"]).unwrap().clone();
        let base = input.t.checkpoint();
        validate_signature(&mut input.t, &input.env, &context, &decl).unwrap();
        assert_eq!(input.t.checkpoint(), base);
        decl.ty = prop;
        let err = validate_signature(&mut input.t, &input.env, &context, &decl).unwrap_err();
        assert!(err.to_string().contains("reserved declaration signature mismatch: propext"), "{err}");
        assert_eq!(input.t.checkpoint(), base);
    }

    /// The queued job of declaration `name`.
    fn queued(input: &Input, name: Name) -> &Job {
        input.jobs.iter().find(|j| j.decl.name == name).unwrap()
    }

    /// A job resolves spellings among the declarations installed before its own: a fresh `axiom eagerReduce : Prop`
    /// does not resolve its own name, the next declaration's job does, in a later context generation.
    #[test]
    fn a_job_resolves_spellings_without_its_own_declaration() {
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let eager = axiom_named(&mut input, crate::nbe::EAGER_REDUCE_NAME, prop);
        let after = axiom_named(&mut input, "after", prop);
        let (own, next) = (&queued(&input, eager).context, &queued(&input, after).context);
        assert_eq!(own.get(crate::nbe::EAGER_REDUCE_NAME), None);
        assert_eq!(next.get(crate::nbe::EAGER_REDUCE_NAME), Some(eager));
        assert!(next.generation > own.generation);
        input.flush().unwrap();
    }

    /// The pinned Lean arithmetic package, after the axiom `A : Type` and the definition `d : Type := A`.
    fn arithmetic_after_definition() -> (Input, Name, Name) {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let a = axiom_named(&mut input, "A", ty);
        let at = input.t.constant(a, &[]);
        let d = input.env.name("d");
        input.declare(Declaration::Definition { signature: Signature { name: d, params: vec![], ty }, value: at, hints: Hints::Abbrev, safety: Safety::Safe }).unwrap();
        (input, a, d)
    }

    /// A job queued before a builtin was declared does not see it, though its batch has it: checking the literal
    /// `5` as its value, `Nat` is an unknown constant. A job queued after it gets past the literal.
    #[test]
    fn a_job_queued_before_a_builtin_does_not_see_it() {
        let (mut input, a, d) = arithmetic_after_definition();
        let five = input.t.node(Node::Nat(std::sync::Arc::new(5u32.into())));
        let early = variant(queued(&input, d), Some(five));
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let at = input.t.constant(a, &[]);
        let later = axiom_named(&mut input, "later", at);
        let late = variant(&early, Some(five));
        let late = Job { context: std::sync::Arc::clone(&queued(&input, later).context), ..late };
        input.flush().unwrap();
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let nat = env.name_map()["Nat"];
        let (base, lease) = input.t.fork_leased();
        let (_, _, r) = check_job(base.fork(), &env, Store::default(), &early);
        assert_eq!(r.map_err(|e| e.to_string()), Err(env.unknown_constant(nat).to_string()));
        let (_, _, r) = check_job(base.fork(), &env, Store::default(), &late);
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        assert!(!r.unwrap_err().to_string().contains("unknown constant"));
    }

    /// A store warmed by a job queued before `Nat` serves a job queued after it, which types a numeral at `Nat`, only
    /// fresh, and that job is accepted.
    #[test]
    fn a_store_from_before_a_builtin_serves_a_job_after_it_fresh() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let (mut input, _, d) = arithmetic_after_definition();
        let early = variant(queued(&input, d), queued(&input, d).value);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let nat = input.env.name_map()["Nat"];
        let natt = input.t.constant(nat, &[]);
        let five = input.t.node(Node::Nat(std::sync::Arc::new(5u32.into())));
        let n = input.env.name("five");
        input.declare(Declaration::Definition { signature: Signature { name: n, params: vec![], ty: natt }, value: five, hints: Hints::Abbrev, safety: Safety::Safe }).unwrap();
        let late = variant(queued(&input, n), Some(five));
        assert_eq!(early.context.get("Nat"), None);
        assert_eq!(late.context.get("Nat"), Some(nat));
        input.flush().unwrap();
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let (base, lease) = input.t.fork_leased();
        let (_, warm, r) = check_job(base.fork(), &env, Store::default(), &early);
        r.unwrap();
        let (_, store, r) = check_job(base.fork(), &env, warm, &late);
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        r.unwrap();
        assert_eq!(store.generation(), Some(late.context.generation));
    }

    /// A spelling installed while the declarations are saved and dropped when they are restored resolves no more after
    /// the restoration: the next context resolves the spellings anew, in a new generation, and the next store of
    /// inductive checks has that generation's values and that context's engine-known names.
    #[test]
    fn a_restored_map_is_resolved_anew() {
        use crate::declaration::Signature;
        let mut input = Input::new(NonZeroUsize::MIN);
        let prop = input.t.node(Node::Sort(0));
        let eager = input.env.name(crate::nbe::EAGER_REDUCE_NAME);
        let before = input.context();
        let saved = input
            .with_saved_decls(|input| {
                let d = Signature { name: eager, params: vec![], ty: prop }.into_decl(input, Kind::Axiom, false, false)?;
                input.insert_decl(d)?;
                Ok(input.context())
            })
            .unwrap();
        assert_eq!(before.known().eager_reduce, None);
        assert_eq!(saved.known().eager_reduce, Some(eager));
        assert!(!input.env.contains_decl(eager));
        let after = input.context();
        assert_eq!(after.known().eager_reduce, None);
        assert!(after.generation > saved.generation);
        let mut checks = Store::default().for_context(&saved);
        let store = input.stage_store(&mut checks, &after);
        assert_eq!(store.generation(), Some(after.generation));
        assert_eq!(store.verdict_known(), after.known());
    }

    /// Native verdicts are kept only for a context that resolves every engine-known name as the one they were checked
    /// with. Two contexts that agree on the result heads (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`)
    /// but not on `String` share none: not through a store's next generation, an engine, the pooled stores or the base.
    #[test]
    fn native_verdicts_need_every_engine_known_name_alike() {
        use crate::synthetic::{Context, Resolutions, SPELLINGS};
        let at = |text: &str| SPELLINGS.iter().position(|&s| s == text).unwrap();
        let mut names: Resolutions = [None; SPELLINGS.len()];
        for (k, text) in ["Nat", "Nat.zero", "Nat.succ", "Bool.true", "Bool.false"].into_iter().enumerate() {
            names[at(text)] = Some(k as Name + 1);
        }
        let without_string = Context::new(1, names, None);
        names[at("String")] = Some(10);
        let with_string = Context::new(2, names, None);
        let later = Context::new(3, names, None);
        let (old, new) = (without_string.known(), with_string.known());
        assert_ne!(old, new);
        let add: Name = 20;
        let recorded = |context: &Context| {
            let mut store = Store::default().for_context(context);
            store.verdicts().insert(add, true);
            store
        };
        // A store's next generation.
        let store = recorded(&without_string).for_context(&with_string);
        assert!(store.recorded_verdicts().is_empty());
        let store = recorded(&with_string).for_context(&later);
        assert_eq!(store.recorded_verdicts().get(&add), Some(&true));
        // An engine.
        let env = Environment::new();
        let engine = crate::nbe::Engine::new(crate::limits::Config::DEFAULT, Terms::new(), None, &env, &with_string, recorded(&without_string), vec![], false, false);
        let (_, store) = engine.into_parts();
        assert!(store.recorded_verdicts().is_empty());
        // The pooled stores and the base.
        let mut input = Input::new(NonZeroUsize::MIN);
        input.stores.push(recorded(&without_string));
        input.base_verdicts = (old, [(add, true)].into_iter().collect());
        assert!(input.pooled_verdicts(new).is_empty());
        assert_eq!(input.pooled_verdicts(old).get(&add), Some(&true));
        input.stores.clear();
        assert!(input.pooled_store().for_context(&with_string).recorded_verdicts().is_empty());
        assert_eq!(input.pooled_store().for_context(&without_string).recorded_verdicts().get(&add), Some(&true));
        // The store of inductive checks, under the view's context (here resolving none of the names).
        let mut checks = recorded(&without_string);
        let context = input.context();
        assert!(input.stage_store(&mut checks, &context).recorded_verdicts().is_empty());
    }

    /// A store serves the jobs of one context generation: a job of a later generation checks with a fresh store, which
    /// keeps the native verdicts a job of an earlier one recorded when the later context resolves every engine-known
    /// name alike (here it differs only on `semiOutParam`, which the engine does not know), and drops them when it does not
    /// (on `eagerReduce`).
    #[test]
    fn a_store_serves_one_context_generation() {
        use crate::declaration::{Declaration, Signature};
        let (mut input, a, _) = arithmetic_after_definition();
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let names = |s: &str| input.env.name_map()[s];
        let (nat, div, eq, refl) = (names("Nat"), names("Nat.div"), names("Eq"), names("Eq.refl"));
        let one = input.t.succ(0);
        let natt = input.t.constant(nat, &[]);
        let [big, half, two] = [num_bigint::BigUint::from(1u32) << 70usize, num_bigint::BigUint::from(1u32) << 69usize, 2u32.into()]
            .map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k))));
        let divf = input.t.constant(div, &[]);
        let quotient = input.t.apps(divf, &[big, two]);
        let eqf = input.t.constant(eq, &[one]);
        let ty = input.t.apps(eqf, &[natt, quotient, half]);
        let reflf = input.t.constant(refl, &[one]);
        let value = input.t.apps(reflf, &[natt, half]);
        let x = input.env.name("x");
        input.declare(Declaration::Theorem { signature: Signature { name: x, params: vec![], ty }, value }).unwrap();
        let at = input.t.constant(a, &[]);
        let same = axiom_named(&mut input, "same", at);
        let prop = input.t.node(Node::Sort(0));
        axiom_named(&mut input, "semiOutParam", prop);
        let other = axiom_named(&mut input, "other", at);
        axiom_named(&mut input, crate::nbe::EAGER_REDUCE_NAME, prop);
        let unknown = axiom_named(&mut input, "unknown", at);
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let (base, lease) = input.t.fork_leased();
        let (job, same, other, unknown) = (queued(&input, x), queued(&input, same), queued(&input, other), queued(&input, unknown));
        assert_eq!(same.context.generation, job.context.generation);
        assert!(other.context.generation > job.context.generation);
        assert!(unknown.context.generation > other.context.generation);
        let (_, warm, r) = check_job(base.fork(), &env, Store::default(), job);
        r.unwrap();
        // `Nat.div`'s verdict and those of `Nat.sub` and `Nat.ble`, which its schemas build on.
        assert_eq!(warm.authorizations(), 3);
        let (_, kept, r) = check_job(base.fork(), &env, warm, same);
        r.unwrap();
        assert_eq!(kept.authorizations(), 3);
        let (_, fresh, r) = check_job(base.fork(), &env, kept, other);
        r.unwrap();
        assert_eq!(fresh.authorizations(), 3);
        assert_eq!(fresh.generation(), Some(other.context.generation));
        let (_, dropped, r) = check_job(base.fork(), &env, fresh, unknown);
        r.unwrap();
        assert_eq!(dropped.authorizations(), 0);
        drop(base);
        input.t.retire(lease);
        drop(env);
        input.env.retire_snapshot(env_lease);
        input.flush().unwrap();
    }

    /// An export's `max u 0` and `imax u 0` stay as written, equivalent to `u` and `0` but not merged with them.
    #[test]
    fn imported_levels_keep_their_written_form() {
        use crate::ingest::LevelRecord;
        let mut input = input_with(1);
        let u = input.env.name("u");
        input.names.insert(Index::Small(1), u);
        input.level_record(Index::Small(1), LevelRecord::Param(Index::Small(1))).unwrap();
        input.level_record(Index::Small(2), LevelRecord::Max(Index::Small(1), Index::Small(0))).unwrap();
        input.level_record(Index::Small(3), LevelRecord::IMax(Index::Small(1), Index::Small(0))).unwrap();
        let [p, m, i] = [1, 2, 3].map(|k| input.level_index(&Index::Small(k)).unwrap());
        assert!(matches!(input.t.u.levels[m as usize], Univ::Max(a, 0) if a == p));
        assert!(matches!(input.t.u.levels[i as usize], Univ::IMax(a, 0) if a == p));
        assert!(input.t.level_eq(m, p) && input.t.level_eq(i, 0));
    }

    /// The name of a declaration whose check panics, and the checking threads
    /// it panicked on.
    const PANIC_PROBE: &str = "checking_thread_panic_probe";
    static PANICKED: std::sync::Mutex<Vec<std::thread::ThreadId>> = std::sync::Mutex::new(Vec::new());

    /// How often each declaration was checked, by name.
    static CHECKS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

    /// The stores checks got, by declaration name: the generation of the store handed in, and the native
    /// authorisations of the store the check ran with.
    static STORES: std::sync::Mutex<Vec<(String, Option<u64>, usize)>> = std::sync::Mutex::new(Vec::new());

    pub(super) fn store_probe(env: &Environment, job: &Job, before: Option<u64>, store: &Store) {
        STORES.lock().unwrap().push((env.names()[job.decl.name as usize].to_string(), before, store.authorizations()));
    }

    /// The generation of the store `name`'s one check was handed, and the authorisations it ran with.
    fn store_of(name: &str) -> (Option<u64>, usize) {
        let stores = STORES.lock().unwrap();
        let mut of = stores.iter().filter(|(n, _, _)| n == name);
        let &(_, before, authorizations) = of.next().unwrap();
        assert!(of.next().is_none(), "{name} checked twice");
        (before, authorizations)
    }

    fn checks_of(name: &str) -> usize {
        CHECKS.lock().unwrap().iter().filter(|n| *n == name).count()
    }

    pub(super) fn panic_probe(env: &Environment, job: &Job) {
        CHECKS.lock().unwrap().push(env.names()[job.decl.name as usize].to_string());
        if *env.names()[job.decl.name as usize] == *PANIC_PROBE {
            PANICKED.lock().unwrap().push(std::thread::current().id());
            panic!("checking thread panic probe");
        }
    }

    /// An accepted check that leaves the worker's terms above its base keeps no store: `check_one` rewinds the terms to
    /// the base and clears the store, within budget too, as after a retried check whose first attempt read back a
    /// diagnostic. At the base the same check keeps its store.
    #[test]
    fn an_accepted_check_above_the_base_rewinds_the_terms_and_clears_the_store() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let name = input.env.name("above_base");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: arrow }, value,
            hints: Hints::Abbrev, safety: Safety::Safe,
        }).unwrap();
        input.t.freeze();
        let job = &input.jobs[0];
        // Ample, and `check_one`'s `2 * bytes` does not overflow.
        let unlimited = || CheckingBudget::fixed(usize::MAX / 2);
        let (t, at_base) = input.t.fork_leased();
        let base = t.checkpoint();
        let (t, store, r) = check_one(t, &input.env, Store::default(), job, base, &mut unlimited());
        r.unwrap();
        assert_eq!(t.checkpoint(), base);
        assert!(store.size() > 0, "an accepted check at the base keeps its store");
        drop(t);
        input.t.retire(at_base);
        let (mut t, above_base) = input.t.fork_leased();
        // Terms a read-back added during an earlier attempt of the check.
        t.node(Node::Pi(arrow, arrow));
        assert_ne!(t.checkpoint(), base);
        let (t, store, r) = check_one(t, &input.env, store, job, base, &mut unlimited());
        r.unwrap();
        assert_eq!(t.checkpoint(), base);
        assert_eq!(store.live_size(), Store::default().live_size());
        drop(t);
        input.t.retire(above_base);
    }

    #[test]
    fn check_one_over_budget_releases_capacity_so_next_check_keeps_store() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let name = input.env.name("id");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: arrow }, value,
            hints: Hints::Abbrev, safety: Safety::Safe,
        }).unwrap();
        input.t.freeze();
        let job = &input.jobs[0];
        let (t, lease) = input.t.fork_leased();
        let base = t.checkpoint();
        // Measure the store live & capacity sizes of one check with an ample budget.
        let mut ample = CheckingBudget::fixed(usize::MAX / 2);
        let (t, store, r) = check_one(t, &input.env, Store::default(), job, base, &mut ample);
        r.unwrap();
        let one_check_cap = store.size();
        let one_check_live = store.live_size();
        assert!(one_check_cap > Store::default().size());
        assert!(one_check_live > Store::default().live_size());
        // Soft reset keeps capacity when `cap <= 3 * budget`, while `Store::clear` drops `live_size` back to default.
        let mut soft = CheckingBudget::fixed(one_check_cap / 2);
        let (t, mut store, r) = check_one(t, &input.env, store, job, base, &mut soft);
        r.unwrap();
        assert!(!soft.large_release, "soft budget below 3x capacity should not set large_release");
        let cap_before_clear = store.size();
        store.clear();
        assert_eq!(store.live_size(), Store::default().live_size(), "clear drops live_size to default");
        assert_eq!(store.size(), cap_before_clear, "clear preserves allocated capacity");
        // Hard reset (`cap > 3 * budget`) drops capacity back to `Store::default().size()` and sets `large_release`.
        store = Store::default();
        let (t, store, r) = check_one(t, &input.env, store, job, base, &mut ample);
        r.unwrap();
        let mut hard = CheckingBudget::fixed(one_check_cap / 4);
        let (t, store, r) = check_one(t, &input.env, store, job, base, &mut hard);
        r.unwrap();
        assert!(hard.large_release, "capacity above 3x budget must set large_release");
        assert_eq!(store.size(), Store::default().size(), "hard reset must drop capacity");
        // A subsequent check within budget keeps its populated store instead of resetting on every job.
        let mut room = CheckingBudget::fixed(one_check_cap * 2);
        let (t, store, r) = check_one(t, &input.env, store, job, base, &mut room);
        r.unwrap();
        assert!(store.live_size() > Store::default().live_size(), "next check within budget must keep its store");
        drop(t);
        input.t.retire(lease);
    }

    #[test]
    fn adaptive_budget_scales_for_heavy_cluster_and_decays_after_small_jobs() {
        let base = 4 << 20;
        let max = 216 << 20;
        let mut b = CheckingBudget::new(base, max);
        // Heavy job lifts budget to 2x delta (capped at max) and keeps the store.
        assert_eq!(b.decide(0, 100 << 20, 160 << 20), StoreAction::Keep);
        assert_eq!(b.bytes, 200 << 20);
        assert!(!b.large_release);
        // Subsequent moderate sibling jobs (> base/2) keep the elevated budget warm.
        assert_eq!(b.decide(100 << 20, 124 << 20, 200 << 20), StoreAction::Keep);
        assert_eq!(b.bytes, 200 << 20);
        // Crossing the elevated soft budget triggers in-place Clear (not Release).
        assert_eq!(b.decide(180 << 20, 210 << 20, 350 << 20), StoreAction::Clear);
        assert!(!b.large_release);
        // Very heavy job saturates at `max` without overflowing and clears in place below 3*max.
        assert_eq!(b.decide(0, 308 << 20, 522 << 20), StoreAction::Clear);
        assert_eq!(b.bytes, max);
        assert!(!b.large_release);
        // After consecutive small jobs, the elevated budget decays back down and releases oversized capacity.
        let mut released = false;
        for _ in 0..32 {
            if b.decide(0, 1 << 16, 522 << 20) == StoreAction::Release {
                released = true;
                break;
            }
        }
        assert!(released);
        assert!(b.large_release);
        // Saturating arithmetic handles extreme inputs without overflow.
        let mut huge = CheckingBudget::new(usize::MAX, usize::MAX);
        assert_eq!(huge.decide(0, usize::MAX, usize::MAX), StoreAction::Keep);
    }

    /// Declare identity functions `names` on `Prop`, those marked `false` at
    /// the type `Prop`, and check them as one batch.
    fn identity_batch(input: &mut Input, names: &[(&str, bool)]) -> Result<()> {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for &(name, accepted) in names {
            let name = input.env.name(name);
            let ty = if accepted { arrow } else { prop };
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value,
                hints: Hints::Abbrev, safety: Safety::Safe,
            })?;
        }
        input.flush()
    }

    #[test]
    fn a_batch_after_a_worker_panic_checks_as_on_new_threads() {
        let batch = [("before", true), ("wrong", false), ("after", true)];
        let fresh = identity_batch(&mut input_with(2), &batch).unwrap_err().to_string();
        let panic = identity_batch(&mut input_with(2), &[("first", true), (PANIC_PROBE, true)]).unwrap_err();
        assert!(matches!(panic, crate::error::Error::Internal(_)) && panic.exit_code() == 3, "{panic:?}");
        assert!(panic.to_string().contains("worker panic"), "{panic}");
        assert_eq!(identity_batch(&mut input_with(2), &batch).unwrap_err().to_string(), fresh);
        identity_batch(&mut input_with(2), &[("before", true), ("after", true)]).unwrap();
        // The thread a check panicked on runs no later work.
        let panicked = PANICKED.lock().unwrap().clone();
        assert!(!panicked.is_empty());
        for _ in 0..64 {
            let id = checkers::Checkers::Process.run_test(|| (std::thread::current().id(), true)).unwrap().wait().unwrap();
            assert!(!panicked.contains(&id));
        }
    }

    /// A reordered batch reports its first failing declaration in submission order, also when the error of a later
    /// one, checked first, mentions a worker panic: `worker panic` uses `a`, so it is scheduled right after `a`,
    /// before the earlier `first_wrong`.
    #[test]
    fn a_diagnostic_mentioning_a_worker_panic_is_reported_in_submission_order() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("first", arrow, identity), ("a", arrow, identity), ("first_wrong", prop, identity), ("worker panic", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("first_wrong"), "{error}");
    }

    /// A reordered batch whose check panics reports the panic without checking earlier declarations again on the
    /// calling thread: `panic` ends a chain of declarations longer than a chunk, so the range it panics in starts after
    /// the earlier `first_wrong`, which the schedule has not reached.
    #[test]
    fn a_caught_panic_is_reported_without_a_retry() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let declare = |input: &mut Input, name: &str, ty, value| {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            input.t.constant(name, &[])
        };
        declare(&mut input, "first", arrow, identity);
        let mut link = declare(&mut input, "a", arrow, identity);
        declare(&mut input, "first_wrong", prop, identity);
        for i in 0..=LOCAL_CHUNK {
            link = declare(&mut input, &format!("chain{i}"), arrow, link);
        }
        declare(&mut input, PANIC_PROBE, arrow, link);
        let mut i = 0;
        while input.jobs.len() < REORDER_MIN_JOBS {
            declare(&mut input, &format!("ok{i}"), arrow, identity);
            i += 1;
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("worker panic"), "{error}");
    }

    /// A batch's only worker takes the chunks a single shared queue would give it.
    #[test]
    fn a_single_workers_cursor_gives_the_ranges_of_a_single_queue() {
        for total in [0, 1, LOCAL_CHUNK - 1, LOCAL_CHUNK, LOCAL_CHUNK + 1, 5 * LOCAL_CHUNK + 3] {
            let mut cursor = Cursor { next: 0, end: total };
            let queues = [std::sync::Mutex::new((0, total))];
            let mut shared = Shared { queues: &queues, worker_id: 0 };
            let ranges = |r: &mut dyn FnMut() -> Option<(usize, usize)>| std::iter::from_fn(r).collect::<Vec<_>>();
            assert_eq!(ranges(&mut || cursor.next_range()), ranges(&mut || shared.next_range()), "{total}");
        }
    }

    /// Coverage records each position once, as intervals that grow while positions follow on.
    #[test]
    fn coverage_extends_its_last_interval() {
        let mut covered = Vec::new();
        for position in [0, 1, 2, 7, 8, 3] {
            cover(&mut covered, position);
        }
        assert_eq!(covered, [(0, 3), (7, 9), (3, 4)]);
    }

    /// A worker whose check panics returns no positions, though it checked one before the panic.
    #[test]
    fn a_panicking_worker_returns_no_positions() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let ty = input.t.node(Node::Pi(prop, prop));
        for name in ["before", PANIC_PROBE, "after"] {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let order = [0, 1, 2];
        let (base, lease) = input.t.fork_leased();
        let ((r, _, _, panicked, covered), reusable) =
            worker_entry(base.fork(), &env, Store::default(), &input.jobs, &order, Cursor { next: 0, end: 3 }, (STORE_BYTES, STORE_BYTES));
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        assert!(r.is_err() && panicked && !reusable);
        assert!(covered.is_empty());
    }

    /// The fold of workers' coverage marks the original index at each covered position of the schedule, and refuses an
    /// interval that leaves it.
    #[test]
    fn coverage_marks_the_indices_at_its_positions() {
        let order = [2, 0, 1];
        let mut seen = [false; 3];
        assert_eq!(covered_indices(&order, &[(0, 1)], &mut seen), Some(1));
        assert_eq!(seen, [false, false, true]);
        assert_eq!(covered_indices(&order, &[(1, 3)], &mut seen), Some(2));
        assert_eq!(seen, [true, true, true]);
        assert_eq!(covered_indices(&order, &[(0, 1)], &mut seen), None);
        assert_eq!(covered_indices(&order, &[(2, 4)], &mut [false; 3]), None);
        assert_eq!(covered_indices(&order, &[(2, 1)], &mut [false; 3]), None);
    }

    /// Queue identity checks of `names` on `input` without checking them.
    fn queue_identities(input: &mut Input, names: &[&str]) {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let ty = input.t.node(Node::Pi(prop, prop));
        for name in names {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
    }

    /// Run `settle_batch` on `input`'s queued jobs using a single synthetic worker that yields
    /// `outcome`, or panics when it is `None`, updating `transaction_failed` via `transaction_result`.
    fn settle_synthetic(input: &mut Input, outcome: Option<Outcome>) -> Result<()> {
        let jobs = std::sync::Arc::new(std::mem::take(&mut input.jobs));
        let order = std::sync::Arc::new((0..jobs.len()).collect::<Vec<_>>());
        let (env, snapshot) = input.env.snapshot_for_checking();
        let batch = Batch { snapshot, jobs, env, order, reordered: false, store_base: STORE_BYTES, store_max: STORE_BYTES };
        // The worker needs no terms: its fork's family is gone at once.
        input.t.freeze();
        let (fork, lease) = input.t.fork_leased();
        drop(fork);
        let handle = input.checkers.run_test(move || match outcome {
            Some(outcome) => (outcome, true),
            None => panic!("a dead checking worker"),
        }).unwrap();
        let r = input.settle_batch(vec![Dispatched { handle, lease }], batch);
        input.transaction_result(r)
    }

    /// A batch whose workers all return normally without a failure but leave a job uncovered is
    /// rejected with an error, retires all leases, and leaves the input failed.
    #[test]
    fn a_batch_missing_a_position_leaves_the_input_failed() {
        let mut input = input_with(1);
        queue_identities(&mut input, &["first", "second"]);
        let err = settle_synthetic(&mut input, Some((Ok(()), Store::default(), false, false, vec![(0, 1)])))
            .unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        let err = err.to_string();
        assert!(err.contains("coverage mismatch"), "{err}");
        assert!(!input.t.leased() && !input.env.held());
        assert!(input.flush().is_err());
    }

    /// A dead worker fails its batch as a worker panic.
    #[test]
    fn a_dead_worker_fails_its_batch() {
        let mut input = input_with(1);
        queue_identities(&mut input, &["first", "second"]);
        let err = settle_synthetic(&mut input, None).unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        let error = err.to_string();
        assert!(error.contains("worker panic"), "{error}");
        assert!(!input.t.leased() && !input.env.held());
    }

    /// A panic in the cold re-check is caught and reported: the schedule checks `rc_first` and `rc_a` and fails on
    /// `rc_late`, which uses `rc_a`; the re-check then reaches the earlier probe, which panics on the calling thread.
    #[test]
    fn a_panic_in_the_cold_recheck_is_reported() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("rc_a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("rc_first", arrow, identity), ("rc_a", arrow, identity), (PANIC_PROBE, arrow, identity), ("rc_late", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("rc_ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        let err = input.flush().unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        let error = err.to_string();
        assert!(error.contains("worker panic"), "{error}");
        assert!(input.flush().is_err());
    }

    /// A worker whose own queue is empty steals from the back of another's until it is empty too, and returns every
    /// position it stole and checked.
    #[test]
    fn a_stealing_worker_returns_the_positions_it_stole() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let ty = input.t.node(Node::Pi(prop, prop));
        for i in 0..10 {
            let name = input.env.name(&format!("stolen{i}"));
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        input.t.freeze();
        let (env, env_lease) = input.env.snapshot_for_checking();
        let order: Vec<usize> = (0..10).collect();
        let queues = [std::sync::Mutex::new((0, 0)), std::sync::Mutex::new((0, 10))];
        let (base, lease) = input.t.fork_leased();
        let ((r, _, _, panicked, covered), _) = worker_entry(
            base.fork(), &env, Store::default(), &input.jobs, &order, Shared { queues: &queues, worker_id: 0 }, (STORE_BYTES, STORE_BYTES),
        );
        drop(env);
        input.env.retire_snapshot(env_lease);
        drop(base);
        input.t.retire(lease);
        assert!(r.is_ok() && !panicked);
        assert_eq!(covered, [(5, 10), (3, 5), (2, 3), (1, 2), (0, 1)]);
    }

    /// The cold re-check after a reordered batch fails checks again only the earlier declarations no worker covered:
    /// the schedule checks `cov_first` and `cov_a`, fails on `cov_late`, which uses `cov_a`, and so never reaches
    /// `cov_wrong`, which the re-check checks once and reports.
    #[test]
    fn the_cold_recheck_skips_what_the_workers_covered() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let a = input.env.name("cov_a");
        let uses_a = input.t.constant(a, &[]);
        let mut batch = vec![("cov_first", arrow, identity), ("cov_a", arrow, identity), ("cov_wrong", prop, identity), ("cov_late", prop, uses_a)];
        let fillers: Vec<String> = (batch.len()..REORDER_MIN_JOBS).map(|i| format!("cov_ok{i}")).collect();
        batch.extend(fillers.iter().map(|n| (n.as_str(), arrow, identity)));
        for (name, ty, value) in batch {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
        let error = input.flush().unwrap_err().to_string();
        assert!(error.contains("cov_wrong"), "{error}");
        assert_eq!([checks_of("cov_first"), checks_of("cov_a"), checks_of("cov_late"), checks_of("cov_wrong")], [1, 1, 1, 1]);
    }

    /// A reordered batch over context generations serves each check a store of its job's generation, in the worker
    /// and in the cold re-check. The worker walks `gens_x`, a theorem whose check records a native authorisation, to
    /// `gens_a_last` in its generation, crosses into the next at `gens_b0` (after `autoParam`) and the one after at
    /// `gens_y` (after `semiOutParam`), each with a fresh store keeping the verdicts, as no engine-known name resolves
    /// differently, and returns that store. The re-check of a later batch, which `settle_batch` hands the last store a
    /// worker returned, checks `gens_d0` (after `optParam`) with it.
    #[test]
    fn a_batch_over_context_generations_serves_each_check_its_generations_store() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let names = |s: &str| input.env.name_map()[s];
        let (nat, div, eq, refl) = (names("Nat"), names("Nat.div"), names("Eq"), names("Eq.refl"));
        let one = input.t.succ(0);
        let natt = input.t.constant(nat, &[]);
        let [big, halved, two] = [num_bigint::BigUint::from(1u32) << 70usize, num_bigint::BigUint::from(1u32) << 69usize, 2u32.into()]
            .map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k))));
        let divf = input.t.constant(div, &[]);
        let quotient = input.t.apps(divf, &[big, two]);
        let eqf = input.t.constant(eq, &[one]);
        let division = input.t.apps(eqf, &[natt, quotient, halved]);
        let reflf = input.t.constant(refl, &[one]);
        let by_refl = input.t.apps(reflf, &[natt, halved]);
        let theorem = |input: &mut Input, name: &str| {
            let name = input.env.name(name);
            input.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty: division }, value: by_refl }).unwrap();
        };
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let define = |input: &mut Input, name: &str, ty, value| {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            name
        };
        let generation = |input: &Input, name: &str| queued(input, input.env.name_map()[name]).context.generation;
        theorem(&mut input, "gens_x");
        define(&mut input, "gens_a_last", arrow, identity);
        axiom_named(&mut input, "autoParam", prop);
        define(&mut input, "gens_b0", arrow, identity);
        axiom_named(&mut input, "semiOutParam", prop);
        theorem(&mut input, "gens_y");
        for i in input.jobs.len()..REORDER_MIN_JOBS {
            define(&mut input, &format!("gens_c{i}"), arrow, identity);
        }
        let (a, b, c) = (generation(&input, "gens_x"), generation(&input, "gens_b0"), generation(&input, "gens_y"));
        assert!(a < b && b < c && generation(&input, "semiOutParam") == b);
        input.flush().unwrap();
        let (before, kept) = store_of("gens_a_last");
        assert!(before == Some(a) && kept > 0, "{before:?} {kept}");
        assert_eq!(store_of("gens_b0"), (Some(a), kept));
        assert_eq!(store_of("gens_y").0, Some(b));
        let returned = input.stores.last().unwrap();
        assert!(returned.generation() == Some(c) && returned.authorizations() > 0);
        // A later batch, failing at `gens_late`, whose re-check gets that store.
        axiom_named(&mut input, "optParam", prop);
        let d0 = define(&mut input, "gens_d0", arrow, identity);
        let uses_d0 = input.t.constant(d0, &[]);
        define(&mut input, "gens_late", prop, uses_d0);
        let d = generation(&input, "gens_d0");
        assert!(d > c);
        input.t.freeze();
        let jobs = std::mem::take(&mut input.jobs);
        let (env, snapshot) = input.env.snapshot_for_checking();
        let batch = Batch {
            snapshot,
            order: std::sync::Arc::new((0..jobs.len()).collect()),
            jobs: std::sync::Arc::new(jobs),
            env,
            reordered: true,
            store_base: STORE_BYTES,
            store_max: STORE_BYTES,
        };
        let seen = vec![false; batch.jobs.len()];
        let error = input.recheck(&batch, &seen, batch.jobs.len()).unwrap().to_string();
        assert!(error.contains("gens_late"), "{error}");
        input.release_batch(batch);
        assert_eq!(store_of("gens_d0").0, Some(c));
        assert!(store_of("gens_d0").1 > 0);
    }

    /// Declarations `fd_{tag}{i}` for `i < count`, each `Prop → Prop`.
    fn declare_identities(input: &mut Input, tag: &str, count: usize) {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        for i in 0..count {
            let name = input.env.name(&format!("fd_{tag}{i}"));
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: arrow }, value: identity, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
        }
    }

    /// A batch whose first or second checking thread cannot start fails with an internal error (status 3)
    /// and leaves nothing pending: a rollback to the checkpoint before it succeeds, and so does a checkpoint after.
    #[test]
    fn a_failed_dispatch_leaves_the_input_to_roll_back() {
        for starts in [0, 1] {
            let mut input = input_with(2);
            let checkpoint = input.checkpoint().unwrap();
            declare_identities(&mut input, &format!("rb{starts}_"), 8);
            checkers::tests::plan_starts(starts);
            let err = input.flush().unwrap_err();
            checkers::tests::end_plan();
            assert!(matches!(err, crate::error::Error::Internal(_)), "{err:?}");
            assert_eq!(err.exit_code(), 3);
            assert_eq!(crate::verified_driver::status(Some(&err)), 3);
            let error = err.to_string();
            assert!(error.contains("cannot create checker thread:") && error.contains("refused by the test"), "{error}");
            assert!(!input.t.leased() && !input.env.held());
            input.rollback(checkpoint).unwrap();
            input.checkpoint().unwrap();
        }
    }

    /// Through `read_and_check`, a failed inner checker thread start produces CLI exit status 3, not a rejection.
    #[test]
    fn a_failed_inner_thread_start_exits_with_status_3_through_read_and_check() {
        let stream = concat!(
            r#"{"meta":{"format":{"version":"3.1.0"}}}"#, "\n",
            r#"{"in":1,"str":{"pre":0,"str":"A"}}"#, "\n",
            r#"{"in":2,"str":{"pre":0,"str":"d1"}}"#, "\n",
            r#"{"in":3,"str":{"pre":0,"str":"d2"}}"#, "\n",
            r#"{"ie":0,"sort":0}"#, "\n",
            r#"{"ie":1,"const":{"name":1,"us":[]}}"#, "\n",
            r#"{"ie":2,"bvar":0}"#, "\n",
            r#"{"ie":3,"forallE":{"name":1,"type":1,"body":1,"binderInfo":"default"}}"#, "\n",
            r#"{"ie":4,"lam":{"name":1,"type":1,"body":2,"binderInfo":"default"}}"#, "\n",
            r#"{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"#, "\n",
            r#"{"def":{"name":2,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe","all":[2]}}"#, "\n",
            r#"{"def":{"name":3,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe","all":[3]}}"#, "\n",
        );
        for starts in [0, 1] {
            let input = Input::new(std::num::NonZeroUsize::new(2).unwrap());
            checkers::tests::plan_starts(starts);
            let (r, _) = input.read_and_check(stream.as_bytes(), None);
            checkers::tests::end_plan();
            let err = r.unwrap_err();
            assert!(matches!(err, crate::error::Error::Internal(_)), "starts={starts}: {err:?}");
            assert_eq!(crate::verified_driver::status(Some(&err)), 3);
            let message = err.to_string();
            assert!(message.contains("cannot create checker thread:") && message.contains("refused by the test"), "{message}");
        }
    }

    /// A genuine I/O failure or reader panic while reading the NDJSON stream returns `Error::Internal` (status 3).
    #[test]
    fn a_failing_or_panicking_reader_exits_with_status_3() {
        struct FailingRead;
        impl std::io::Read for FailingRead {
            fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("injected read failure"))
            }
        }
        let input = Input::new(std::num::NonZeroUsize::MIN);
        let (r, _) = input.read_and_check(FailingRead, None);
        let err = r.unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        assert_eq!(crate::verified_driver::status(Some(&err)), 3);
        assert!(err.to_string().contains("injected read failure"), "{err}");

        struct PanickingRead;
        impl std::io::Read for PanickingRead {
            fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
                panic!("injected reader panic");
            }
        }
        let input = Input::new(std::num::NonZeroUsize::MIN);
        let (r, _) = input.read_and_check(PanickingRead, None);
        let err = r.unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        assert_eq!(crate::verified_driver::status(Some(&err)), 3);
        assert!(err.to_string().contains("input reader panicked"), "{err}");
    }

    /// An input whose batch could not be dispatched drops without settling anything.
    #[test]
    fn a_failed_dispatch_leaves_the_input_to_drop() {
        for starts in [0, 1] {
            let mut input = input_with(2);
            declare_identities(&mut input, &format!("dr{starts}_"), 8);
            checkers::tests::plan_starts(starts);
            assert!(input.flush().is_err());
            checkers::tests::end_plan();
            drop(input);
        }
    }

    /// The large-release flag of the workers a failed dispatch joined is delivered once, at the spawn error's return,
    /// as a settled batch's is once after `check_queued`.
    #[test]
    fn the_large_release_flag_is_delivered_once() {
        let mut input = input_with(2);
        declare_identities(&mut input, "lr_", 8);
        checkers::tests::plan_starts(1);
        assert!(input.check_queued(1).is_err());
        checkers::tests::end_plan();
        assert!(input.take_large_checking_release());
        assert!(!input.take_large_checking_release());
        let mut settled = input_with(2);
        declare_identities(&mut settled, "ls_", 8);
        settled.check_queued(1).unwrap();
        assert!(settled.take_large_checking_release());
        assert!(!settled.take_large_checking_release());
    }

    /// Every non-test call of an issue or release of a family, or of the exclusive borrow, is in the reviewed owners
    /// (the proposal's table of issuers and redeemers): a new caller fails this test until the table is reviewed.
    #[test]
    fn lease_operations_are_called_only_from_the_reviewed_owners() {
        const OPS: [&str; 9] = ["fork_leased", "retire", "retire_snapshot", "snapshot_for_checking", "save_decls",
            "restore_decls", "discard_decls", "shared_base", "arc_exclusive_mut"];
        const REVIEWED: [(&str, &str, &str, usize); 31] = [
            ("env.rs", "begin_transaction", "arc_exclusive_mut", 2), ("env.rs", "commit_transaction", "arc_exclusive_mut", 2),
            ("env.rs", "replace_view_declaration", "arc_exclusive_mut", 1), ("env.rs", "retire_snapshot", "retire", 2),
            ("env.rs", "rollback_transaction", "arc_exclusive_mut", 2), ("env.rs", "snapshot_for_checking", "fork_leased", 2),
            ("parse.rs", "dispatch", "fork_leased", 1),
            ("parse.rs", "dispatch", "retire", 1), ("parse.rs", "dispatch_batch", "snapshot_for_checking", 1),
            ("parse.rs", "join_abandoned", "retire", 1), ("parse.rs", "recheck", "fork_leased", 1),
            ("parse.rs", "recheck", "retire", 1), ("parse.rs", "release_batch", "retire_snapshot", 1),
            ("parse.rs", "settle_batch", "retire", 1), ("parse.rs", "with_saved_decls", "discard_decls", 1),
            ("parse.rs", "with_saved_decls", "restore_decls", 1), ("parse.rs", "with_saved_decls", "save_decls", 1),
            ("scope_backend.rs", "fork_leased", "fork_leased", 10),
            ("scope_backend.rs", "frozen_bases", "shared_base", 2),
            ("scope_backend.rs", "retire", "retire", 10),
            ("term.rs", "fork_leased", "fork_leased", 4),
            ("term.rs", "retire", "retire", 4), ("verified_arena.rs", "drain_from", "arc_exclusive_mut", 1),
            ("verified_arena.rs", "freeze", "arc_exclusive_mut", 1), ("verified_arena.rs", "reserve", "arc_exclusive_mut", 1),
            // `snapshot::freeze` seals an unleased, unforked owner's base before sharing it: the sequence is unchanged.
            ("verified_arena.rs", "seal_shared", "arc_exclusive_mut", 1), ("verified_arena.rs", "truncate", "arc_exclusive_mut", 1),
            ("verified_interner.rs", "freeze", "arc_exclusive_mut", 1), ("verified_interner.rs", "insert", "arc_exclusive_mut", 1),
            ("verified_interner.rs", "remove", "arc_exclusive_mut", 1), ("verified_interner.rs", "remove_exact", "arc_exclusive_mut", 1),
        ];
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = std::collections::BTreeMap::<(String, String, &str), usize>::new();
        let mut dirs = vec![root.clone()];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().to_string();
                if path.is_dir() {
                    dirs.push(path);
                    continue;
                }
                if !name.ends_with(".rs") {
                    continue;
                }
                let text = std::fs::read_to_string(&path).unwrap();
                let file = path.strip_prefix(&root).unwrap().to_string_lossy().to_string();
                let mut function = String::new();
                for line in text.lines() {
                    if let Some(at) = line.find("fn ") {
                        let head = line[..at].trim();
                        if head.is_empty() || head.starts_with("pub") || head == "const" {
                            function = line[at + 3..].chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                        }
                    }
                    for op in OPS {
                        for (at, _) in line.match_indices(&format!("{op}(")) {
                            let before = line[..at].chars().last();
                            if before.is_some_and(|c| c.is_alphanumeric() || c == '_') || line[..at].ends_with("fn ") {
                                continue;
                            }
                            *found.entry((file.clone(), function.clone(), op)).or_default() += 1;
                        }
                    }
                }
            }
        }
        let reviewed: std::collections::BTreeMap<_, _> =
            REVIEWED.iter().map(|&(f, g, op, n)| ((f.to_string(), g.to_string(), op), n)).collect();
        assert_eq!(found, reviewed);
    }

    /// A worker that dies fails its batch, and the input rolls back to the checkpoint before it with no lease left
    /// outstanding: a checkpoint after the rollback opens.
    #[test]
    fn a_dead_worker_leaves_the_input_to_roll_back() {
        let mut input = input_with(1);
        let checkpoint = input.checkpoint().unwrap();
        queue_identities(&mut input, &["dw_first", "dw_second"]);
        let err = settle_synthetic(&mut input, None).unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        let error = err.to_string();
        assert!(error.contains("worker panic"), "{error}");
        input.rollback(checkpoint).unwrap();
        input.checkpoint().unwrap();
    }

    /// The declarations saved for a nested generation come back on `Ok` under their own label,
    /// and stay as the generation left them on `Err`; queued checks then flush and a checkpoint opens.
    #[test]
    fn saved_declarations_return_on_ok_with_queued_jobs() {
        let mut input = input_with(1);
        declare_identities(&mut input, "sv_", 4);
        let label = input.env.decls_label();
        let first = input.env.name_map()["fd_sv_0"];
        let template = (**input.env.decls().get(&first).unwrap()).clone();
        let extra = input.env.name("sv_extra");
        let generated = Decl { name: extra, ..template };
        let with = generated.clone();
        input.with_saved_decls(|input| {
            input.env.decls_mut().insert(extra, std::sync::Arc::new(with));
            Ok(())
        }).unwrap();
        assert_eq!(input.env.decls_label(), label);
        assert!(input.env.decls().get(&extra).is_none());
        let refused: Result<()> = input.with_saved_decls(|input| {
            input.env.decls_mut().insert(extra, std::sync::Arc::new(generated));
            Err("refused".into())
        });
        assert!(refused.is_err());
        assert!(input.env.decls().get(&extra).is_some());
        input.flush().unwrap();
        input.checkpoint().unwrap();
    }

    /// A caught panic and a dead worker are failures that stand for a panic, an ordinary diagnostic is not, whatever
    /// its text.
    #[test]
    fn worker_outcomes_carry_whether_they_stand_for_a_panic() {
        let failure = |message: &str, panicked| Some((Err((3, message.into())), Store::default(), false, panicked, Vec::new()));
        let (failure_of, _, _, panicked, _) = settle_worker_outcome(failure("worker panic", false));
        assert!(failure_of.is_some_and(|(at, _)| at == 3) && !panicked);
        let (failure_of, _, _, panicked, _) = settle_worker_outcome(failure("worker panic", true));
        assert!(failure_of.is_some_and(|(at, _)| at == 3) && panicked);
        let (failure_of, store, _, panicked, _) = settle_worker_outcome(None);
        assert!(failure_of.is_some_and(|(at, e)| at == 0 && matches!(e, crate::error::Error::Internal(_)) && e.exit_code() == 3) && panicked && store.is_none());
    }

    /// A panic is reported, and suppresses the retry, also when another worker's ordinary error has the smaller index:
    /// one worker panics on `panic`, at the end of its range, which starts after `wrong`; the other fails first on
    /// `wrong`, so `panic`, earlier than `wrong` but not checked, would be checked again on the calling thread.
    #[test]
    fn a_panic_suppresses_the_retry_of_another_workers_failure() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;
        let mut input = input_with(2);
        let prop = input.t.node(Node::Sort(0));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(prop, bound));
        let arrow = input.t.node(Node::Pi(prop, prop));
        let declare = |input: &mut Input, name: &str, ty, value| {
            let name = input.env.name(name);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value, hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            input.t.constant(name, &[])
        };
        // The schedule: `first`, `a` and the chain below `a`, then `panic` closing the first worker's half, then `wrong`
        // opening the second's, then the fillers.
        let half = REORDER_MIN_JOBS / 2;
        declare(&mut input, "first", arrow, identity);
        let mut link = declare(&mut input, "a", arrow, identity);
        declare(&mut input, PANIC_PROBE, arrow, identity);
        declare(&mut input, "wrong", prop, identity);
        for i in 0..half - 3 {
            link = declare(&mut input, &format!("chain{i}"), arrow, link);
        }
        let mut i = 0;
        while input.jobs.len() < REORDER_MIN_JOBS {
            declare(&mut input, &format!("ok{i}"), arrow, identity);
            i += 1;
        }
        let err = input.flush().unwrap_err();
        assert!(matches!(err, crate::error::Error::Internal(_)) && err.exit_code() == 3, "{err:?}");
        let error = err.to_string();
        assert!(error.contains("worker panic"), "{error}");
    }

    #[test]
    fn released_checking_memory_leaves_declarations_and_later_checks_working() {
        use crate::declaration::{Declaration, Signature};
        use crate::env::Hints;
        let mut input = input_with(2);
        let prop = input.t.node(Node::Sort(0));
        let ty = input.t.node(Node::Pi(prop, prop));
        let bound = input.t.node(Node::Bound(0));
        let value = input.t.node(Node::Lam(prop, bound));
        let first = input.env.name("first");
        input.declare(Declaration::Definition {
            signature: Signature { name: first, params: vec![], ty }, value,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        assert!(input.release_checking_memory().is_err());
        input.flush().unwrap();
        assert!(!input.stores.is_empty());
        let before: usize = input.stores.iter().map(Store::size).sum();
        input.release_checking_memory().unwrap();
        let after: usize = input.stores.iter().map(Store::size).sum();
        assert!(after < before && input.stores.iter().all(|s| s.size() == Store::default().size()), "{before} {after}");
        let second = input.env.name("second");
        let uses = input.t.constant(first, &[]);
        input.declare(Declaration::Definition {
            signature: Signature { name: second, params: vec![], ty }, value: uses,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        assert!(input.env.decls().contains_key(&first) && input.env.decls().contains_key(&second));
    }

    #[test]
    fn large_checking_release_is_taken_once_even_on_error() {
        use crate::declaration::{Declaration, Safety, Signature};
        use crate::env::Hints;

        for accepted in [true, false] {
            let mut input = input_with(1);
            let prop = input.t.node(Node::Sort(0));
            let bound = input.t.node(Node::Bound(0));
            let value = input.t.node(Node::Lam(prop, bound));
            let ty = if accepted { input.t.node(Node::Pi(prop, prop)) } else { prop };
            let name = input.env.name("f");
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty }, value,
                hints: Hints::Abbrev, safety: Safety::Safe,
            }).unwrap();
            // A budget the size of an empty store exercises a real release with a small declaration.
            let r = input.check_queued(Store::default().size());
            let r = input.transaction_result(r);
            assert_eq!(r.is_ok(), accepted);
            assert!(input.take_large_checking_release());
            assert!(!input.take_large_checking_release());
        }
    }

    #[test]
    fn pooled_worker_store_survives_two_flushes_with_reused_scratch_ids() {
        use crate::declaration::{Declaration, Signature};
        use crate::env::Hints;
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        let one = input.t.succ(0);
        let sort = input.t.node(Node::Sort(one));
        let bound = input.t.node(Node::Bound(0));
        let body = input.t.node(Node::Let(prop, bound, bound));
        let value = input.t.node(Node::Lam(prop, body));
        let ty = input.t.node(Node::Pi(prop, prop));
        let name = input.env.name("first");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty }, value,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        assert_eq!(input.stores.len(), 1);
        let frozen_len = input.t.node_len();
        let (fork, lease) = input.t.fork_leased();
        let frozen = fork.frozen();
        let store = input.stores.pop().unwrap();
        let mut worker = crate::nbe::Engine::new(
            crate::limits::Config::DEFAULT,
            fork, Some(&frozen),
            &input.env, &crate::synthetic::Context::LIVE, store, vec![], false, false,
        );
        // Diagnostic read-back creates scratch terms without caching their ids.
        let evaluated = worker.eval_term(value).unwrap();
        let scratch = worker.read_back(evaluated).unwrap();
        assert_eq!(scratch as usize, frozen_len);
        assert!(matches!(worker.t.view_node(scratch), crate::term::NodeView::Lam(d, b)
            if d == prop && b == bound));
        let (_, store) = worker.into_parts();
        input.stores.push(store);
        drop(frozen);
        input.t.retire(lease);

        let value = input.t.node(Node::Lam(sort, bound));
        assert_eq!(value, scratch);
        let ty = input.t.node(Node::Pi(sort, sort));
        let name = input.env.name("second");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty }, value,
            hints: Hints::Abbrev, safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        assert_eq!(input.stores.len(), 1);
        assert!(input.env.get(name).is_ok());
    }

    /// A row a record wrote that names a term its rewind discards fails the check after the rewind.
    #[test]
    #[should_panic(expected = "the row of A holds a term or level its record's rewind discards")]
    fn a_written_row_naming_a_discarded_term_fails_the_kept_handle_check() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let nodes = input.t.node_len();
        let five = (0..5).fold(0, |l, _| input.t.succ(l));
        let ty = input.t.node(Node::Sort(five));
        let a = input.env.name("A");
        input.env.insert(Decl { name: a, params: vec![], ty, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None }).unwrap();
        input.check_kept_handles(&[a], nodes);
    }

    #[test]
    fn export_indices_match_an_exact_map_under_sparse_and_dense_updates() {
        let mut table = IndexMap::default();
        let mut reference = FxHashMap::default();
        let mut keys = (0..300).map(Index::Small).collect::<Vec<_>>();
        keys.push(Index::Small(u64::MAX));
        keys.push(Index::Big(Box::new(BigUint::from(1u32) << 100usize)));
        let mut state = 0x9e3779b97f4a7c15u64;
        for step in 0..3000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let key = keys[if step < 300 {
                step
            } else {
                state as usize % keys.len()
            }]
            .clone();
            let value = if step % 7 == 0 {
                u32::MAX
            } else {
                state as u32
            };
            reference.insert(key.clone(), value);
            table.insert(key, value);
            for key in &keys {
                assert_eq!(table.get(key), reference.get(key).copied());
                assert_eq!(table.contains_key(key), reference.contains_key(key));
            }
        }
    }

    #[test]
    fn index_map_identity_prefix_materialization_and_rollback() {
        let mut map = IndexMap::default();
        for i in 0..4u32 {
            assert!(map.fresh(u64::from(i)).is_some());
            map.push_fresh(i);
        }
        assert_eq!(map.identity, 4);
        assert!(map.dense.is_empty());
        assert_eq!(map.dense_values(), vec![0, 1, 2, 3]);
        assert_eq!(map.next(2), Some(2));
        assert_eq!(map.next(4), None);

        // Diverging entry appends to dense without materializing identity prefix.
        map.begin();
        map.push_fresh(99);
        assert_eq!(map.identity, 4);
        assert_eq!(map.dense, vec![99]);
        assert_eq!(map.next(4), Some(99));
        // Overwriting inside identity prefix materializes and still rolls back.
        map.begin();
        map.insert(Index::Small(1), 77);
        assert_eq!(map.identity, 0);
        assert_eq!(map.get(&Index::Small(1)), Some(77));
        map.rollback();
        assert_eq!(map.dense_values(), vec![0, 1, 2, 3, 99]);
        map.rollback();
        assert_eq!(map.dense_values(), vec![0, 1, 2, 3]);
    }

    #[test]
    fn index_map_identity_prefix_matches_reference_with_nested_rollbacks() {
        let mut table = IndexMap::default();
        let mut reference: FxHashMap<Index, u32> = FxHashMap::default();
        let mut stack: Vec<FxHashMap<Index, u32>> = Vec::new();
        let mut keys = (0..64u64).map(Index::Small).collect::<Vec<_>>();
        keys.push(Index::Small(u64::MAX));
        keys.push(Index::Big(Box::new(BigUint::from(1u32) << 100usize)));
        let mut state = 0xd1b54a32d192ed03u64;
        let mut next_rand = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut saw_identity = false;
        let mut saw_materialized = false;
        for _ in 0..4000 {
            let r = next_rand();
            match r % 10 {
                // Begin nested transaction (up to depth 5).
                0 if stack.len() < 5 => {
                    stack.push(reference.clone());
                    table.begin();
                }
                // Commit innermost transaction.
                1 if !stack.is_empty() => {
                    stack.pop();
                    table.commit();
                }
                // Rollback innermost transaction.
                2 if !stack.is_empty() => {
                    reference = stack.pop().unwrap();
                    table.rollback();
                }
                // Sequential dense append via fresh/push_fresh, mostly identity values.
                3..=6 => {
                    let next_k = (table.identity + table.dense.len()) as u64;
                    if next_k < 64 && table.fresh(next_k).is_some() {
                        let value = if (r >> 8) % 5 != 0 {
                            next_k as u32
                        } else if (r >> 12) % 7 == 0 {
                            u32::MAX
                        } else {
                            (r >> 16) as u32
                        };
                        reference.insert(Index::Small(next_k), value);
                        table.push_fresh(value);
                    }
                }
                // Arbitrary key insert (in-range, identity-prefix overwrite, gap, or sparse).
                _ => {
                    let k_idx = (r >> 8) as usize % keys.len();
                    let key = keys[k_idx].clone();
                    let value = match &key {
                        Index::Small(k) if *k < 64 && (r >> 16) % 3 != 0 => *k as u32,
                        _ if (r >> 16) % 7 == 0 => u32::MAX,
                        _ => (r >> 24) as u32,
                    };
                    reference.insert(key.clone(), value);
                    table.insert(key, value);
                }
            }
            if table.identity > 0 {
                saw_identity = true;
            }
            if table.identity == 0 && !table.dense.is_empty() {
                saw_materialized = true;
            }
            for key in &keys {
                assert_eq!(table.get(key), reference.get(key).copied());
                assert_eq!(table.contains_key(key), reference.contains_key(key));
                if let Index::Small(k) = *key {
                    let expected = if (k as usize) < table.len() {
                        reference.get(key).copied()
                    } else {
                        None
                    };
                    assert_eq!(table.next(k), expected);
                }
            }
            // Check dense_values agrees with the dense prefix of the reference map.
            let dense_vals = table.dense_values();
            assert_eq!(dense_vals.len(), table.identity + table.dense.len());
            for (i, &v) in dense_vals.iter().enumerate() {
                assert_eq!(reference.get(&Index::Small(i as u64)).copied(), Some(v));
            }
        }
        while let Some(saved) = stack.pop() {
            reference = saved;
            table.rollback();
            for key in &keys {
                assert_eq!(table.get(key), reference.get(key).copied());
                assert_eq!(table.contains_key(key), reference.contains_key(key));
            }
        }
        assert!(saw_identity && saw_materialized);
    }

    #[test]
    fn one_shot_tracked_displays_match_full_read_and_resolve_untracked_via_intern() {
        let protected: Vec<&str> = crate::synthetic::SPELLINGS
            .iter()
            .copied()
            .chain([
                "False", "True.intro", "Eq.refl", "Nonempty.intro", "Iff.intro", "propext",
                "Classical.choice", "Quot.lift", "Quot.ind", "Quot.sound", "Lean.trustCompiler",
                "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.div", "Nat.mod", "Nat.gcd",
                "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
                "Nat.shiftRight",
            ])
            .collect();
        assert_eq!(
            protected.iter().copied().collect::<rustc_hash::FxHashSet<_>>().len(),
            50
        );
        let untracked = ["u", "_nested", "User.Module.Thm", "Mathlib.Algebra.Order.LongName"];

        // Build one valid NDJSON export containing all 50 protected names and untracked names.
        let mut ndjson = String::from("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n");
        let mut ids: FxHashMap<String, usize> = FxHashMap::default();
        let mut next_id = 1usize;
        let mut emit_name = |full: &str| {
            let mut pre = 0usize;
            let mut built = String::new();
            for part in full.split('.') {
                if !built.is_empty() {
                    built.push('.');
                }
                built.push_str(part);
                if let Some(&id) = ids.get(&built) {
                    pre = id;
                } else {
                    let id = next_id;
                    next_id += 1;
                    ndjson.push_str(&format!(
                        "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":\"{part}\"}}}}\n"
                    ));
                    ids.insert(built.clone(), id);
                    pre = id;
                }
            }
        };
        for &name in &protected {
            emit_name(name);
        }
        for &name in &untracked {
            emit_name(name);
        }

        let mut full = input_with(1);
        full.read(ndjson.as_bytes(), None).unwrap();
        let mut one_shot = input_with(1);
        one_shot.read_inner(ndjson.as_bytes(), None, true).unwrap();

        for &name in &protected {
            assert_eq!(
                one_shot.env.name_map().get(name).copied(),
                full.env.name_map().get(name).copied(),
                "protected name {name} resolution mismatch"
            );
            assert!(one_shot.env.name_map().get(name).is_some(), "missing protected {name}");
        }
        for &name in &untracked {
            assert!(one_shot.env.name_map().get(name).is_none(), "untracked {name} unexpectedly in name_map");
            let full_id = full.env.name_map()[name];
            assert_eq!(one_shot.env.names()[full_id as usize].as_ref(), name);
        }

        // Before `drop_intern_for_checking`, `Environment::name` resolves untracked names via `name_intern`
        // to the exact same handle created by `str_name_in(..., track_all_displays = false)`.
        let mut env = Environment::new();
        let mut buf = String::new();
        for &name in &untracked {
            let mut pre = 0;
            for part in name.split('.') {
                pre = env.str_name_in(pre, part, &mut buf, false);
            }
            assert!(env.name_map().get(name).is_none());
            assert_eq!(env.name(name), pre);
        }

        // End-to-end one-shot `read_and_check` matches `read` on real fixtures with literals and reserved builtins.
        for fixture in [
            crate::fixtures::text!("tests/nat-init").as_bytes(),
            crate::fixtures::text!("tests/reserved/prelude").as_bytes(),
        ] {
            let mut a = input_with(1);
            a.read(fixture, None).unwrap();
            let (res, count) = input_with(1).read_and_check(fixture, None);
            res.unwrap();
            assert_eq!(count, a.count);
        }
    }

    #[test]
    fn monotonic_deps_ok_and_ns_lex_order_behave_soundly() {
        // 1. Undeclared Const is rejected even in one-shot monotonic mode.
        let undeclared_const = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Missing\"}}
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Bad\"}}
{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}
";
        let (res, _) = input_with(1).read_and_check(undeclared_const.as_bytes(), None);
        assert!(res.is_err(), "undeclared const must be rejected");

        // 2. Forward-referenced Const (node built before declaration, used after) is accepted via fallback.
        let forward_const = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"B\"}}
{\"ie\":0,\"sort\":0}
{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}
";
        let (res, count) = input_with(1).read_and_check(forward_const.as_bytes(), None);
        res.unwrap();
        assert_eq!(count, 2);

        // 3. Proj on undeclared typeName is rejected even when struct expr has deps_ok = true.
        let undeclared_proj = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NoStruct\"}}
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Bad\"}}
{\"ie\":0,\"sort\":0}
{\"ie\":1,\"proj\":{\"idx\":0,\"struct\":0,\"typeName\":1}}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}
";
        let (res, _) = input_with(1).read_and_check(undeclared_proj.as_bytes(), None);
        assert!(res.is_err(), "undeclared proj typeName must be rejected");

        // 4. Nat literal without Nat support is rejected (deps_ok stays false for literals).
        let missing_nat = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Bad\"}}
{\"ie\":0,\"natVal\":\"7\"}
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}
";
        let (res, _) = input_with(1).read_and_check(missing_nat.as_bytes(), None);
        assert!(res.is_err(), "Nat literal without Nat must be rejected");

        // 5. ns_lex_order sorts by (generation, stripped namespace, original index),
        // keeping root-level names beside their dotted children (e.g. `Alpha` beside `Alpha.x`).
        let mut input = input_with(1);
        let prop = input.t.node(Node::Sort(0));
        for name in [
            "Beta.Two.x",
            "Alpha.One.Sub.c",
            "Alpha.One.a",
            "_private.Foo.Bar.0.Alpha.One.b",
            "Alpha",
            "Beta.Two.y",
        ] {
            axiom_named(&mut input, name, prop);
        }
        let order = ns_lex_order(&input.jobs, &input.env);
        assert_eq!(order, vec![4, 2, 3, 1, 0, 5]);

        // 6. reorder_jobs preserves topological dependencies on frozen arenas.
        let dep_src = input.env.name("DepSrc");
        let dep_use = input.env.name("DepUse");
        let dep_src_const = input.t.constant(dep_src, &[]);
        let arrow = input.t.node(Node::Pi(prop, prop));
        let bound = input.t.node(Node::Bound(0));
        let id = input.t.node(Node::Lam(prop, bound));
        input.declare(crate::declaration::Declaration::Definition {
            signature: crate::declaration::Signature { name: dep_src, params: vec![], ty: arrow },
            value: id,
            hints: crate::env::Hints::Abbrev,
            safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.declare(crate::declaration::Declaration::Definition {
            signature: crate::declaration::Signature { name: dep_use, params: vec![], ty: arrow },
            value: dep_src_const,
            hints: crate::env::Hints::Abbrev,
            safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.t.freeze();
        let ordered = reorder_jobs(&input.jobs, &input.t);
        assert_eq!(ordered.len(), input.jobs.len());
        let p_src = ordered.iter().position(|&i| input.jobs[i].decl.name == dep_src).unwrap();
        let p_use = ordered.iter().position(|&i| input.jobs[i].decl.name == dep_use).unwrap();
        assert!(p_src < p_use);

        // 7. A failing monotonic check_dependencies clears deps_ok so no speculatively marked
        // parent node survives and a repeated check still rejects the missing dependency.
        let mut mono = input_with(1);
        let missing = mono.env.name("Uninstalled");
        let missing_const = mono.t.constant(missing, &[]);
        let sort0 = mono.t.node(Node::Sort(0));
        let bad_pi = mono.t.node(Node::Pi(sort0, missing_const));
        mono.recording_deps = true;
        assert!(mono.check_dependencies(bad_pi).is_err());
        assert!(!mono.stream_memo.deps_ok(bad_pi));
        assert!(mono.check_dependencies(bad_pi).is_err());
    }

    #[test]
    fn fast_lines_commit_what_the_general_reader_commits() {
        let lines = [
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Linear é"}}"#,
            r#"{"in":3,"num":{"i":9999999999999999999,"pre":2}}"#,
            r#"{"il":1,"param":1}"#,
            r#"{"il":2,"succ":1}"#,
            r#"{"il":3,"max":[1,2]}"#,
            r#"{"il":4,"imax":[2,3]}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"bvar":0,"ie":1}"#,
            r#"{"const":{"name":1,"us":[]},"ie":2}"#,
            r#"{"const":{"name":2,"us":[1,0,1]},"ie":3}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":4}"#,
            r#"{"forallE":{"binderInfo":"instImplicit","body":4,"name":3,"type":0},"ie":5}"#,
            r#"{"ie":6,"lam":{"binderInfo":"default","body":1,"name":2,"type":5}}"#,
            r#"{"ie":7,"lam":{"binderInfo":"strictImplicit","body":6,"name":1,"type":2}}"#,
            r#"{"app":{"arg":7,"fn":6},"ie":8}"#,
            r#"{"ie":9,"letE":{"body":8,"name":1,"nondep":false,"type":0,"value":7}}"#,
            r#"{"ie":10,"letE":{"body":9,"name":2,"nondep":true,"type":5,"value":6}}"#,
            r#"{"ie":11,"proj":{"idx":0,"struct":10,"typeName":1}}"#,
            r#"{"const":{"name":1,"us":[0,1,2,3,4,1,2,3]},"ie":12}"#,
            r#"{"const":{"name":2,"us":[0,1,2,3,4,1,2,3,4]},"ie":13}"#,
        ];
        let (mut fast, mut general) = (input_with(1), input_with(1));
        let mut doc = crate::json::Document::default();
        let mut fast_lines = 0;
        for line in lines {
            match fast.fast_line(line.as_bytes()) {
                Some(len) => {
                    assert_eq!(len, line.len());
                    fast_lines += 1;
                }
                None => fast
                    .commit(crate::ingest::decode(&mut doc, line).unwrap())
                    .unwrap(),
            }
            general
                .commit(crate::ingest::decode(&mut doc, line).unwrap())
                .unwrap();
        }
        assert_eq!(fast_lines, lines.len());
        let (f, g) = (&mut fast.t, &mut general.t);
        let n = g.node_len();
        assert_eq!(f.node_len(), n);
        for e in 0..n as u32 {
            assert_eq!(f.unpack(e), g.unpack(e));
            assert_eq!(f.meta_at(e), g.meta_at(e));
        }
        let nl = g.u.levels.len();
        assert_eq!(f.u.levels.len(), nl);
        for l in 0..nl {
            assert_eq!(f.u.levels[l], g.u.levels[l]);
        }
        assert_eq!(fast.exprs.dense_values(), general.exprs.dense_values());
        assert_eq!(fast.levels.dense_values(), general.levels.dense_values());
        assert_eq!(fast.names.dense_values(), general.names.dense_values());
        let names = |i: &Input| {
            (0..i.env.names().len())
                .map(|k| i.env.names()[k].clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(&fast), names(&general));
        for other in [
            r#"{"app":{"arg":1, "fn":3},"ie":14}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":15}"#,
            r#"{"app":{"arg":1,"fn":3},"ie":13}"#,
            r#"{"app":{"arg":01,"fn":3},"ie":14}"#,
            r#"{"app":{"arg":99,"fn":3},"ie":14}"#,
            r#"{"in":4,"str":{"pre":1,"str":"a\"b"}}"#,
            r#"{"forallE":{"binderInfo":"other","body":4,"name":3,"type":0},"ie":14}"#,
            r#"{"ie":14,"letE":{"body":8,"name":1,"nondep":maybe,"type":0,"value":7}}"#,
            r#"{"ie":14,"proj":{"idx":0,"struct":99,"typeName":1}}"#,
            r#"{"il":5,"succ":99}"#,
        ] {
            assert!(fast.fast_line(other.as_bytes()).is_none(), "{other}");
        }
        assert_eq!(fast.t.node_len(), n);
        assert_eq!(fast.t.u.levels.len(), nl);
    }

    #[test]
    fn fast_declarations_commit_what_the_general_reader_commits() {
        let setup = [
            r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"B"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"u"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"C"}}"#,
            r#"{"il":1,"param":3}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"forallE":{"binderInfo":"default","body":0,"name":3,"type":0},"ie":1}"#,
            r#"{"ie":2,"lam":{"binderInfo":"default","body":0,"name":3,"type":0}}"#,
        ];
        let declarations = [
            r#"{"def":{"all":[1],"hints":{"regular":7},"levelParams":[3],"name":1,"safety":"safe","type":1,"value":2}}"#,
            r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[3],"name":2,"safety":"safe","type":1,"value":2}}"#,
            r#"{"thm":{"all":[4],"levelParams":[3],"name":4,"type":1,"value":2}}"#,
        ];
        let (mut fast, mut general) = (input_with(1), input_with(1));
        let mut doc = crate::json::Document::default();
        for line in setup {
            for input in [&mut fast, &mut general] {
                input
                    .commit(crate::ingest::decode(&mut doc, line).unwrap())
                    .unwrap();
            }
        }
        for line in declarations {
            let (d, value, theorem, len) = fast.fast_declaration(line.as_bytes()).unwrap();
            assert_eq!(len, line.len());
            fast.declaration(d, Some(value), theorem).unwrap();
            general
                .commit(crate::ingest::decode(&mut doc, line).unwrap())
                .unwrap();
        }
        assert_eq!(general.env.decls().len(), declarations.len());
        for (n, d) in general.env.decls().iter() {
            assert_eq!(format!("{:?}", fast.env.decls()[n]), format!("{d:?}"));
        }
        for other in [
            r#"{"def":{"all":[1],"hints":{"regular":7},"levelParams":[3],"name":1,"safety":"partial","type":1,"value":2}}"#,
            r#"{"def":{"all":[1],"hints":"other","levelParams":[3],"name":1,"safety":"safe","type":1,"value":2}}"#,
            r#"{"thm":{"all":[4],"levelParams":[3,3],"name":4,"type":1,"value":2}}"#,
            r#"{"thm":{"all":[9],"levelParams":[3],"name":4,"type":1,"value":2}}"#,
            r#"{"thm":{"all":[4],"levelParams":[3],"name":4,"type":1,"value":2},"x":0}"#,
            r#"{"thm":{"all":[4],"isUnsafe":false,"levelParams":[3],"name":4,"type":1,"value":2}}"#,
        ] {
            assert!(fast.fast_declaration(other.as_bytes()).is_none(), "{other}");
        }
    }

    #[test]
    fn json_records_preserve_all_written_keys() {
        let metadata = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";
        let bad = [
            crate::fixtures::text!("verification/driver-cases/duplicate-record").to_owned(),
            crate::fixtures::text!("verification/driver-cases/duplicate-escaped-record").to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.bad\",\"version\":\"3.1.0\"}}}\n".to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"😀\":0,\"\\ud83d\\ude00\":1}}\n"
                .to_owned(),
            format!(
                "{metadata}{{\"in\":{{\"$serde_json::private::Number\":\"1\"}},\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n"
            ),
            format!(
                "{metadata}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n{{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":1}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{{\"$serde_json::private::Number\":\"1\"}},\"type\":0}}}}\n"
            ),
        ];
        for source in bad {
            assert!(input_with(16).read(source.as_bytes(), None).is_err());
        }
        for source in [
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"left\":{\"shared\":0},\"right\":{\"shared\":1}}}\n".to_owned(),
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"text\":\"{\\\"x\\\":1,\\\"x\\\":2}\"}}\n".to_owned(),
            format!("{metadata}{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"$serde_json::private::Number\"}}}}\n"),
        ] {assert!(input_with(16).read(source.as_bytes(), None).is_ok());}
    }

    #[test]
    fn records_with_members_outside_the_format_are_malformed() {
        let prefix = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":1}\n",
        );
        for (valid, extended) in [
            (
                r#"{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":1}"#,
                r#"{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0,"pw":"never"},"ie":1}"#,
            ),
            (
                r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
                r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0,"value":0}}"#,
            ),
        ] {
            let read =
                |line: &str| input_with(1).read(format!("{prefix}{line}\n").as_bytes(), None);
            assert!(read(valid).is_ok(), "{valid}");
            assert!(read(extended).is_err(), "{extended}");
        }
    }

    #[test]
    fn let_annotations_are_checked_even_when_unused() {
        for (source, valid) in [
            (
                crate::fixtures::text!("verification/typing-cases/bad-let-annotation"),
                false,
            ),
            (
                crate::fixtures::text!("verification/typing-cases/good-let-annotation"),
                true,
            ),
        ] {
            for threads in [1, 16] {
                assert_eq!(
                    input_with(threads).read(source.as_bytes(), None).is_ok(),
                    valid
                );
            }
        }
    }

    #[test]
    fn counterexamples_have_no_accepted_set_theoretic_model() {
        for threads in [1, 2, 16, 256] {
            for source in [
                crate::fixtures::text!("verification/counterexamples/arithmetic-false"),
                crate::fixtures::text!("verification/counterexamples/universe-membership"),
                crate::fixtures::text!("verification/counterexamples/nat-false"),
                crate::fixtures::text!("verification/counterexamples/false-constructor"),
                crate::fixtures::text!("verification/counterexamples/string-false"),
                crate::fixtures::text!("verification/counterexamples/string-wrong-constructor"),
            ] {
                assert!(input_with(threads).read(source.as_bytes(), None).is_err());
            }
        }
    }

    #[test]
    fn string_literals_require_the_support_of_their_character_codes() {
        let source = crate::fixtures::text!("verification/counterexamples/string-literal-missing-nat-support");
        for threads in [1, 2, 4] {
            let error = input_with(threads)
                .read(source.as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("reserved declaration kind mismatch: Nat"),
                "{error}"
            );
        }
        // Without a fake `Nat` axiom, `String` + `List` + `Char` axioms still fail for missing `Nat` literal support.
        let without_nat = source.replace(
            "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
            "",
        ).replace(
            "{\"ie\":4,\"forallE\":{\"name\":0,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":4,\"forallE\":{\"name\":0,\"type\":2,\"body\":2,\"binderInfo\":\"default\"}}\n",
        );
        for threads in [1, 2, 4] {
            let error = input_with(threads)
                .read(without_nat.as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("unknown constant Nat"),
                "{error}"
            );
        }
    }

    #[test]
    fn excluded_axioms_are_still_accepted() {
        for source in [
            crate::fixtures::text!("verification/counterexamples/sorry-axiom"),
            crate::fixtures::text!("verification/counterexamples/excluded-axiom-use"),
        ] {
            for threads in [1, 2, 16] {
                input_with(threads).read(source.as_bytes(), None).unwrap();
            }
        }
    }

    /// A safe definition `k : Type := (fun (_ : Prop) => Bool) ax` over an unapproved axiom `ax`, then a block
    /// that ignores `k`, one with a field of type `k`, and one whose constructor typechecks only by unfolding `k`.
    /// The control replaces `Bool` by `False` in `k`'s body, so the last block's constructor is ill-typed.
    #[test]
    fn excluded_definition_dependents_are_accepted() {
        for source in [
            crate::fixtures::text!("verification/counterexamples/excluded-definition-plain-block"),
            crate::fixtures::text!("verification/counterexamples/excluded-definition-block-field"),
            crate::fixtures::text!("verification/counterexamples/excluded-definition-block-index"),
        ] {
            for threads in [1, 2, 16] {
                input_with(threads).read(source.as_bytes(), None).unwrap();
            }
        }
        let control =
            crate::fixtures::text!("verification/counterexamples/excluded-definition-control");
        for threads in [1, 2, 16] {
            let error = input_with(threads)
                .read(control.as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("application type mismatch"),
                "{error}"
            );
        }
    }

    #[test]
    fn custom_nat_definition_uses_its_supplied_computation_rules() {
        let source = crate::fixtures::text!("verification/counterexamples/arithmetic-ordinary");
        for threads in [1, 2, 16] {
            input_with(threads).read(source.as_bytes(), None).unwrap();
        }
    }
    #[test]
    fn literal_constructor_typing_accepts_valid_custom_string_definitions() {
        let source = crate::fixtures::text!("verification/counterexamples/string-ordinary");
        for threads in [1, 2, 16] {
            input_with(threads).read(source.as_bytes(), None).unwrap();
        }
    }
    #[test]
    fn proposition_valued_string_package_rejects_literals_and_does_not_expand() {
        let source = crate::fixtures::text!("verification/counterexamples/string-ordinary");
        let mut package = String::new();
        let mut literals = String::new();
        let mut doc = crate::json::Document::default();
        for line in source.lines() {
            let record = doc.parse(line).unwrap();
            if let Some(def) = record.get("def") {
                let name = def.field("name").unwrap().as_u64().unwrap();
                if name == 1_000_000_000_004 {
                    package.push_str(r#"{"ie":1000000000100,"sort":0}
{"axiom":{"name":1000000000004,"levelParams":[],"type":1000000000100,"isUnsafe":false}}
"#);
                    continue;
                }
                if name == 1_000_000_000_017 {
                    package.push_str(r#"{"axiom":{"name":1000000000017,"levelParams":[],"type":1000000000014,"isUnsafe":false}}
"#);
                    continue;
                }
                if [1_000_000_000_019, 1_000_000_000_021, 1_000_000_000_023].contains(&name) {
                    literals.push_str(line);
                    literals.push('\n');
                    continue;
                }
            }
            package.push_str(line);
            package.push('\n');
        }
        for threads in [1, 2, 4] {
            let error = input_with(threads)
                .read(format!("{package}{literals}").as_bytes(), None)
                .unwrap_err();
            assert!(
                error.to_string().contains("string literal requires the canonical String package"),
                "{error}"
            );
            let mut input = input_with(threads);
            input.read(package.as_bytes(), None).unwrap();
            let char_ = input.t.constant(input.env.name("Char"), &[]);
            let nil = input.t.constant(input.env.name("List.nil"), &[0]);
            let list = input.t.app(nil, char_);
            let of_list = input.t.constant(input.env.name("String.ofList"), &[]);
            let expansion = input.t.app(of_list, list);
            let literal = input.node(Node::Str(std::sync::Arc::new(String::new())));
            let string = input.t.constant(input.env.name("String"), &[]);
            let prop = input.node(Node::Sort(0));
            let closed = input.node(Node::Let(string, literal, prop));
            // Opening the binder or reducing the unused let would discard the literal.
            for error in [
                input.whnf_under(vec![], closed, 1).unwrap_err(),
                input.infer_under(vec![], literal, 0).unwrap_err(),
                input.is_def_eq_under(vec![], closed, prop, 0).unwrap_err(),
                input.is_def_eq_under(vec![], prop, closed, 0).unwrap_err(),
            ] {
                assert!(error.to_string().contains("string literal requires the canonical String package"), "{error}");
            }
            assert_eq!(input.whnf_under(vec![], prop, 0).unwrap(), prop);
            let mut checker = crate::check::Checker::new(
                crate::limits::Config::DEFAULT,
                std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![],
            );
            let error = checker.defeq(literal, expansion).unwrap_err();
            assert_eq!(error.to_string(), "string literal requires the canonical String package");
        }
    }

    /// A query refuses a universe parameter or a term that is not one of the input's handles, before anything else,
    /// as a declaration does.
    #[test]
    fn a_query_refuses_unknown_handles() {
        let mut input = input_with(1);
        let prop = input.node(Node::Sort(0));
        let (name, expr) = (u32::MAX, u32::MAX);
        for error in [
            input.whnf_under(vec![name], prop, 0).unwrap_err(),
            input.infer_under(vec![name], prop, 0).unwrap_err(),
            input.is_def_eq_under(vec![name], prop, prop, 0).unwrap_err(),
        ] {
            assert_eq!(error.to_string(), "unknown name handle");
        }
        for error in [
            input.whnf_under(vec![], expr, 0).unwrap_err(),
            input.infer_under(vec![], expr, 0).unwrap_err(),
            input.is_def_eq_under(vec![], prop, expr, 0).unwrap_err(),
            input.is_def_eq_under(vec![], expr, prop, 0).unwrap_err(),
        ] {
            assert_eq!(error.to_string(), "unknown expression handle");
        }
        assert_eq!(input.whnf_under(vec![], prop, 0).unwrap(), prop);
    }

    #[test]
    fn string_literals_do_not_reduce_through_parameterized_list_constructors() {
        let generated = crate::fixtures::text!("verification/counterexamples/string-list-constructor");
        for threads in [1, 2, 4] {
            let error = input_with(threads).read(generated.as_bytes(), None).unwrap_err();
            assert!(error.to_string().contains("badReduction"), "{error}");
            assert!(matches!(error.exception(), crate::error::KernelException::DeclTypeMismatch { .. }), "{error}");
        }
    }

    #[test]
    fn long_string_constructor_inference_uses_checked_tail_results() {
        let source = crate::fixtures::text!("verification/counterexamples/string-ordinary");
        let mut generated = String::new();
        let mut doc = crate::json::Document::default();
        for line in source.lines() {
            let record = doc.parse(line).unwrap();
            match record.get("strVal") {
                Some(_) => generated.push_str(&format!(
                    "{{\"ie\":{},\"strVal\":\"{}\"}}",
                    record.field("ie").unwrap().as_u64().unwrap(),
                    "a".repeat(20_000)
                )),
                None => generated.push_str(line),
            }
            generated.push('\n');
        }
        input_with(2).read(generated.as_bytes(), None).unwrap();
    }
    #[test]
    fn indices_and_numeric_name_components_are_unbounded_naturals() {
        let source = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":184467440737095516160,"str":{"pre":0,"str":"test"}}
{"in":2,"num":{"pre":184467440737095516160,"i":340282366920938463463374607431768211456}}
{"ie":184467440737095516161,"sort":0}
{"il":1,"succ":0}
{"ie":1,"sort":1}
{"def":{"name":2,"levelParams":[],"type":1,"value":184467440737095516161,"hints":"abbrev","safety":"safe","all":[2]}}
"#;
        let mut input = input_with(1);
        input.read(source.as_bytes(), None).unwrap();
        assert_eq!(input.count, 1);
    }

    #[test]
    fn batches_do_not_allow_forward_references() {
        let text = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"future"}}
{"in":2,"str":{"pre":0,"str":"bad"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"abbrev","safety":"safe","all":[2]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
"#;
        let mut input = input_with(2);
        assert!(
            input
                .read(text.as_bytes(), None)
                .unwrap_err()
                .to_string()
                .contains("unknown constant")
        );
    }

    #[test]
    fn the_first_failing_declaration_is_reported_whatever_the_schedule() {
        let mut text = String::from(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"ie\":0,\"sort\":0}\n{\"il\":1,\"succ\":0}\n{\"ie\":1,\"sort\":1}\n",
        );
        // `Sort 0 : Sort 1` holds and `Sort 0 : Sort 0` fails, from the 1000th
        // declaration on at every 50th.
        for i in 1..4000 {
            let ty = if i >= 1000 && i % 50 == 0 { 0 } else { 1 };
            text.push_str(&format!(
                "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"D{i}\"}}}}\n{{\"def\":{{\"name\":{i},\"levelParams\":[],\"type\":{ty},\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{i}]}}}}\n"
            ));
        }
        let first = input_with(1)
            .read(text.as_bytes(), None)
            .unwrap_err()
            .to_string();
        assert!(first.starts_with("D1000: "), "{first}");
        for threads in [2, 16, 256] {
            for _ in 0..4 {
                let error = input_with(threads).read(text.as_bytes(), None).unwrap_err();
                assert_eq!(error.to_string(), first);
            }
        }
    }

    #[test]
    fn later_ingest_or_duplicate_error_does_not_preempt_earlier_queued_type_error() {
        let mut prefix = String::from(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"ie\":0,\"sort\":0}\n{\"il\":1,\"succ\":0}\n{\"ie\":1,\"sort\":1}\n",
        );
        // Job 0 is ill-typed (`Sort 0 : Sort 0`), followed by valid definitions.
        prefix.push_str(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}\n",
        );
        for i in 2..=65 {
            prefix.push_str(&format!(
                "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"D{i}\"}}}}\n{{\"def\":{{\"name\":{i},\"levelParams\":[],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{i}]}}}}\n"
            ));
        }
        let mut with_dup = prefix.clone();
        with_dup.push_str(
            "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}\n",
        );
        let err = input_with(1).read(with_dup.as_bytes(), None).unwrap_err();
        assert_eq!(crate::verified_driver::status(Some(&err)), 1);
        let error = err.to_string();
        assert!(error.starts_with("Bad: "), "expected earlier type error for Bad, got: {error}");

        let mut with_parse = prefix.clone();
        with_parse.push_str("{not valid json\n");
        let err = input_with(1).read(with_parse.as_bytes(), None).unwrap_err();
        assert_eq!(crate::verified_driver::status(Some(&err)), 1);
        let error = err.to_string();
        assert!(error.starts_with("Bad: "), "expected earlier type error for Bad, got: {error}");

        // Exit code preservation: earlier exit-code-1 type error beats a later exit-code-2 decline.
        // An inductive whose type reduces `Nat.pow 2 (2^32)` declines with exit code 2 on its own.
        let nat_ref = crate::fixtures::text!("tests/nat-init");
        let decline_inductive = concat!(
            "{\"il\":1000001,\"succ\":0}\n",
            "{\"il\":1000002,\"succ\":1000001}\n",
            "{\"ie\":1000000,\"sort\":0}\n",
            "{\"ie\":1000001,\"sort\":1000001}\n",
            "{\"ie\":1000002,\"const\":{\"name\":$Nat$,\"us\":[]}}\n",
            "{\"ie\":1000003,\"const\":{\"name\":$Nat.rec$,\"us\":[1000002]}}\n",
            "{\"ie\":1000004,\"const\":{\"name\":$Nat.pow$,\"us\":[]}}\n",
            "{\"ie\":1000005,\"natVal\":\"2\"}\n",
            "{\"ie\":1000006,\"natVal\":\"4294967296\"}\n",
            "{\"ie\":1000007,\"app\":{\"fn\":1000004,\"arg\":1000005}}\n",
            "{\"ie\":1000008,\"app\":{\"fn\":1000007,\"arg\":1000006}}\n",
            "{\"ie\":1000009,\"lam\":{\"name\":0,\"type\":1000002,\"body\":1000001,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":1000010,\"lam\":{\"name\":0,\"type\":1000001,\"body\":1000000,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":1000011,\"lam\":{\"name\":0,\"type\":1000002,\"body\":1000010,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":1000012,\"app\":{\"fn\":1000003,\"arg\":1000009}}\n",
            "{\"ie\":1000013,\"app\":{\"fn\":1000012,\"arg\":1000000}}\n",
            "{\"ie\":1000014,\"app\":{\"fn\":1000013,\"arg\":1000011}}\n",
            "{\"ie\":1000015,\"app\":{\"fn\":1000014,\"arg\":1000008}}\n",
            "{\"in\":1000001,\"str\":{\"pre\":0,\"str\":\"DeclineInd\"}}\n",
            "{\"inductive\":{\"types\":[{\"name\":1000001,\"levelParams\":[],\"type\":1000015,\"numParams\":0,\"numIndices\":0,\"all\":[1000001],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false}],\"ctors\":[],\"recs\":[]}}\n",
        )
        .replace("$Nat$", &crate::fixtures::name_id(nat_ref, "Nat").to_string())
        .replace("$Nat.rec$", &crate::fixtures::name_id(nat_ref, "Nat.rec").to_string())
        .replace("$Nat.pow$", &crate::fixtures::name_id(nat_ref, "Nat.pow").to_string());
        let mut control = String::from(nat_ref);
        control.push_str(&decline_inductive);
        let control_err = input_with(1).read(control.as_bytes(), None).unwrap_err();
        assert_eq!(
            crate::verified_driver::status(Some(&control_err)),
            2,
            "expected exit-code-2 decline for control, got: {control_err}"
        );

        let mut with_decline = String::from(nat_ref);
        with_decline.push_str("{\"il\":1000001,\"succ\":0}\n{\"il\":1000002,\"succ\":1000001}\n{\"ie\":1000000,\"sort\":0}\n{\"ie\":1000001,\"sort\":1000001}\n");
        with_decline.push_str(
            "{\"in\":1000002,\"str\":{\"pre\":0,\"str\":\"Bad\"}}\n{\"def\":{\"name\":1000002,\"levelParams\":[],\"type\":1000000,\"value\":1000000,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1000002]}}\n",
        );
        for i in 0..64 {
            let id = 1000003 + i;
            with_decline.push_str(&format!(
                "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"D{id}\"}}}}\n{{\"def\":{{\"name\":{id},\"levelParams\":[],\"type\":1000001,\"value\":1000000,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{id}]}}}}\n"
            ));
        }
        // Skip the duplicate il/ie header lines from `decline_inductive` (reusing 1000000/1000001).
        for line in decline_inductive.lines().skip(4) {
            with_decline.push_str(line);
            with_decline.push('\n');
        }
        let err = input_with(1).read(with_decline.as_bytes(), None).unwrap_err();
        assert_eq!(crate::verified_driver::status(Some(&err)), 1);
        let error = err.to_string();
        assert!(error.starts_with("Bad: "), "expected earlier type error for Bad, got: {error}");
    }
}

#[path = "parse/closed_tests.rs"]
mod closed_tests;

#[path = "parse/mutual_tests.rs"]
mod mutual_tests;

mod redeclaration_tests {
    use super::*;
    use crate::declaration::{Declaration, Signature};
    #[test]
    fn identical_typed_declaration_does_not_queue_or_copy_the_environment() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.name("A");
        let ty = input.t.node(Node::Sort(0));
        let declaration = Declaration::Axiom {
            signature: Signature { name, params: vec![], ty }, unsafe_: false,
        };
        input.declare(declaration.clone()).unwrap();
        let label = input.env.decls_label();
        let count = input.count;
        let jobs = input.jobs.len();
        input.declare(declaration).unwrap();
        // The declarations were neither written nor copied.
        assert_eq!(input.env.decls_label(), label);
        assert_eq!(input.count, count);
        assert_eq!(input.jobs.len(), jobs);
        input.flush().unwrap();
    }

    #[test]
    fn decimal_counter_and_has_duplicates_match_exact_semantics() {
        // Test DecimalCounter across digit-width carries (1->2, 7->8, 8->9, 10->11, 14->15),
        // short-slice fallback (< 16 bytes), EOF without newline, and trailing-byte rejection.
        for start in [
            0usize,
            8,
            98,
            9_999_998,
            99_999_998,
            999_999_998,
            99_999_999_999_998,
            usize::MAX - 2,
        ] {
            let mut dc = DecimalCounter::new(start);
            for offset in 0..5 {
                let Some(n) = start.checked_add(offset) else { break };
                let with_eol = format!("{n}}}\npadding_bytes_012345");
                let mut c = Exact::new(with_eol.as_bytes());
                assert_eq!(dc.match_with_brace_eol(&mut c), Some(true));
                assert_eq!(c.remaining(), b"padding_bytes_012345");

                // End-of-block without trailing newline (hits cold fallback for <= 14 digits).
                let short = format!("{n}}}");
                let mut cs = Exact::new(short.as_bytes());
                assert_eq!(dc.match_with_brace_eol(&mut cs), Some(false));
                assert_eq!(cs.remaining(), b"");

                // Trailing newline at end of block (< 16 bytes for small n).
                let short_nl = format!("{n}}}\n");
                let mut csn = Exact::new(short_nl.as_bytes());
                assert_eq!(dc.match_with_brace_eol(&mut csn), Some(true));
                assert_eq!(csn.remaining(), b"");

                // Trailing garbage before newline must fail.
                let trailing_space = format!("{n}}} \npadding_bytes_012345");
                let mut ct = Exact::new(trailing_space.as_bytes());
                assert_eq!(dc.match_with_brace_eol(&mut ct), None);

                // Digits-only match followed by comma (as in `lam`).
                let lam = format!("{n},\"lam\":padding_012345");
                let mut cl = Exact::new(lam.as_bytes());
                assert!(dc.match_digits(&mut cl).is_some());
                assert!(cl.remaining().starts_with(b",\"lam\":"));

                // Wrong trailing digit or prefix-only match must fail `match_with_brace_eol`.
                let wrong = format!("{}0}}\npadding_bytes_012345", n);
                let mut cw = Exact::new(wrong.as_bytes());
                assert_eq!(dc.match_with_brace_eol(&mut cw), None);
                if let Some(next_n) = n.checked_add(1) {
                    let other = format!("{next_n}}}\npadding_bytes_012345");
                    let mut co = Exact::new(other.as_bytes());
                    assert_eq!(dc.match_with_brace_eol(&mut co), None);
                    dc.bump();
                }
            }
        }

        // Test `has_duplicates` across empty, singleton, small-slice (<= 16), and hash-set (> 16) sizes.
        assert!(!has_duplicates(&[]));
        assert!(!has_duplicates(&[7]));
        for len in [2usize, 3, 15, 16, 17, 32] {
            let unique: Vec<Name> = (0..len as u32).collect();
            assert!(!has_duplicates(&unique));
            let mut dup = unique.clone();
            dup[len - 1] = unique[0];
            assert!(has_duplicates(&dup));
            let mut dup_adj = unique.clone();
            dup_adj[len - 1] = unique[len - 2];
            assert!(has_duplicates(&dup_adj));
        }
    }

    #[test]
    fn ns_key_strips_private_prefix_and_last_segment() {
        for (input, expected) in [
            ("", ""),
            ("Nat", "Nat"),
            ("Nat.add", "Nat"),
            ("Mathlib.Data.Nat.add", "Mathlib.Data.Nat"),
            (".leading", ""),
            ("trailing.", "trailing"),
            ("_private.Mod.0.Nat.add", "Nat"),
            ("_private.Mod.0.Nat", "Nat"),
            ("_private.Mod.0.A.B.c", "A.B"),
            ("_private.Mod.foo", "Mod"),
            ("_private.Mod", "Mod"),
            ("_private.", ""),
            ("_private..0.", ""),
            ("_private..0.Nat.add", "Nat"),
            ("_private.α.0.β.γ", "β"),
            ("α.β.γ", "α.β"),
        ] {
            assert_eq!(ns_key(input), expected, "input={input:?}");
        }
    }

    /// A post-check store carrying large `BigUint` numerals exceeds scaled `CheckingBudget` thresholds
    /// via `Store::size()`/`Store::live_size()` and is released immediately instead of being kept across
    /// subsequent small declarations.
    #[test]
    fn check_one_releases_big_numeral_store_before_next_tiny_declaration() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let nat = env.str_name(0, "Nat");
        let p_name = env.str_name(0, "P");
        let mk_name = env.str_name(0, "mkP");
        let prop = t.node(Node::Sort(0));
        let l1 = t.succ(0);
        let type0 = t.node(Node::Sort(l1));
        let nat_c = t.constant(nat, &[]);
        let b0 = t.node(Node::Bound(0));
        let nat_to_prop = t.node(Node::Pi(nat_c, prop));
        let p_c = t.constant(p_name, &[]);
        let p_b0 = t.node(Node::App(p_c, b0));
        let mk_ty = t.node(Node::Pi(nat_c, p_b0));
        for (name, ty) in [(nat, type0), (p_name, nat_to_prop), (mk_name, mk_ty)] {
            env.insert(Decl {
                name,
                params: vec![],
                ty,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        let big_name = env.str_name(0, "big_lit");
        let tiny_name = env.str_name(0, "tiny_prop");
        // Build a check whose def-eq evaluates a 512 KiB numeral literal (`P ((fun x => x) big) == P big`),
        // interning the numeral in `Store::nats` while leaving table memory tiny (< 32 KiB).
        let big_nat = t.node(Node::Nat(std::sync::Arc::new(
            num_bigint::BigUint::from(1u32) << (512 * 1024 * 8),
        )));
        let id_nat = t.node(Node::Lam(nat_c, b0));
        let redex_nat = t.node(Node::App(id_nat, big_nat));
        let mk_c = t.constant(mk_name, &[]);
        let big_ty = t.node(Node::App(p_c, big_nat));
        let big_val = t.node(Node::App(mk_c, redex_nat));
        let big_decl = std::sync::Arc::new(Decl {
            name: big_name,
            params: vec![],
            ty: big_ty,
            kind: Kind::Definition { value: big_val, hints: Hints::Regular(1) },
            unsafe_: false,
            partial: false,
            identity: None,
        });
        let tiny_decl = std::sync::Arc::new(Decl {
            name: tiny_name,
            params: vec![],
            ty: type0,
            kind: Kind::Definition { value: prop, hints: Hints::Regular(1) },
            unsafe_: false,
            partial: false,
            identity: None,
        });
        t.freeze();
        let (fork, lease) = t.fork_leased();
        let base = fork.checkpoint();
        let mut names: crate::synthetic::Resolutions = [None; crate::synthetic::SPELLINGS.len()];
        let nat_slot = crate::synthetic::SPELLINGS.iter().position(|&s| s == "Nat").unwrap();
        names[nat_slot] = Some(nat);
        let ctx = std::sync::Arc::new(crate::synthetic::Context::new(1, names, None));
        let big_job = Job {
            decl: big_decl,
            value: Some(big_val),
            theorem: false,
            context: std::sync::Arc::clone(&ctx),
            limits: crate::limits::Limits::none(),
        };
        let tiny_job = Job {
            decl: tiny_decl,
            value: Some(prop),
            theorem: false,
            context: ctx,
            limits: crate::limits::Limits::none(),
        };

        // Scaled budget (base 64 KiB, max 128 KiB): 512 KiB numeral > 3 * 128 KiB triggers `Release`.
        let mut budget = CheckingBudget::new(64 << 10, 128 << 10);
        let (fork, store, r1) = check_one(fork, &env, Store::default(), &big_job, base, &mut budget);
        assert!(r1.is_ok(), "big numeral check failed: {r1:?}");
        assert!(budget.large_release, "expected StoreAction::Release after 512 KiB numeral check");
        assert_eq!(store.live_size(), Store::default().live_size());
        assert_eq!(store.expected_nats_bytes(), 0);

        // Following tiny declaration runs cleanly on the released store without retaining big numerals.
        let (fork, store2, r2) = check_one(fork, &env, store, &tiny_job, base, &mut budget);
        assert!(r2.is_ok(), "tiny declaration check failed: {r2:?}");
        assert_eq!(store2.expected_nats_bytes(), 0);
        drop(fork);
        t.retire(lease);
    }
}
