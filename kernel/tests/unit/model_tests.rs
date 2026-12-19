//! An independent, extensional finite-set interpreter of the task's reading.
//! These are semantic tests, not a finite approximation to inaccessible universes
//! and not a universal proof. Unsupported/infeasibly large readings are counted.
use crate::{check::Checker, env::*, term::*};
use std::collections::{BTreeMap, HashMap};

type Set = usize;
#[derive(Default)]
struct Sets {
    elements: Vec<Vec<Set>>,
    intern: BTreeMap<Vec<Set>, Set>,
}
impl Sets {
    fn set(&mut self, mut xs: Vec<Set>) -> Set {
        xs.sort_unstable();
        xs.dedup();
        if let Some(&s) = self.intern.get(&xs) {
            return s;
        }
        let s = self.elements.len();
        self.elements.push(xs.clone());
        self.intern.insert(xs, s);
        s
    }
    fn pair(&mut self, a: Set, b: Set) -> Set {
        let singleton = self.set(vec![a]);
        let both = self.set(vec![a, b]);
        self.set(vec![singleton, both])
    }
    fn graph(&mut self, pairs: &[(Set, Set)]) -> Set {
        let pairs = pairs.iter().map(|&(a, b)| self.pair(a, b)).collect();
        self.set(pairs)
    }
    fn contains(&self, s: Set, x: Set) -> bool {
        self.elements[s].binary_search(&x).is_ok()
    }
}
struct Reading {
    sets: Sets,
    proof: Set,
    false_: Set,
    true_: Set,
    prop: Set,
    constants: HashMap<Name, Set>,
}
#[derive(Debug)]
enum Outside {
    HigherUniverse,
    NotFunction,
    TooLarge,
    Unknown,
}
impl Reading {
    fn new() -> Self {
        let mut sets = Sets::default();
        let false_ = sets.set(vec![]);
        // von Neumann 3 is neither a Kuratowski pair nor a graph: it
        // contains the empty set. Its cardinality also prevents a pair's
        // singleton/doubleton members from being the proof marker.
        let one = sets.set(vec![false_]);
        let two = sets.set(vec![false_, one]);
        let proof = sets.set(vec![false_, one, two]);
        let true_ = sets.set(vec![proof]);
        let prop = sets.set(vec![false_, true_]);
        Self {
            sets,
            proof,
            false_,
            true_,
            prop,
            constants: HashMap::new(),
        }
    }
    fn truth(&self, s: Set) -> bool {
        s == self.false_ || s == self.true_
    }
    fn application(&self, f: Set, a: Set) -> Result<Set, Outside> {
        if f == self.proof {
            return Ok(self.proof);
        }
        // Decode actual Kuratowski pairs, independently of the term checker.
        for &p in &self.sets.elements[f] {
            let members = &self.sets.elements[p];
            for &singleton in members {
                if self.sets.elements[singleton] != [a] {
                    continue;
                }
                for &both in members {
                    let xs = &self.sets.elements[both];
                    if !xs.contains(&a) {
                        continue;
                    }
                    if xs.len() == 1 && members.len() == 1 {
                        return Ok(a);
                    }
                    if xs.len() == 2 {
                        return Ok(*xs.iter().find(|&&x| x != a).unwrap());
                    }
                }
            }
        }
        Err(Outside::NotFunction)
    }
    fn eval(
        &mut self,
        t: &Terms,
        e: Expr,
        ctx: &mut Vec<Set>,
        fuel: &mut usize,
    ) -> Result<Set, Outside> {
        if *fuel == 0 {
            return Err(Outside::TooLarge);
        }
        *fuel -= 1;
        let view = t.view_node(e);
        match view {
            crate::term::NodeView::Sort(0) => Ok(self.prop),
            crate::term::NodeView::Sort(_) => Err(Outside::HigherUniverse),
            crate::term::NodeView::Bound(i) => ctx
                .len()
                .checked_sub(i as usize + 1)
                .map(|i| ctx[i])
                .ok_or(Outside::Unknown),
            crate::term::NodeView::Const(n, _) => self.constants.get(&n).copied().ok_or(Outside::Unknown),
            crate::term::NodeView::App(f, a) => {
                let f = self.eval(t, f, ctx, fuel)?;
                let a = self.eval(t, a, ctx, fuel)?;
                self.application(f, a)
            }
            crate::term::NodeView::Let(_, v, b) => {
                let v = self.eval(t, v, ctx, fuel)?;
                ctx.push(v);
                let result = self.eval(t, b, ctx, fuel);
                ctx.pop();
                result
            }
            crate::term::NodeView::Lam(a, b) | crate::term::NodeView::Pi(a, b) => {
                let a = self.eval(t, a, ctx, fuel)?;
                let domain = self.sets.elements[a].clone();
                if domain.len() > 6 {
                    return Err(Outside::TooLarge);
                }
                let mut fibres = Vec::new();
                for &x in &domain {
                    ctx.push(x);
                    let y = self.eval(t, b, ctx, fuel);
                    ctx.pop();
                    fibres.push(y?);
                }
                if matches!(view, crate::term::NodeView::Lam(..)) {
                    if fibres.iter().all(|&s| s == self.proof) {
                        return Ok(self.proof);
                    }
                    return Ok(self
                        .sets
                        .graph(&domain.into_iter().zip(fibres).collect::<Vec<_>>()));
                }
                if fibres.iter().all(|&s| self.truth(s)) {
                    return Ok(if fibres.contains(&self.false_) {
                        self.false_
                    } else {
                        self.true_
                    });
                }
                let mut functions: Vec<Vec<(Set, Set)>> = vec![vec![]];
                for (&x, &fibre) in domain.iter().zip(&fibres) {
                    let mut next = Vec::new();
                    for f in functions {
                        for &y in &self.sets.elements[fibre] {
                            let mut g = f.clone();
                            g.push((x, y));
                            next.push(g);
                            if next.len() > 128 {
                                return Err(Outside::TooLarge);
                            }
                        }
                    }
                    functions = next;
                }
                let fs = functions.iter().map(|f| self.sets.graph(f)).collect();
                Ok(self.sets.set(fs))
            }
            _ => Err(Outside::Unknown),
        }
    }
    fn closed(&mut self, t: &Terms, e: Expr) -> Result<Set, Outside> {
        self.eval(t, e, &mut Vec::new(), &mut 20_000)
    }
}
fn constant(
    t: &mut Terms,
    env: &mut Environment,
    model: &mut Reading,
    name: &str,
    ty: Expr,
    value: Set,
) -> Expr {
    let name = env.name(name);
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
    model.constants.insert(name, value);
    t.constant(name, &[])
}
fn random(state: &mut u64, n: usize) -> usize {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    (*state % n as u64) as usize
}
fn generate(t: &mut Terms, leaves: &[Expr], state: &mut u64, depth: usize, bound: usize) -> Expr {
    if depth == 0 || random(state, 5) == 0 {
        if bound > 0 && random(state, 3) == 0 {
            return t.node(Node::Bound(random(state, bound) as u32));
        }
        return leaves[random(state, leaves.len())];
    }
    let a = generate(t, leaves, state, depth - 1, bound);
    let b = generate(t, leaves, state, depth - 1, bound + 1);
    match random(state, 4) {
        0 => t.node(Node::Lam(a, b)),
        1 => t.node(Node::Pi(a, b)),
        2 => {
            let b = generate(t, leaves, state, depth - 1, bound);
            t.app(a, b)
        }
        _ => {
            let v = generate(t, leaves, state, depth - 1, bound);
            t.node(Node::Let(a, v, b))
        }
    }
}

#[test]
fn accepted_inference_and_conversion_obey_finite_set_reading() {
    let mut t = Terms::new();
    let mut env = Environment::new();
    let mut model = Reading::new();
    let prop = t.node(Node::Sort(0));
    let one = t.succ(0);
    let type_ = t.node(Node::Sort(one));
    let z = model.false_;
    let o = model.sets.set(vec![z]);
    let a_value = model.sets.set(vec![z, o]);
    let a = constant(&mut t, &mut env, &mut model, "A", type_, a_value);
    let az = constant(&mut t, &mut env, &mut model, "az", a, z);
    let ao = constant(&mut t, &mut env, &mut model, "ao", a, o);
    let p_value = model.true_;
    let p = constant(&mut t, &mut env, &mut model, "P", prop, p_value);
    let q = constant(&mut t, &mut env, &mut model, "Q", prop, z);
    let proof = model.proof;
    let h = constant(&mut t, &mut env, &mut model, "h", p, proof);
    let aa = t.node(Node::Pi(a, a));
    let graph = model.sets.graph(&[(z, o), (o, z)]);
    let f = constant(&mut t, &mut env, &mut model, "f", aa, graph);
    let ap = t.node(Node::Pi(a, prop));
    let graph = model.sets.graph(&[(z, z), (o, p_value)]);
    let family = constant(&mut t, &mut env, &mut model, "family", ap, graph);
    let leaves = [a, az, ao, p, q, h, f, family, prop];
    let mut candidates = leaves.to_vec();
    // Closed terms, dependent families, empty domains, and eta/beta expansions.
    let bound = t.node(Node::Bound(0));
    for domain in [a, p, q, prop] {
        for body in leaves.into_iter().chain([bound]) {
            candidates.push(t.node(Node::Lam(domain, body)));
            candidates.push(t.node(Node::Pi(domain, body)));
        }
    }
    let dep = t.app(family, bound);
    candidates.push(t.node(Node::Pi(a, dep)));
    let mut state = 0x6a09e667f3bcc909;
    for _ in 0..12_000 {
        candidates.push(generate(&mut t, &leaves, &mut state, 4, 0));
    }
    let initial = candidates.clone();
    let mut typed = Vec::new();
    let mut membership = 0;
    let mut skipped = 0;
    let mut ck = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
    for &e in &initial {
        let Ok(ty) = ck.infer(e, true) else {
            continue;
        };
        match (model.closed(&ck.en.t, e), model.closed(&ck.en.t, ty)) {
            (Ok(v), Ok(a)) => {
                assert!(
                    model.sets.contains(a, v),
                    "membership failed: {} : {}",
                    ck.show(e, 20),
                    ck.show(ty, 20)
                );
                membership += 1;
                let w = ck.whnf(e).unwrap();
                assert_eq!(
                    model.closed(&ck.en.t, w).unwrap(),
                    v,
                    "reduction changed a denotation"
                );
                typed.push((e, ty, v));
            }
            (Ok(v), Err(Outside::HigherUniverse | Outside::TooLarge)) => {
                skipped += 1;
                let w = ck.whnf(e).unwrap();
                assert_eq!(model.closed(&ck.en.t, w).unwrap(), v);
                typed.push((e, ty, v));
            }
            (Err(Outside::HigherUniverse | Outside::TooLarge), _)
            | (_, Err(Outside::HigherUniverse | Outside::TooLarge)) => skipped += 1,
            (x, y) => panic!(
                "accepted unmodelled application {} : {}: {x:?}, {y:?}",
                ck.show(e, 20),
                ck.show(ty, 20)
            ),
        }
    }
    assert!(
        typed.len() > 200,
        "insufficient semantic coverage: {}",
        typed.len()
    );
    // Exercise the separate checking entry point on both inferred terms and
    // arbitrary ill-typed candidates. Successful checking must imply model
    // membership, independently of what inference reports for the candidate.
    let mut checking_membership = 0;
    for &(e, ty, _) in &typed {
        assert!(ck.check_type(e, ty).unwrap());
    }
    for &e in &initial {
        for _ in 0..3 {
            let (_, expected, _) = typed[random(&mut state, typed.len())];
            if ck.check_type(e, expected).unwrap_or(false) {
                match (model.closed(&ck.en.t, e), model.closed(&ck.en.t, expected)) {
                    (Ok(value), Ok(ty)) => {
                        assert!(
                            model.sets.contains(ty, value),
                            "checking admitted nonmember: {} : {}",
                            ck.show(e, 20),
                            ck.show(expected, 20)
                        );
                        checking_membership += 1;
                    }
                    (Err(Outside::HigherUniverse | Outside::TooLarge), _)
                    | (_, Err(Outside::HigherUniverse | Outside::TooLarge)) => skipped += 1,
                    (value, ty) => panic!("accepted checking lacks a reading: {value:?}, {ty:?}"),
                }
            }
        }
    }
    assert!(checking_membership > 100);
    let mut comparisons = 0;
    for &(e, ty, value) in &typed {
        // Checking a lambda/application/let expansion guards more than identities.
        let shifted = ck.en.t.node(Node::Bound(0));
        let identity = ck.en.t.node(Node::Lam(ty, shifted));
        let expanded = ck.en.t.app(identity, e);
        assert!(ck.defeq(e, expanded).unwrap());
        match model.closed(&ck.en.t, expanded) {
            Ok(actual) => assert_eq!(actual, value),
            Err(Outside::HigherUniverse | Outside::TooLarge) => skipped += 1,
            error => panic!("unexpected expansion error: {error:?}"),
        }
        let zeta = ck.en.t.node(Node::Let(ty, e, shifted));
        assert!(ck.defeq(e, zeta).unwrap());
        assert_eq!(model.closed(&ck.en.t, zeta).unwrap(), value);
        for _ in 0..12 {
            let &(other, _, v) = &typed[random(&mut state, typed.len())];
            if value != model.proof && v != model.proof && ck.defeq(e, other).unwrap_or(false) {
                assert_eq!(
                    value,
                    v,
                    "conversion changed set: {} = {}",
                    ck.show(e, 20),
                    ck.show(other, 20)
                );
            }
            comparisons += 1;
        }
    }
    eprintln!(
        "finite-set model: {} finite-denotation terms, {membership} membership cases, {comparisons} conversion pairs, {skipped} higher-universe/size skips",
        typed.len()
    );
}

#[test]
fn reused_locals_stay_fresh_for_open_terms_and_nested_binders() {
    let mut terms = Terms::new();
    let env = Environment::new();
    let prop = terms.node(Node::Sort(0));
    let zero = terms.node(Node::Bound(0));
    let one = terms.node(Node::Bound(1));
    let inner_type = terms.node(Node::Pi(one, one));
    let middle_type = terms.node(Node::Pi(prop, inner_type));
    let impossible = terms.node(Node::Pi(prop, middle_type));
    let inner_value = terms.node(Node::Lam(one, zero));
    let middle_value = terms.node(Node::Lam(prop, inner_value));
    let value = terms.node(Node::Lam(prop, middle_value));
    let mut reading = Reading::new();
    assert_eq!(reading.closed(&terms, impossible).unwrap(), reading.false_);
    let denotation = reading.closed(&terms, value).unwrap();
    assert!(!reading.sets.contains(reading.false_, denotation));
    let mut checker = Checker::new(crate::limits::Config::DEFAULT, terms, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
    checker.infer(impossible, true).unwrap();
    checker.infer(value, true).unwrap();
    assert!(!checker.check_type(value, impossible).unwrap_or(false));
    let outer = checker.local(prop, None, None);
    let constant = checker.en.t.node(Node::Lam(prop, outer));
    let identity = checker.en.t.node(Node::Lam(prop, zero));
    checker.infer(constant, true).unwrap();
    checker.infer(identity, true).unwrap();
    assert!(!checker.defeq(constant, identity).unwrap_or(false));
}

#[test]
fn lambda_conversion_matches_stock_on_untyped_beta_while_infer_rejects() {
    // At the first domain point the inner function has an empty domain and
    // denotes the proof; at the second it applies normally. Untyped beta erases
    // that distinction, giving equal reduced bodies despite unequal set-model
    // graphs. Returning `true` from direct `defeq` matches stock Lean 4.36
    // (`tests/stock-defeq-lambdas.lean`) and is sound because `left` fails full
    // inference (`Statement/AnswerHolds.lean` conditions `defEqUnder` soundness
    // on both operands being well typed at a common type).
    let mut t = Terms::new();
    let mut env = Environment::new();
    let mut model = Reading::new();
    let level = t.succ(0);
    let type_ = t.node(Node::Sort(level));
    let zero = model.false_;
    let one = model.sets.set(vec![zero]);
    let domain = model.sets.set(vec![zero, one]);
    let a = constant(&mut t, &mut env, &mut model, "BoundaryA", type_, domain);
    let az = constant(&mut t, &mut env, &mut model, "BoundaryZero", a, zero);
    let ao = constant(&mut t, &mut env, &mut model, "BoundaryOne", a, one);
    let family_type = t.node(Node::Pi(a, type_));
    let family_graph = model.sets.graph(&[(zero, zero), (one, one)]);
    let family = constant(
        &mut t,
        &mut env,
        &mut model,
        "BoundaryFamily",
        family_type,
        family_graph,
    );
    let x = t.node(Node::Bound(0));
    let fibre = t.app(family, x);
    let inner = t.node(Node::Lam(fibre, ao));
    let applied = t.app(inner, az);
    let left = t.node(Node::Lam(a, applied));
    let right = t.node(Node::Lam(a, ao));
    let nested_left = t.node(Node::Lam(a, left));
    let nested_right = t.node(Node::Lam(a, right));
    let left_value = model.closed(&t, left).unwrap();
    let right_value = model.closed(&t, right).unwrap();
    let nested_left_value = model.closed(&t, nested_left).unwrap();
    let nested_right_value = model.closed(&t, nested_right).unwrap();
    assert_ne!(left_value, model.proof);
    assert_ne!(right_value, model.proof);
    assert_ne!(left_value, right_value);
    assert_ne!(nested_left_value, nested_right_value);
    assert_eq!(model.application(left_value, zero).unwrap(), model.proof);
    assert_eq!(model.application(left_value, one).unwrap(), one);
    assert_eq!(model.application(right_value, zero).unwrap(), one);
    let mut checker = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
    assert!(checker.infer(right, true).is_ok());
    assert!(checker.infer(left, true).is_err());
    assert!(checker.infer(nested_right, true).is_ok());
    assert!(checker.infer(nested_left, true).is_err());
    assert!(checker.defeq(left, right).unwrap());
    assert!(checker.defeq(right, left).unwrap());
    assert!(checker.defeq(nested_left, nested_right).unwrap());
    assert!(checker.defeq(nested_right, nested_left).unwrap());
}

#[test]
fn checked_lambda_proofs_still_require_a_common_proposition() {
    let mut t = Terms::new();
    let mut env = Environment::new();
    let mut reading = Reading::new();
    let one = t.succ(0);
    let type_ = t.node(Node::Sort(one));
    let prop = t.node(Node::Sort(0));
    let truth = reading.true_;
    let marker = reading.proof;
    let empty = reading.false_;
    let data_set = reading.sets.set(vec![empty]);
    let p = constant(&mut t, &mut env, &mut reading, "ProofDomain", prop, truth);
    let witness = constant(&mut t, &mut env, &mut reading, "ProofMember", p, marker);
    let data = constant(
        &mut t,
        &mut env,
        &mut reading,
        "DataDomain",
        type_,
        data_set,
    );
    let datum = constant(&mut t, &mut env, &mut reading, "DataMember", data, empty);
    let left = t.node(Node::Lam(p, witness));
    let right = t.node(Node::Lam(p, datum));
    let bound = t.node(Node::Bound(0));
    let body = t.node(Node::Let(p, witness, bound));
    let same_proof = t.node(Node::Lam(p, body));
    assert_eq!(reading.closed(&t, left).unwrap(), marker);
    assert_eq!(reading.closed(&t, same_proof).unwrap(), marker);
    assert_ne!(reading.closed(&t, right).unwrap(), marker);
    let mut checker = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
    checker.infer(left, true).unwrap();
    checker.infer(right, true).unwrap();
    checker.infer(same_proof, true).unwrap();
    assert!(!checker.defeq(left, right).unwrap());
    assert!(checker.defeq(left, same_proof).unwrap());
}
