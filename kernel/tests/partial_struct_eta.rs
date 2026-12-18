//! Structure eta for a constructor applied to at most its parameters and fields, as Lean 4.37's
//! `try_eta_struct_core`: both sides are applied to fresh variables for the constructor
//! application's remaining binders, then its fields are compared with the projections of the other
//! side. The cases follow Lean 4.37's `tests/elab/12520_1.lean`.
//!
//! Each conversion `l =?= r` at type `X` is the theorem `(x : X) → (P : X → Prop) → P l → P r`
//! with the value `fun x P h => h`, which holds only if `l` and `r` are convertible.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
    env::Hints,
    error::{Error, KernelException},
    parse::Input,
    term::{Expr, Name, Node, Univ, universe_args},
};
use std::num::NonZeroUsize;

struct Env {
    input: Input,
    prop: Expr,
    type0: Expr,
    /// `axiom A : Type`.
    a: Expr,
    /// `axiom P0 : Prop` and `axiom p0 : P0`.
    p0_type: Expr,
    p0: Expr,
}

fn constant(input: &mut Input, name: Name, levels: &[u32]) -> Expr {
    input.node(Node::Const(name, universe_args(levels)))
}

fn apps(input: &mut Input, head: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(head, |f, &a| input.node(Node::App(f, a)))
}

fn bound(input: &mut Input, i: u32) -> Expr {
    input.node(Node::Bound(i))
}

fn plain(name: Name, ty: Expr) -> Signature {
    Signature { name, params: vec![], ty }
}

impl Env {
    fn new() -> Self {
        let mut input = Input::new(NonZeroUsize::MIN);
        let zero = input.level(Univ::Zero);
        let one = input.level(Univ::Succ(zero));
        let prop = input.node(Node::Sort(zero));
        let type0 = input.node(Node::Sort(one));
        let mut env = Env { input, prop, type0, a: prop, p0_type: prop, p0: prop };
        env.a = env.axiom("A", type0);
        env.p0_type = env.axiom("P0", prop);
        env.p0 = env.axiom("p0", env.p0_type);
        env
    }

    fn axiom(&mut self, name: &str, ty: Expr) -> Expr {
        let name = self.input.str_name(0, name);
        self.input.declare(Declaration::Axiom { signature: plain(name, ty), unsafe_: false }).unwrap();
        self.input.flush().unwrap();
        constant(&mut self.input, name, &[])
    }

    /// A structure with `params` parameters, its type `ty` and its constructor's type `mk_type`, which
    /// build their result from the structure's constant. Returns the structure's name, constant and
    /// constructor constant.
    fn structure(
        &mut self,
        name: &str,
        params: u32,
        fields: u32,
        ty: impl FnOnce(&mut Input) -> Expr,
        mk_type: impl FnOnce(&mut Input, Expr) -> Expr,
    ) -> (Name, Expr, Expr) {
        let name = self.input.str_name(0, name);
        let mk = self.input.str_name(name, "mk");
        let head = constant(&mut self.input, name, &[]);
        let ty = ty(&mut self.input);
        let mk_type = mk_type(&mut self.input, head);
        self.input
            .declare(Declaration::Inductive(InductiveBlock {
                params,
                types: vec![Inductive {
                    signature: plain(name, ty),
                    indices: 0,
                    unsafe_: false,
                    constructors: vec![Constructor { signature: plain(mk, mk_type), fields, unsafe_: false }],
                }],
            }))
            .unwrap();
        self.input.flush().unwrap();
        let mk = constant(&mut self.input, mk, &[]);
        (name, head, mk)
    }

    /// `structure T where val : A; proof : P0`.
    fn t(&mut self) -> (Name, Expr, Expr) {
        let (a, p0_type, type0) = (self.a, self.p0_type, self.type0);
        self.structure("T", 0, 2, |_| type0, |input, head| {
            let proof = input.node(Node::Pi(p0_type, head));
            input.node(Node::Pi(a, proof))
        })
    }

    /// Declares `(x : X) → (P : X → Prop) → P l → P r := fun x P h => h`, where `l` and `r` are
    /// built from `x` under the binders `x` and `P`.
    fn convertible(
        &mut self,
        x_type: Expr,
        l: impl FnOnce(&mut Input, Expr) -> Expr,
        r: impl FnOnce(&mut Input, Expr) -> Expr,
    ) -> Result<(), Error> {
        let input = &mut self.input;
        let p_type = input.node(Node::Pi(x_type, self.prop));
        let x1 = bound(input, 1);
        let l = l(input, x1);
        let p0 = bound(input, 0);
        let h_type = input.node(Node::App(p0, l));
        let x2 = bound(input, 2);
        let r = r(input, x2);
        let p1 = bound(input, 1);
        let result = input.node(Node::App(p1, r));
        let ty = input.node(Node::Pi(h_type, result));
        let ty = input.node(Node::Pi(p_type, ty));
        let ty = input.node(Node::Pi(x_type, ty));
        let h = bound(input, 0);
        let value = input.node(Node::Lam(h_type, h));
        let value = input.node(Node::Lam(p_type, value));
        let value = input.node(Node::Lam(x_type, value));
        let name = input.str_name(0, "conversion");
        input.declare(Declaration::Theorem { signature: plain(name, ty), value })?;
        input.flush()
    }
}

fn assert_mismatch(result: Result<(), Error>) {
    let error = result.unwrap_err();
    assert!(matches!(error.exception(), KernelException::DeclTypeMismatch { .. }), "{error}");
}

/// `T.mk (x p0).val =?= x` at `x : P0 → T`: both sides neutral, the constructor missing its last
/// field (`12520_1.lean`, line 13).
#[test]
fn under_applied_constructor_against_a_neutral() {
    let mut env = Env::new();
    let (t_name, t, mk) = env.t();
    let x_type = env.input.node(Node::Pi(env.p0_type, t));
    let p0 = env.p0;
    env.convertible(
        x_type,
        |input, x| {
            let applied = input.node(Node::App(x, p0));
            let val = input.node(Node::Proj(t_name, 0, applied));
            input.node(Node::App(mk, val))
        },
        |_, x| x,
    )
    .unwrap();
}

/// `(f : EtaAdmissionAlias) → f = EtaAdmissionBox.mk` and the same at the explicit `A → Box`, both
/// by `Eq.refl f`, are declaration type mismatches: the field `(f v).val` differs from `v`
/// (`12520_1.lean`, `etaAliasMustReject` and `etaExplicitMustReject`).
#[test]
fn under_applied_constructor_with_a_different_field_is_rejected() {
    for alias in [true, false] {
        let mut env = Env::new();
        let input = &mut env.input;
        // inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a
        let u = input.str_name(0, "u");
        let level = input.level(Univ::Param(u));
        let sort = input.node(Node::Sort(level));
        let eq_name = input.str_name(0, "Eq");
        let refl_name = input.str_name(eq_name, "refl");
        let eq_u = constant(input, eq_name, &[level]);
        let eq_type = {
            let b0 = bound(input, 0);
            let b1 = bound(input, 1);
            let index = input.node(Node::Pi(b1, env.prop));
            let a = input.node(Node::Pi(b0, index));
            input.node(Node::Pi(sort, a))
        };
        let refl_type = {
            let (b0, b1) = (bound(input, 0), bound(input, 1));
            let result = apps(input, eq_u, &[b1, b0, b0]);
            let a = input.node(Node::Pi(b0, result));
            input.node(Node::Pi(sort, a))
        };
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 2,
                types: vec![Inductive {
                    signature: Signature { name: eq_name, params: vec![u], ty: eq_type },
                    indices: 1,
                    unsafe_: false,
                    constructors: vec![Constructor {
                        signature: Signature { name: refl_name, params: vec![u], ty: refl_type },
                        fields: 0,
                        unsafe_: false,
                    }],
                }],
            }))
            .unwrap();
        input.flush().unwrap();
        let (a, type0) = (env.a, env.type0);
        let (_, boxed, mk) = env.structure("EtaAdmissionBox", 0, 1, |_| type0, |input, head| {
            input.node(Node::Pi(a, head))
        });
        let input = &mut env.input;
        let explicit = input.node(Node::Pi(a, boxed));
        let domain = if alias {
            let name = input.str_name(0, "EtaAdmissionAlias");
            input
                .declare(Declaration::Definition {
                    signature: plain(name, type0),
                    value: explicit,
                    hints: Hints::Abbrev,
                    safety: leap_kernel::declaration::Safety::Safe,
                })
                .unwrap();
            input.flush().unwrap();
            constant(input, name, &[])
        } else {
            explicit
        };
        let zero = input.level(Univ::Zero);
        let one = input.level(Univ::Succ(zero));
        let eq1 = constant(input, eq_name, &[one]);
        let refl1 = constant(input, refl_name, &[one]);
        let f = bound(input, 0);
        let statement = apps(input, eq1, &[domain, f, mk]);
        let ty = input.node(Node::Pi(domain, statement));
        let proof = apps(input, refl1, &[domain, f]);
        let value = input.node(Node::Lam(domain, proof));
        let name = input.str_name(0, if alias { "etaAliasMustReject" } else { "etaExplicitMustReject" });
        let declared = input.declare(Declaration::Theorem { signature: plain(name, ty), value });
        assert_mismatch(declared.and_then(|_| input.flush()));
    }
}

/// `@Q.mk =?= x` at `x : (p : Prop) → p → Q p` for `structure Q (p : Prop) : Type where h : p`: the
/// binders introduced include the structure's parameter.
#[test]
fn constructor_missing_all_parameters() {
    let mut env = Env::new();
    let (prop, type0) = (env.prop, env.type0);
    let (_, q, mk) = env.structure("Q", 1, 1, |input| input.node(Node::Pi(prop, type0)), |input, head| {
        let (b0, b1) = (bound(input, 0), bound(input, 1));
        let result = input.node(Node::App(head, b1));
        let h = input.node(Node::Pi(b0, result));
        input.node(Node::Pi(prop, h))
    });
    let input = &mut env.input;
    let x_type = {
        let (b0, b1) = (bound(input, 0), bound(input, 1));
        let result = input.node(Node::App(q, b1));
        let h = input.node(Node::Pi(b0, result));
        input.node(Node::Pi(prop, h))
    };
    env.convertible(x_type, |_, _| mk, |_, x| x).unwrap();
}

/// `@Z.mk =?= x` at `x : (α : Type) → Z α` for the field-free `structure Z (α : Type) where`: the
/// parameter is the only missing binder.
#[test]
fn field_free_constructor_missing_its_parameter() {
    let mut env = Env::new();
    let type0 = env.type0;
    let (_, z, mk) = env.structure("Z", 1, 0, |input| input.node(Node::Pi(type0, type0)), |input, head| {
        let b0 = bound(input, 0);
        let result = input.node(Node::App(head, b0));
        input.node(Node::Pi(type0, result))
    });
    let input = &mut env.input;
    let b0 = bound(input, 0);
    let result = input.node(Node::App(z, b0));
    let x_type = input.node(Node::Pi(type0, result));
    env.convertible(x_type, |_, _| mk, |_, x| x).unwrap();
}

/// `S.mk p0 =?= x` at `x : R p0 → S` for `structure S where p : P0; pf : R p`: the missing field's
/// type depends on the applied one, and both fields agree by proof irrelevance.
#[test]
fn constructor_missing_a_dependent_field() {
    let mut env = Env::new();
    let (p0_type, prop, type0) = (env.p0_type, env.prop, env.type0);
    let r_type = env.input.node(Node::Pi(p0_type, prop));
    let r = env.axiom("R", r_type);
    let (_, s, mk) = env.structure("S", 0, 2, |_| type0, |input, head| {
        let b0 = bound(input, 0);
        let pf = input.node(Node::App(r, b0));
        let rest = input.node(Node::Pi(pf, head));
        input.node(Node::Pi(p0_type, rest))
    });
    let p0 = env.p0;
    let input = &mut env.input;
    let r_p0 = input.node(Node::App(r, p0));
    let x_type = input.node(Node::Pi(r_p0, s));
    env.convertible(x_type, |input, _| input.node(Node::App(mk, p0)), |_, x| x).unwrap();
}

/// `T.mk (x p0).val =?= fun h => x h` at `x : P0 → T`: a lambda against the under-applied
/// constructor (`12520_1.lean`, line 11). Function eta decides it: applied to a fresh variable, the
/// constructor is saturated.
#[test]
fn under_applied_constructor_against_a_lambda() {
    let mut env = Env::new();
    let (t_name, t, mk) = env.t();
    let p0_type = env.p0_type;
    let x_type = env.input.node(Node::Pi(p0_type, t));
    let p0 = env.p0;
    env.convertible(
        x_type,
        |input, x| {
            let applied = input.node(Node::App(x, p0));
            let val = input.node(Node::Proj(t_name, 0, applied));
            input.node(Node::App(mk, val))
        },
        |input, _| {
            // `x` is `Bound(2)` beside the lambda and `Bound(3)` under its binder.
            let (x, h) = (bound(input, 3), bound(input, 0));
            let body = input.node(Node::App(x, h));
            input.node(Node::Lam(p0_type, body))
        },
    )
    .unwrap();
}

/// `T.mk x.val x.proof =?= x` at `x : T`: a saturated constructor against a neutral.
#[test]
fn saturated_constructor_against_a_neutral() {
    let mut env = Env::new();
    let (t_name, t, mk) = env.t();
    env.convertible(
        t,
        |input, x| {
            let val = input.node(Node::Proj(t_name, 0, x));
            let proof = input.node(Node::Proj(t_name, 1, x));
            apps(input, mk, &[val, proof])
        },
        |_, x| x,
    )
    .unwrap();
}

/// The saturated case with a field that differs is still rejected.
#[test]
fn saturated_constructor_with_a_different_field_is_rejected() {
    let mut env = Env::new();
    let (t_name, t, mk) = env.t();
    let a = env.a;
    let a0 = env.axiom("a0", a);
    assert_mismatch(env.convertible(
        t,
        |input, x| {
            let proof = input.node(Node::Proj(t_name, 1, x));
            apps(input, mk, &[a0, proof])
        },
        |_, x| x,
    ));
}
