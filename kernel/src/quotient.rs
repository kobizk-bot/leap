use crate::{
    check::{Checker, Result},
    env::*,
    ingest::exactly,
    json::Value,
    parse::*,
    term::*,
};
pub(crate) fn add(input: &mut Input, v: Value<'_>) -> Result<()> {
    exactly(v, &["name", "levelParams", "type", "kind"])?;
    let kind = v.field("kind")?.as_str()?;
    let kind = &*kind;
    let d = input.base_decl(v, Kind::Quot(kind.into()))?;
    declare(input, d, kind)
}
/// The name quotient primitives of kind `kind` have.
fn primitive_name(kind: &str) -> Result<&'static str> {
    Ok(match kind {
        "type" => "Quot",
        "ctor" => "Quot.mk",
        "lift" => "Quot.lift",
        "ind" => "Quot.ind",
        _ => return Err("unknown quotient kind".into()),
    })
}
#[cfg(not(test))]
fn member_rule() -> bool {
    true
}
/// Declare quotient primitive `d` of kind `kind`. An import root's input reads the primitive's name and its
/// prerequisites `Quot`, `Quot.mk` and `Eq` through its view, where its own declarations of them are copies: stock's
/// `quotDecl` takes whichever `Eq` its environment has, of the primitive shape. A `Quot` has at most one primitive of
/// each other kind, declared in its own module or, for a `Quot` outside any module, outside any module
/// ([`Input::check_quotient_member`]).
pub(crate) fn declare(input: &mut Input, d: Decl, kind: &str) -> Result<()> {
    input.check_closed(d.name, d.ty)?;
    let expected = primitive_name(kind)?;
    let display = if input.is_root() { input.display_name(d.name) } else { d.name };
    if input.env.names()[display as usize].as_ref() != expected {
        return Err("invalid quotient name".into());
    }
    let quot = if kind == "type" { d.name } else { prerequisite(input, "Quot") };
    let mk = prerequisite(input, "Quot.mk");
    if kind != "type" {
        input.check_dependency_visibility(quot)?;
    }
    if matches!(kind, "lift" | "ind") {
        input.check_dependency_visibility(mk)?;
    }
    let eq = prerequisite(input, "Eq");
    input.check_dependency_visibility(eq)?;
    if let Some(ctor) = first_constructor(input, eq) {
        input.check_dependency_visibility(ctor)?;
    }
    let config = crate::limits::Limits::declaring().config;
    check_primitive(config, input, &d, kind, quot, mk, Some(eq))?;
    if kind != "type" && member_rule() {
        input.check_quotient_member(quot, kind, display)?;
    }
    let live = input.live_context();
    crate::builtins::validate(&mut input.t, &input.env, &live, &d)?;
    input.insert_decl(d)
}
/// The first constructor of `n`, when `n` is an installed inductive type with one.
fn first_constructor(input: &Input, n: Name) -> Option<Name> {
    match input.env.get(n) {
        Ok(d) => match &d.kind {
            Kind::Inductive { ctors, .. } => {
                if ctors.is_empty() {
                    None
                } else {
                    Some(ctors[0])
                }
            }
            _ => None,
        },
        Err(_) => None,
    }
}
/// Check quotient primitive `d`, read from a kernel artifact under display name `display`, as [`declare`] checks a
/// declared one: its name, its type over the `Quot` its type names (its family) and that `Quot`'s `Quot.mk`, the
/// `Eq` a `Quot.lift` names, and the quotient-member rule ([`Input::check_quotient_member`]).
pub(crate) fn check_replayed(input: &mut Input, d: &Decl, display: Name) -> Result<()> {
    let Kind::Quot(kind) = &d.kind else {
        unreachable!("a quotient primitive");
    };
    let kind = kind.clone();
    if input.env.names()[display as usize].as_ref() != primitive_name(&kind)? {
        return Err("invalid kernel artifact quotient name".into());
    }
    let quot = family(input, d).ok_or("kernel artifact quotient primitive names no single Quot")?;
    let mk = if matches!(kind.as_str(), "lift" | "ind") {
        let mk_display = input.env.name("Quot.mk");
        input.quotient_member(quot, "ctor", mk_display).ok_or("kernel artifact quotient eliminator has no Quot.mk")?
    } else {
        0
    };
    let eq = if kind == "lift" {
        Some(single_inductive(input, d.ty).ok_or("kernel artifact Quot.lift names no single Eq")?)
    } else {
        None
    };
    let config = crate::limits::Limits::declaring().config;
    check_primitive(config, input, d, &kind, quot, mk, eq)?;
    if kind != "type" && member_rule() {
        input.check_quotient_member(quot, &kind, display)?;
    }
    Ok(())
}
/// The `Quot` declaration quotient primitive `d` belongs to: itself for a `Quot`, else the one `Quot` its type names.
pub(crate) fn family(input: &Input, d: &Decl) -> Option<Name> {
    let Kind::Quot(kind) = &d.kind else {
        return None;
    };
    if kind == "type" {
        return Some(d.name);
    }
    single_constant(input, d.ty, |k| matches!(k, Kind::Quot(q) if q == "type"))
}
/// The one inductive type `ty` names.
fn single_inductive(input: &Input, ty: Expr) -> Option<Name> {
    single_constant(input, ty, |k| matches!(k, Kind::Inductive { .. }))
}
/// The one installed constant `ty` names whose kind satisfies `wanted`: none when it names none or several.
fn single_constant(input: &Input, ty: Expr, wanted: impl Fn(&Kind) -> bool) -> Option<Name> {
    let mut found = None;
    let mut todo = vec![ty];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match input.t.view_node(e) {
            NodeView::Const(n, _) => {
                if input.env.decls().get(&n).is_some_and(|d| wanted(&d.kind)) {
                    if found.is_some_and(|f| f != n) {
                        return None;
                    }
                    found = Some(n);
                }
            }
            NodeView::App(a, b) | NodeView::Pi(a, b) | NodeView::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            NodeView::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    found
}
/// The checks of quotient primitive `d` of kind `kind` over `Quot` declaration `quot`, `Quot.mk` declaration `mk` and,
/// when given, `Eq`: its universe arity, the kinds of the primitives it builds on, `Eq`'s primitive shape, and its type.
fn check_primitive(config: crate::limits::Config, input: &mut Input, d: &Decl, kind: &str, quot: Name, mk: Name, eq: Option<Name>) -> Result<()> {
    // Quotient package types are built from the primitive dependent type operations.
    let count = if kind == "lift" { 2 } else { 1 };
    if d.params.len() != count {
        return Err("quotient universe arity".into());
    }
    let u = input.t.level(Univ::Param(d.params[0]));
    let v = if count == 2 {
        input.t.level(Univ::Param(d.params[1]))
    } else {
        0
    };
    // The later primitives build on the earlier ones: `Quot.mk` needs the
    // quotient type, and the eliminators need the type and its constructor,
    // each declared as that primitive and not as any other constant.
    if kind != "type" {
        let quotient = input.env.get(quot)?;
        if !matches!(&quotient.kind, Kind::Quot(k) if k == "type") || quotient.unsafe_ || quotient.partial {
            return Err("quotient package requires the primitive Quot type".into());
        }
    }
    if matches!(kind, "lift" | "ind") {
        let constructor = input.env.get(mk)?;
        if !matches!(&constructor.kind, Kind::Quot(k) if k == "ctor") || constructor.unsafe_ || constructor.partial {
            return Err("quotient eliminators require the primitive Quot.mk constructor".into());
        }
    }
    if let Some(eq) = eq {
        let eq_info = input.env.get(eq)?;
        let Kind::Inductive {
            ctors,
            params: 2,
            indices: 1,
            all,
            nested,
            ..
        } = &eq_info.kind
        else {
            return Err("quotient package requires the primitive Eq inductive".into());
        };
        // `Eq` alone in its block, not nested, as the reserved `Eq` of a file is: the calculus's quotient rule rests on
        // an inductive entry whose block is exactly `Eq`'s. Stock does not look at the block.
        if all.as_slice() != [eq] || *nested != 0 {
            return Err("quotient package requires Eq to be an inductive of its own block".into());
        }
        if eq_info.params.len() != 1 || ctors.len() != 1 {
            return Err("quotient package requires the primitive Eq signature".into());
        }
        let eq_ctor = input.env.get(ctors[0])?;
        if !matches!(eq_ctor.kind, Kind::Constructor { induct, params: 2, fields: 0, .. } if induct == eq) {
            return Err("quotient package requires Eq's constructor of no fields".into());
        }
        if eq_info.unsafe_ || eq_info.partial || eq_ctor.unsafe_ || eq_ctor.partial {
            return Err("quotient package requires a safe Eq".into());
        }
        let eu = input.t.level(Univ::Param(eq_info.params[0]));
        let live = input.live_context();
        let mut eqcheck = Checker::new(
            config,
            std::mem::take(&mut input.t),
            &input.env,
            &live,
            crate::nbe::Store::default(),
            eq_info.params.clone(),
        );
        let r = check_eq(&mut eqcheck, eq, eu, eq_info, eq_ctor);
        (input.t, _) = eqcheck.into_parts();
        r?;
    }
    let live = input.live_context();
    let mut ck = Checker::new(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &live,
        crate::nbe::Store::default(),
        d.params.clone(),
    );
    let r = check_quotient_type(&mut ck, d, kind, quot, mk, eq.unwrap_or(0), u, v);
    (input.t, _) = ck.into_parts();
    r
}
/// The declaration a quotient primitive's prerequisite `text` names: in an import root's input the one its view routes
/// `text` to, else the exact name.
fn prerequisite(input: &mut Input, text: &str) -> Name {
    let n = input.env.name(text);
    if input.is_root() { input.visible_constant(n) } else { n }
}
/// [`prerequisite`] of a name already interned: none when no name is spelled `text`.
pub(crate) fn prerequisite_of(input: &Input, text: &str) -> Option<Name> {
    let &n = input.env.name_map().get(text)?;
    Some(if input.is_root() { input.visible_constant(n) } else { n })
}
/// Check that `Eq`, at universe `eu`, and its constructor have their
/// primitive types.
fn check_eq(
    ck: &mut Checker<'_>,
    eq: Name,
    eu: Level,
    eq_info: &Decl,
    eq_ctor: &Decl,
) -> Result<()> {
    let sort = ck.en.t.node(Node::Sort(eu));
    let prop = ck.en.t.node(Node::Sort(0));
    let a = ck.local(sort, None, None);
    let x = ck.local(a, None, None);
    let y = ck.local(a, None, None);
    let expected_eq = ck.bind(&[a, x, y], prop, false);
    if !ck.en.t.same_structure(expected_eq, eq_info.ty) {
        return Err("quotient package Eq type mismatch".into());
    }
    let ef = ck.en.t.constant(eq, &[eu]);
    let et = ck.en.t.apps(ef, &[a, x, x]);
    let expected_ctor = ck.bind(&[a, x], et, false);
    let actual_ctor = ck
        .en
        .t
        .instantiate_levels(eq_ctor.ty, &eq_ctor.params, &[eu]);
    if !ck.en.t.same_structure(expected_ctor, actual_ctor) {
        return Err("quotient package Eq constructor type mismatch".into());
    }
    Ok(())
}
/// Check that quotient declaration `d` of kind `kind`, at universes `u` and
/// `v`, has its primitive type, given the names of `Quot`, `Quot.mk` and `Eq`.
#[allow(clippy::too_many_arguments)]
fn check_quotient_type(
    ck: &mut Checker<'_>,
    d: &Decl,
    kind: &str,
    quot: Name,
    mk: Name,
    eq: Name,
    u: Level,
    v: Level,
) -> Result<()> {
    let su = ck.en.t.node(Node::Sort(u));
    let prop = ck.en.t.node(Node::Sort(0));
    let alpha = ck.local(su, None, None);
    let a = ck.local(alpha, None, None);
    let b = ck.local(alpha, None, None);
    let rt = ck.bind(&[a, b], prop, false);
    let rel = ck.local(rt, None, None);
    let q = ck.en.t.constant(quot, &[u]);
    let q = ck.en.t.apps(q, &[alpha, rel]);
    let expected = match kind {
        "type" => ck.bind(&[alpha, rel], su, false),
        "ctor" => ck.bind(&[alpha, rel, a], q, false),
        "lift" => {
            let sv = ck.en.t.node(Node::Sort(v));
            let beta = ck.local(sv, None, None);
            let ft = ck.bind(&[a], beta, false);
            let f = ck.local(ft, None, None);
            let rab = ck.en.t.apps(rel, &[a, b]);
            let h = ck.local(rab, None, None);
            let fa = ck.en.t.app(f, a);
            let fb = ck.en.t.app(f, b);
            let eq = ck.en.t.constant(eq, &[v]);
            let eq = ck.en.t.apps(eq, &[beta, fa, fb]);
            let ht = ck.bind(&[a, b, h], eq, false);
            let h = ck.local(ht, None, None);
            let x = ck.local(q, None, None);
            ck.bind(&[alpha, rel, beta, f, h, x], beta, false)
        }
        "ind" => {
            let x = ck.local(q, None, None);
            let bt = ck.bind(&[x], prop, false);
            let beta = ck.local(bt, None, None);
            let ctor = ck.en.t.constant(mk, &[u]);
            let ctor = ck.en.t.apps(ctor, &[alpha, rel, a]);
            let ba = ck.en.t.app(beta, ctor);
            let ht = ck.bind(&[a], ba, false);
            let h = ck.local(ht, None, None);
            let x = ck.local(q, None, None);
            let bx = ck.en.t.app(beta, x);
            ck.bind(&[alpha, rel, beta, h, x], bx, false)
        }
        _ => unreachable!(),
    };
    if !ck.en.t.same_structure(d.ty, expected) {
        return Err("quotient declaration type mismatch".into());
    }
    // `d.ty` is the canonical signature up to binder names: its sort is the
    // typing fact the installed declaration carries.
    ck.infer_sort(d.ty, true)?;
    Ok(())
}

#[cfg(test)]
include!("../tests/unit/quotient.rs");
