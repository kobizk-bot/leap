//! `notation` (Lean's `elabNotation`), the mixfix commands (`expandMixfix`) and `macro` (`elabMacro`): the
//! `syntax` command each makes, elaborated by [`cmd::elab_syntax`], and the `macro_rules` and unexpander it
//! makes.
use super::cmd::{SyntaxCmd, attr_kind, elab_syntax};
use super::descr::eval_num;
use super::quot::{Alternative, Pat, Q};
use super::{Host, Out, R, arg, ident, is_none, kind_is, str_lit};
use crate::name::Name;
use crate::parse::module::Kind;
use crate::parse::stx::{Info, Stx};
use crate::syntax::Syntax;

fn node<H: Host>(h: &mut H, kind: &str, args: Vec<Stx>) -> Stx {
    let k = h.st().names.of(kind);
    Stx::node(k, args)
}
fn atom(s: &str) -> Stx {
    Stx::Atom(Info::None, s.into())
}
fn mk_ident<H: Host>(h: &mut H, s: &str) -> Stx {
    let n = h.st().names.of(s);
    Stx::Ident(Info::None, (0, 0), n, Vec::new())
}
fn num<H: Host>(h: &mut H, k: u32) -> Stx {
    node(h, "num", vec![atom(&k.to_string())])
}
fn null<H: Host>(h: &mut H, args: Vec<Stx>) -> Stx {
    node(h, "null", args)
}
/// `$[: $prec]?` with `prec` given.
fn opt_prec_of<H: Host>(h: &mut H, prec: Stx) -> Stx {
    let p = node(h, "Lean.Parser.precedence", vec![atom(":"), prec]);
    null(h, vec![p])
}

/// The parts of a `notation` command.
struct NotationCmd {
    doc: Stx,
    attrs: Stx,
    /// The command, its `attrKind` its argument 2.
    cmd: Stx,
    prec: Stx,
    name: Stx,
    prio: Stx,
    items: Vec<Stx>,
    rhs: Stx,
}

/// `expandNotationItemIntoSyntaxItem`.
fn syntax_item<H: Host>(h: &mut H, item: &Stx) -> R<Stx> {
    if kind_is(h, item, "Lean.Parser.Command.identPrec") {
        let term = mk_ident(h, "term");
        return Ok(node(h, "Lean.Parser.Syntax.cat", vec![term, arg(item, 1)]));
    }
    if str_lit(h, item).is_some() {
        return Ok(node(h, "Lean.Parser.Syntax.atom", vec![item.clone()]));
    }
    if kind_is(h, item, "Lean.Parser.Syntax.unicodeAtom") {
        return Ok(item.clone());
    }
    Err("unsupported notation item".into())
}

/// `mkAntiquotNode kind x (isPseudoKind := pseudo)`: `$x`.
fn antiquot<H: Host>(h: &mut H, kind: Name, pseudo: bool, x: Stx) -> Stx {
    let (nesting, name) = (null(h, vec![]), null(h, vec![]));
    let suffix = if pseudo { "pseudo.antiquot" } else { "antiquot" };
    let suffix = h.st().names.of(suffix);
    let k = h.st().names.append(kind, suffix);
    Stx::node(k, vec![atom("$"), nesting, x, name])
}
fn term_antiquot<H: Host>(h: &mut H, x: Stx) -> Stx {
    let term = h.st().names.of("term");
    antiquot(h, term, true, x)
}

/// `antiquote`: the occurrences of the identifiers `vars` in `stx` as antiquotations.
fn antiquote<H: Host>(h: &mut H, vars: &[Name], stx: &Stx) -> Stx {
    match stx {
        Stx::Ident(_, _, n, _) if vars.contains(n) => term_antiquot(h, stx.clone()),
        Stx::Node(i, k, a) => {
            let a: Vec<Stx> = a.iter().map(|x| antiquote(h, vars, x)).collect();
            Stx::Node(*i, *k, a.into())
        }
        _ => stx.clone(),
    }
}

/// `strLitToPattern`.
fn str_lit_pattern<H: Host>(h: &H, stx: &Stx) -> R<Stx> {
    str_lit(h, stx).map(|s| atom(&s)).ok_or_else(|| "unsupported syntax".into())
}

/// `expandNotationItemIntoPattern`.
fn item_pattern<H: Host>(h: &mut H, item: &Stx) -> R<Stx> {
    if kind_is(h, item, "Lean.Parser.Command.identPrec") {
        return Ok(term_antiquot(h, arg(item, 0)));
    }
    if str_lit(h, item).is_some() {
        return str_lit_pattern(h, item);
    }
    if kind_is(h, item, "Lean.Parser.Syntax.unicodeAtom") {
        // With `preserveForPP`, the ASCII atom.
        let lit = if is_none(h, &arg(item, 4)) { arg(item, 1) } else { arg(item, 3) };
        return str_lit_pattern(h, &lit);
    }
    Err("unsupported syntax".into())
}

/// `addInheritDocDefault`: a plain `inherit_doc` among the attributes refers to the head constant of `rhs`.
fn inherit_doc_default<H: Host>(h: &mut H, rhs: &Stx, attrs: &Stx) -> Stx {
    let f = match rhs {
        Stx::Ident(..) => rhs.clone(),
        _ if kind_is(h, rhs, "Lean.Parser.Term.app") && matches!(arg(rhs, 0), Stx::Ident(..)) => arg(rhs, 0),
        _ => return attrs.clone(),
    };
    if is_none(h, attrs) {
        return attrs.clone();
    }
    let a = arg(attrs, 0);
    let insts: Vec<Stx> = arg(&a, 1)
        .args()
        .iter()
        .map(|i| {
            let attr = arg(i, 1);
            let plain = is_none(h, &arg(&arg(i, 0), 0)) && kind_is(h, &attr, "Lean.Parser.Attr.simple") && is_none(h, &arg(&attr, 1));
            match ident(&arg(&attr, 0)) {
                Some(n) if plain && h.st_ref().names.display(h.st_ref().names.erase_macro_scopes(n)) == "inherit_doc" => {
                    let args = null(h, vec![f.clone()]);
                    let attr = node(h, "Lean.Parser.Attr.simple", vec![arg(&attr, 0), args]);
                    node(h, "Lean.Parser.Term.attrInstance", vec![arg(i, 0), attr])
                }
                _ => i.clone(),
            }
        })
        .collect();
    let insts = null(h, insts);
    let a = node(h, "Lean.Parser.Term.attributes", vec![arg(&a, 0), insts, arg(&a, 2)]);
    null(h, vec![a])
}

/// A `` `(content) `` term quotation.
fn term_quot<H: Host>(h: &mut H, content: Stx) -> Stx {
    node(h, "Lean.Parser.Term.quot", vec![atom("`("), content, atom(")")])
}

/// `elabNotation`: the syntax command, `$attrKind macro_rules | `($pat) => ``($qrhs)`, and the unexpander
/// `mkUnexpander` derives.
fn elab_notation<H: Host>(h: &mut H, c: &NotationCmd, out: &mut Out) -> R<()> {
    let attrs = inherit_doc_default(h, &c.rhs, &c.attrs);
    let prio = if is_none(h, &c.prio) { 1000 } else { eval_num(h, &arg(&arg(&c.prio, 0), 3), "priority")? };
    let parts = c.items.iter().map(|i| syntax_item(h, i)).collect::<R<Vec<_>>>()?;
    let ps = null(h, parts);
    let term = h.st().names.of("term");
    let kind = attr_kind(h, &c.cmd, 2).map_err(|e| out.errors.push(e)).ok();
    let cmd = SyntaxCmd { doc: c.doc.clone(), attrs, kind, prec: c.prec.clone(), name: c.name.clone(), prio, ps, cat: term };
    let k = elab_syntax(h, &cmd, out)?;
    h.finish_syntax(out)?;
    let vars: Vec<Name> = c.items.iter().filter(|i| kind_is(h, i, "Lean.Parser.Command.identPrec")).filter_map(|i| ident(&arg(i, 0))).collect();
    let qrhs = antiquote(h, &vars, &c.rhs);
    let Some(kind) = kind else {
        // The `macro_rules` fails its check of the unregistered kind, and the unexpander its `toAttributeKind`.
        unregistered_kind(h, &c.cmd, k, out)?;
        if unexpander_target(h, &qrhs).is_some() && let Err(e) = attr_kind(h, &c.cmd, 2) {
            out.errors.push(e);
        }
        return Ok(());
    };
    let pat_args = c.items.iter().map(|i| item_pattern(h, i)).collect::<R<Vec<_>>>()?;
    let pat = Stx::node(k, pat_args);
    // The `macro_rules` and the unexpander are commands of their own: an error of one is logged, and the
    // other is still made.
    // `elabCommand` on `macro_rules | `($pat) => ``($qrhs)`, which takes the command of its kind.
    let deprecated = h.is_deprecated_syntax(k);
    let r = h.with_deprecation_context(deprecated, |h| {
        h.take_macro_scopes(2);
        let name = super::rules::rules_name(h, kind, k);
        super::rules::aux_def(h, name, |h| {
            // Its ``($qrhs)`` is prechecked as it elaborates (`elabPrecheckedQuot`).
            let r = h.precheck_notation(&qrhs, matches!(kind, Kind::Local));
            out.log(r);
            let rhs = term_quot(h, qrhs.clone());
            let rhs = Q::new(&mut *h).conv(&rhs)?;
            super::rules::rules(h, kind, k, name, vec![Alternative::generated(vec![Pat::Quot(pat.clone())], rhs)], &Stx::Missing, out)?;
            super::rules::native(h, kind, k, name, &[(Pat::Quot(pat.clone()), qrhs.clone())], out);
            Ok(())
        })
    });
    out.log(r);
    // Lean 4.37 `elabNotation`: deprecated constants on the RHS were reported by the quotation precheck.
    let r = h.with_deprecation_context(true, |h| unexpander(h, kind, &pat, &qrhs, out));
    out.log(r);
    Ok(())
}

/// `removeParentheses`: a parenthesized term as its body, its `·`s for the parentheses' hygiene info expanded
/// (`expandCDot?`), with the parentheses' outer whitespace (`removeParenthesesAux`).
fn remove_parens<H: Host>(h: &mut H, stx: &Stx) -> R<Stx> {
    // `paren`: `hygienicLParen` (`(` and its hygiene info), the term, `)`.
    if kind_is(h, stx, "Lean.Parser.Term.paren") {
        let info = ident(&arg(&arg(&arg(stx, 0), 1), 0));
        let e = arg(stx, 1);
        let e = h.expand_cdot(&e, info)?.unwrap_or(e);
        let body = remove_parens(h, &e)?;
        return Ok(remove_parens_aux(stx, body));
    }
    match stx {
        Stx::Node(i, k, a) => {
            let a = a.iter().map(|x| remove_parens(h, x)).collect::<R<Vec<_>>>()?;
            Ok(Stx::Node(*i, *k, a.into()))
        }
        _ => Ok(stx.clone()),
    }
}

/// `removeParenthesesAux`: `body` with the leading whitespace of `parens`' head and the trailing whitespace of its
/// tail, when all four are original.
fn remove_parens_aux(parens: &Stx, body: Stx) -> Stx {
    match (parens.head_info(), body.head_info(), body.tail_info(), parens.tail_info()) {
        (Some(Info::Orig { lead, .. }), Some(Info::Orig { pos, trail, end, .. }), Some(Info::Orig { lead: end_lead, pos: end_pos, end: end_end, .. }), Some(Info::Orig { trail: end_trail, .. })) => body
            .set_head_info(Info::Orig { lead, pos, trail, end })
            .set_tail_info(Info::Orig { lead: end_lead, pos: end_pos, trail: end_trail, end: end_end }),
        _ => body,
    }
}

/// `hasDuplicateAntiquot`.
fn has_duplicate_antiquot<H: Host>(h: &H, stxs: &[Stx]) -> bool {
    // `Syntax.topDown stx (firstChoiceOnly := true)`: a choice node's first alternative only. Each antiquotation's
    // `getAntiquotTerm` by its `getId`: anonymous (`None`) for a term that is not an identifier.
    fn go<H: Host>(h: &H, stx: &Stx, seen: &mut Vec<Option<Name>>) -> bool {
        let anti = stx.node_kind().is_some_and(|k| h.st_ref().names.last_str(k) == Some("antiquot"));
        if anti {
            let e = arg(stx, 2);
            let x = match &e {
                Stx::Ident(..) => ident(&e),
                Stx::Atom(..) => None,
                _ => ident(&arg(&e, 1)),
            };
            if seen.contains(&x) {
                return true;
            }
            seen.push(x);
        }
        if kind_is(h, stx, "choice") {
            return stx.args().first().is_some_and(|a| go(h, a, seen));
        }
        stx.args().iter().any(|a| go(h, a, seen))
    }
    let mut seen = Vec::new();
    stxs.iter().any(|s| go(h, s, &mut seen))
}

/// `mkUnexpander`: for `notation ... => c args`, `c` a constant, the declaration
/// `@[$attrKind app_unexpander c] aux_def unexpand c : Lean.PrettyPrinter.Unexpander :=
/// fun | `($$f:ident args) => withRef f `($pat) | _ => throw ()`.
/// `mkUnexpander`'s target: the constant `qrhs` applies, the one global it resolves to, and its arguments.
fn unexpander_target<H: Host>(h: &mut H, qrhs: &Stx) -> Option<(Name, Vec<Stx>)> {
    let (c, args) = match qrhs {
        Stx::Ident(_, _, c, _) => (*c, Vec::new()),
        _ if kind_is(h, qrhs, "Lean.Parser.Term.app") && matches!(arg(qrhs, 0), Stx::Ident(..)) => (ident(&arg(qrhs, 0)).unwrap(), arg(qrhs, 1).args().to_vec()),
        _ => return None,
    };
    match h.resolve_global(c).as_slice() {
        [(c, fs)] if fs.is_empty() => Some((*c, args)),
        _ => None,
    }
}

fn unexpander<H: Host>(h: &mut H, kind: Kind, pat: &Stx, qrhs: &Stx, out: &mut Out) -> R<()> {
    let Some((c, args)) = unexpander_target(h, qrhs) else { return Ok(()) };
    let args = args.iter().map(|a| remove_parens(h, a)).collect::<R<Vec<_>>>()?;
    if has_duplicate_antiquot(h, &args) {
        return Ok(());
    }
    let un = h.st().names.of("unexpand");
    let name = super::rules::aux_def_name(h, &[un, c], matches!(kind, Kind::Local));
    super::rules::aux_def(h, name, |h| unexpander_def(h, name, pat, args, out))?;
    out.unexpanders.push((c, name, kind));
    Ok(())
}

/// The unexpander `name` of `pat`, the notation's right-hand side the function applied to `args`, in its quotation
/// context.
fn unexpander_def<H: Host>(h: &mut H, name: Name, pat: &Stx, args: Vec<Stx>, out: &mut Out) -> R<()> {
    let mut q = Q::new(&mut *h);
    let f = q.fresh_pub("f");
    let f_id = Stx::Ident(Info::None, (0, 0), f, Vec::new());
    // `$f:ident`, its kind named.
    let (nesting, spec) = (null(q.h, vec![]), node(q.h, "antiquotName", vec![atom(":"), atom("ident")]));
    let lhs = node(q.h, "ident.antiquot", vec![atom("$"), nesting, f_id, spec]);
    let lhs = if args.is_empty() {
        lhs
    } else {
        let a = null(q.h, args);
        node(q.h, "Lean.Parser.Term.app", vec![lhs, a])
    };
    let quoted = term_quot(q.h, pat.clone());
    let quoted = q.conv(&quoted)?;
    let rhs = q.capp("Lean.withRef", vec![Syntax::ident(f), quoted]);
    let unit = q.cid("Unit.unit");
    let throw = q.capp("MonadExcept.throw", vec![unit]);
    let x = q.fresh_pub("x");
    let alts = vec![Alternative::generated(vec![Pat::Quot(lhs)], rhs), Alternative::generated(vec![Pat::Hole], throw)];
    let body = q.compile_alternatives(vec![Syntax::ident(x)], alts)?;
    let value = q.fun_pub(x, body);
    super::rules::elab_def(h, name, "Lean.PrettyPrinter.Unexpander", &value, &Stx::Missing, out)
}

/// A `notation` command.
pub fn notation<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let c = NotationCmd { doc: arg(stx, 0), attrs: arg(stx, 1), cmd: stx.clone(), prec: arg(stx, 4), name: arg(stx, 5), prio: arg(stx, 6), items: arg(stx, 7).args().to_vec(), rhs: arg(stx, 9) };
    elab_notation(h, &c, out)
}

/// A mixfix command (`expandMixfix`): the `notation` it stands for.
pub fn mixfix<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let which = arg(stx, 3).node_kind().map(|k| h.st_ref().names.display(k)).unwrap_or_default();
    let prec_node = arg(stx, 4);
    let prec = arg(&prec_node, 1);
    let op = arg(stx, 7);
    let prec1 = |h: &mut H| -> R<Stx> {
        let p = eval_num(h, &prec, "precedence")?;
        Ok(num(h, p + 1))
    };
    let var = |h: &mut H, name: &str, p: Stx| -> Stx {
        let id = mk_ident(h, name);
        let op = opt_prec_of(h, p);
        node(h, "Lean.Parser.Command.identPrec", vec![id, op])
    };
    let items = match which.as_str() {
        "Lean.Parser.Command.infixl" => {
            let p1 = prec1(h)?;
            vec![var(h, "lhs", prec.clone()), op, var(h, "rhs", p1)]
        }
        "Lean.Parser.Command.infix" => {
            let p1 = prec1(h)?;
            vec![var(h, "lhs", p1.clone()), op, var(h, "rhs", p1)]
        }
        "Lean.Parser.Command.infixr" => {
            let p1 = prec1(h)?;
            vec![var(h, "lhs", p1), op, var(h, "rhs", prec.clone())]
        }
        "Lean.Parser.Command.prefix" => vec![op, var(h, "arg", prec.clone())],
        "Lean.Parser.Command.postfix" => vec![var(h, "arg", prec.clone()), op],
        _ => return Err("unsupported syntax".into()),
    };
    // `$f lhs rhs`, `$f arg`.
    let vars: Vec<Stx> = items.iter().filter(|i| kind_is(h, i, "Lean.Parser.Command.identPrec")).map(|i| arg(i, 0)).collect();
    let vars = null(h, vars);
    let rhs = node(h, "Lean.Parser.Term.app", vec![arg(stx, 9), vars]);
    let opt = null(h, vec![prec_node]);
    let c = NotationCmd { doc: arg(stx, 0), attrs: arg(stx, 1), cmd: stx.clone(), prec: opt, name: arg(stx, 5), prio: arg(stx, 6), items, rhs };
    elab_notation(h, &c, out)
}

/// Lean's `expandMacrosReportingDeprecated`: every macro of the tree expanded, the result's again until none applies,
/// each expansion under its macro stack entry and reporting the syntax it expands when its kind is deprecated. A
/// `by` block is left as it is.
fn expand_macros<H: Host>(h: &mut H, stx: &Stx, depth: u32) -> R<Stx> {
    let Stx::Node(i, k, a) = stx else { return Ok(stx.clone()) };
    if h.st_ref().names.display(*k) == "Lean.Parser.Term.byTactic" {
        return Ok(stx.clone());
    }
    // `withIncRecDepth` at the default `maxRecDepth`.
    if depth >= 512 {
        return Err("maximum recursion depth has been reached".to_string().into());
    }
    match h.expand_macro_reporting_deprecated(stx) {
        Some(new) => {
            let new = new?;
            h.with_macro_stack_entry(stx, &new, |h| expand_macros(h, &new, depth + 1))
        }
        None => {
            let a = a.iter().map(|x| expand_macros(h, x, depth + 1)).collect::<R<Vec<_>>>()?;
            Ok(Stx::Node(*i, *k, a.into()))
        }
    }
}

/// `mkSyntaxAndPat`: the parser `syntax` of a `macro` argument and its pattern, which binds `id` (a fresh `x`
/// for an unnamed argument).
fn syntax_and_pat<H: Host>(h: &mut H, named: bool, id: &Stx, stx: &Stx) -> R<(Stx, Stx)> {
    // A quotation pattern's identifier matches up to macro scopes (an expansion's `optional`).
    let alias = |h: &mut H, s: &Stx| -> Option<String> {
        if kind_is(h, s, "Lean.Parser.Syntax.unary") && arg(s, 2).args().len() == 1 {
            ident(&arg(s, 0)).map(|n| {
                let n = h.st().names.erase_macro_scopes(n);
                h.st_ref().names.display(n)
            })
        } else {
            None
        }
    };
    let lit = if kind_is(h, stx, "Lean.Parser.Syntax.atom") {
        Some(arg(stx, 0))
    } else if kind_is(h, stx, "Lean.Parser.Syntax.nonReserved") {
        Some(arg(stx, 1))
    } else {
        None
    };
    if let Some(l) = lit.filter(|l| str_lit(h, l).is_some()) {
        let a = str_lit_pattern(h, &l)?;
        let pat = node(h, "token_antiquot", vec![a, atom("%"), atom("$"), id.clone()]);
        return Ok((stx.clone(), pat));
    }
    let splice = |h: &mut H, kind: &str, inner: &Stx, suffix: &str| -> R<Stx> {
        let a = arg_antiquot(h, inner, id)?;
        let k = format!("{kind}.antiquot_suffix_splice");
        let sp = node(h, &k, vec![a, atom(suffix)]);
        Ok(null(h, vec![sp]))
    };
    match alias(h, stx).as_deref() {
        Some("optional") => return Ok((stx.clone(), splice(h, "optional", &arg(&arg(stx, 2), 0), "?")?)),
        Some("many" | "many1") => return Ok((stx.clone(), splice(h, "many", &arg(&arg(stx, 2), 0), "*")?)),
        Some("interpolatedStr") if matches!(ident(&arg(&arg(&arg(stx, 2), 0), 0)).map(|n| h.st_ref().names.display(n)).as_deref(), Some("term")) => {
            let k = h.st().names.of("interpolatedStrKind");
            return Ok((stx.clone(), antiquot(h, k, false, id.clone())));
        }
        Some("withPosition") => {
            let (inner, pat) = syntax_and_pat(h, named, id, &arg(&arg(stx, 2), 0))?;
            let wp = arg(stx, 0);
            let body = null(h, vec![inner]);
            return Ok((node(h, "Lean.Parser.Syntax.unary", vec![wp, atom("("), body, atom(")")]), pat));
        }
        _ => {}
    }
    // `sepBy($stx, $sep:str …)`: its parsers (`many1`) a single one.
    if (kind_is(h, stx, "Lean.Parser.Syntax.sepBy") || kind_is(h, stx, "Lean.Parser.Syntax.sepBy1"))
        && arg(stx, 1).args().len() == 1
        && let Some(sep) = str_lit(h, &arg(stx, 3))
    {
        return Ok((stx.clone(), splice(h, "sepBy", &arg(&arg(stx, 1), 0), &format!("{sep}*"))?));
    }
    let pat = arg_antiquot(h, stx, id)?;
    if named {
        return Ok((stx.clone(), pat));
    }
    let group = mk_ident(h, "group");
    let body = null(h, vec![stx.clone()]);
    Ok((node(h, "Lean.Parser.Syntax.unary", vec![group, atom("("), body, atom(")")]), pat))
}

/// `mkSyntaxAndPat`'s `mkAntiquotNode`: `$id` of the kind the parser `stx` produces.
fn arg_antiquot<H: Host>(h: &mut H, stx: &Stx, id: &Stx) -> R<Stx> {
    if kind_is(h, stx, "Lean.Parser.Syntax.cat") {
        let (kind, pseudo) = match super::descr::parser_resolution(h, &arg(stx, 0))? {
            super::descr::Resolution::Category(c) => (c, true),
            super::descr::Resolution::Parser(c) => {
                let k = match h.st_ref().names.display(c).as_str() {
                    "Lean.Parser.ident" | "Lean.Parser.Term.ident" => h.st().names.of("ident"),
                    "Lean.Parser.strLit" => h.st().names.of("str"),
                    _ => c,
                };
                (k, false)
            }
            super::descr::Resolution::Alias(k) => (k.unwrap_or(Name::ANON), false),
        };
        return Ok(antiquot(h, kind, pseudo, id.clone()));
    }
    if kind_is(h, stx, "Lean.Parser.Syntax.paren") {
        // `v:(p1 ... pn)` where all but one `pi` produce no node: `v:pi`.
        let mut rest = Vec::new();
        for p in arg(stx, 1).args() {
            let named = (kind_is(h, p, "Lean.Parser.Syntax.cat") || kind_is(h, p, "Lean.Parser.Syntax.unary")).then(|| ident(&arg(p, 0))).flatten();
            let nullary = named.is_some_and(|n| h.alias(n).is_some_and(|a| a.stack_sz == Some(0)));
            if !nullary {
                rest.push(p.clone());
            }
        }
        if let [p] = rest.as_slice() {
            return arg_antiquot(h, p, id);
        }
    }
    Ok(antiquot(h, Name::ANON, true, id.clone()))
}

/// The `syntax` command of a `macro` or `elab` (`elabMacro`, `elabElab`), elaborated: its node kind, the
/// patterns of its arguments, and how it is in force.
fn macro_syntax<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<(Name, Vec<Stx>, Option<Kind>)> {
    let prio_stx = arg(stx, 6);
    let prio = if is_none(h, &prio_stx) { 1000 } else { eval_num(h, &arg(&arg(&prio_stx, 0), 3), "priority")? };
    let (mut parts, mut pats) = (Vec::new(), Vec::new());
    for a in arg(stx, 7).args() {
        let a = expand_macros(h, a, 0)?;
        let named = !is_none(h, &arg(&a, 0));
        let id = if named {
            arg(&arg(&a, 0), 0)
        } else {
            // `` `(x) ``.
            let x = h.quoted_name("x");
            Stx::Ident(Info::None, (0, 0), x, Vec::new())
        };
        let (part, pat) = syntax_and_pat(h, named, &id, &arg(&a, 1))?;
        parts.push(part);
        pats.push(pat);
    }
    let ps = null(h, parts);
    let tail = arg(stx, 8);
    let cat = ident(&arg(&tail, 1)).ok_or("unsupported syntax")?;
    let kind = attr_kind(h, stx, 2);
    let kind = kind.map_err(|e| out.errors.push(e)).ok();
    let cmd = SyntaxCmd { doc: arg(stx, 0), attrs: arg(stx, 1), kind, prec: arg(stx, 4), name: arg(stx, 5), prio, ps, cat };
    let k = elab_syntax(h, &cmd, out)?;
    h.finish_syntax(out)?;
    Ok((k, pats, kind))
}

/// The rules of a `macro` or `elab` whose syntax has no parser (its attribute failed): `elabMacroRulesAux`'s and
/// `elabElabRulesAux`'s check that the alternatives' kind is a syntax node kind fails.
fn unregistered_kind<H: Host>(h: &mut H, stx: &Stx, k: Name, out: &mut Out) -> R<()> {
    let at = super::cmd::after_attr_kind(h, stx, 2);
    let msg = format!("invalid syntax node kind `{}`", crate::pretty::names::to_string(&h.st_ref().names, k));
    out.errors.push(super::Error::at(&at, msg));
    Ok(())
}

/// `elabElab`: the syntax command, and `elab_rules : cat <= e? | `($pat) => rhs` (a global attribute).
pub fn elab_cmd<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let (k, pats, kind) = macro_syntax(h, stx, out)?;
    if kind.is_none() {
        return unregistered_kind(h, stx, k, out);
    }
    let tail = arg(stx, 8);
    let cat = ident(&arg(&tail, 1)).ok_or("unsupported syntax")?;
    let expty = if is_none(h, &arg(&tail, 2)) { None } else { ident(&arg(&arg(&tail, 2), 1)) };
    let pat = Stx::node(k, pats);
    let rhs = arg(&tail, 4);
    // The `elab_rules` is a command of its own, whose error is logged.
    // `elabCommand` on the `elab_rules`, which takes the command of its kind.
    let deprecated = h.is_deprecated_syntax(k);
    let r = h.with_deprecation_context(deprecated, |h| {
        h.take_macro_scopes(2);
        let empty = null(h, vec![]);
        let global = node(h, "Lean.Parser.Term.attrKind", vec![empty]);
        let no_attrs = null(h, vec![]);
        super::rules::elab_aux(h, Kind::Global, &global, k, Some(cat), expty, &arg(stx, 0), &no_attrs, out, |q| {
            let rhs = q.conv(&rhs)?;
            Ok(vec![Alternative::generated(vec![Pat::Quot(pat)], rhs)])
        })
    });
    out.log(r);
    Ok(())
}

/// `elabMacro`: the syntax command and `macro_rules | `($pat) => Functor.map (@TSyntax.raw cat) $rhs`.
pub fn macro_cmd<H: Host>(h: &mut H, stx: &Stx, out: &mut Out) -> R<()> {
    let (k, pats, kind) = macro_syntax(h, stx, out)?;
    let Some(kind) = kind else { return unregistered_kind(h, stx, k, out) };
    let tail = arg(stx, 8);
    let cat = ident(&arg(&tail, 1)).ok_or("unsupported syntax")?;
    let pat = Stx::node(k, pats);
    let rules_kind = if matches!(kind, Kind::Scoped(_)) { Kind::Global } else { kind };
    let rhs = arg(&arg(&tail, 3), 0);
    // The `macro_rules` is a command of its own, whose error is logged.
    // `elabCommand` on the `macro_rules`, which takes the command of its kind.
    let deprecated = h.is_deprecated_syntax(k);
    let r = h.with_deprecation_context(deprecated, |h| {
        h.take_macro_scopes(2);
        let name = super::rules::rules_name(h, rules_kind, k);
        super::rules::aux_def(h, name, |h| {
            let mut q = Q::new(&mut *h);
            let cat = q.h.st_ref().names.erase_macro_scopes(cat);
            let raw = q.explicit("Lean.TSyntax.raw");
            let cat = q.q_name(cat);
            let raw = q.app(raw, vec![cat]);
            let content = q.is_quot(&rhs).then(|| q.quot_content_pub(&rhs));
            let rhs = q.conv(&rhs)?;
            let rhs = q.capp("Functor.map", vec![raw, rhs]);
            super::rules::rules(h, rules_kind, k, name, vec![Alternative::generated(vec![Pat::Quot(pat.clone())], rhs)], &Stx::Missing, out)?;
            if let Some(content) = content {
                super::rules::native(h, rules_kind, k, name, &[(Pat::Quot(pat), content)], out);
            }
            Ok(())
        })?;
        let no_attrs = null(h, vec![]);
        out.decorate(h, name, &arg(stx, 0), &no_attrs);
        Ok(())
    });
    out.log(r);
    Ok(())
}
