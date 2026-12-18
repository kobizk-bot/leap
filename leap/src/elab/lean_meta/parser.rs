//! Parsers written in Lean (Mathlib's superscripts and subscripts, its cross-reference identifiers), which leap's
//! parser (`crate::parse`) runs from IR. [`eval_parser`] gives a declaration's `Parser`, kept by the layer under a
//! handle; [`run_parser_fn`] runs its function from the parser's context and state; a parser the Lean code takes as
//! an argument is [`native_parser`], whose function calls back [`NativeParsers::run`] with the context the Lean code
//! gives, possibly on a new input string, and the elaborator the primitive lends. `ParserContext` and `ParserState` are built and read by `LeapMeta`'s
//! helpers (their constructors are private); syntax, source information, syntax stacks and errors here.
//!
//! Lean parsers receive the token trie of the active parser scope. Native callbacks recover the scope from the
//! enclosing parse and the cacheable fields from the context supplied by Lean.
#![forbid(unsafe_code)]
use super::lend::Lend;
use super::syntax::{lean_name_ref, native_name_ref};
use super::{Meta, MetaHost};
use crate::core::Core;
use crate::elab::Elab;
use crate::name::Name;
use crate::parse::engine::{Ctx, Error, First, LeanParser, PInfo, St};
use crate::parse::parsers::AliasInfo;
use crate::parse::stx::{Info, Stx};
use crate::parse::tokens::TokenTable;
use lean_rt::interp::{Host, R, Rt, Trap, trap};
use lean_rt::obj::*;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult, List, Nat, Opt, Prod, Str};
use lean_rt::views::{self as lean, FirstTokensView};
use std::rc::Rc;

type H<C> = MetaHost<C>;

/// The parser's native parsers, which Lean code calls back.
pub trait NativeParsers<C: Core> {
    /// Run native parser `id` on `input` (named `file`) in context `ctx` from state `st`, in elaborator `e`.
    fn run(&mut self, e: &mut Elab<C>, id: u32, input: &str, file: &str, ctx: &Ctx, st: &mut St);
}

/// The native parsers a parsing call lends its Lean code, by lifetime.
pub struct NativeFamily<C>(std::marker::PhantomData<C>);

impl<C: Core + 'static> leap_sys::lent::Family for NativeFamily<C> {
    type Value<'a> = dyn NativeParsers<C> + 'a;
}

/// The parsing calls in progress: their native parsers and the parser contexts token tables refer to.
pub struct Parsing<C: Core + 'static> {
    native: Rc<leap_sys::lent::LentSlot<NativeFamily<C>>>,
    /// The token tries of the parsing calls in progress and their contexts.
    ctxs: Vec<(Obj<lean::DataTrie<Str>>, Ctx)>,
    tokens: Option<(TokenTable, Obj<lean::DataTrie<Str>>)>,
    aliases: Option<Obj<lean::TreeImpl<lean::Name, Any>>>,
}

impl<C: Core + 'static> Default for Parsing<C> {
    fn default() -> Self {
        Parsing { native: Rc::default(), ctxs: Vec::new(), tokens: None, aliases: None }
    }
}

lean_rt::prim! {
    /// `Leap.nativeParserFn (id : @&) (c : @&) (s : @&)`.
    fn native_parser_fn[C: Core](rt: H<C>) for lean_rt::overrides::LeapNativeParserFn => (id, c, s) -> Obj {
        native_parser_fn_in(rt, id, c, s)
    }
}

lean_rt::prim! {
    /// `Lean.parseImports'` uses the same header grammar as workspace resolution. Build Lean names
    /// directly from the components, preserving escapes and import modifiers.
    fn parse_imports[C: Core](rt: H<C>) for lean_rt::overrides::ParseImports => (input, file, _w) -> Obj<IoResult<lean::ModuleHeader>> {
        rt.observe_str(input.borrow().addr());
        // The file name participates only in diagnostics. Reuse an immutable header for equal
        // header prefixes, including text from a fresh read, and construct errors with the current file.
        if let Some((text, examined, header)) = &rt.host.parsed_header
            && crate::build::plan::same_header_input(text.borrow().bytes(), input.borrow().bytes(), *examined)
        {
            return Ok(Obj::<IoResult<lean::ModuleHeader>>::ok(header.clone()));
        }
        rt.host.parsed_header = None;
        // Adjacent imports often share a namespace. Keep just the last path and extend its
        // common prefix, so each new import only allocates names for the differing suffix.
        let mut path = smallvec::SmallVec::<[(&str, Obj<lean::Name>); 8]>::new();
        let parsed = crate::build::plan::parse_header(input.borrow().as_str(), |parts, all, exported, meta| {
            let common = path.iter().zip(parts).take_while(|((a, _), b)| a == *b).count();
            path.truncate(common);
            let mut name = path.last().map_or_else(Obj::<lean::Name>::anonymous_impl, |(_, n)| n.clone());
            for &part in &parts[common..] {
                name = lean_rt::name::mk_str(name, part);
                path.push((part, name.clone()));
            }
            Obj::<lean::Import>::new(name, all, exported, meta)
        });
        drop(path);
        match parsed {
            Ok((is_module, imports, examined)) => {
                let header = Obj::<lean::ModuleHeader>::new(Obj::array_of(imports.into_iter()), is_module);
                if rt.host.lean_commands != 0 {
                    rt.host.parsed_header = Some((input, examined, header.clone()));
                }
                Ok(Obj::<IoResult<lean::ModuleHeader>>::ok(header))
            }
            Err((pos, msg)) => {
                rt.observe_str(file.borrow().addr());
                let (line, col) = crate::build::plan::line_col(input.borrow().as_str(), pos);
                let message = format!("{}:{line}:{col}: {msg}", file.borrow().as_str());
                let error = lean_rt::calls::io_user_error(rt, Obj::<Str>::string_of(&message))?;
                Ok(Obj::<IoResult<lean::ModuleHeader>>::error(error))
            }
        }
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(native_parser_fn::<C>());
    rt.over_sig(parse_imports::<C>());
}

/// The meta layer, working for `e`.
fn meta<C: Core>(e: &mut Elab<C>) -> Result<super::lend::Entered<'_, C>, String> {
    let m = Meta::enter(e).ok_or("the meta layer is not available")?;
    if let Some(e) = &m.rt.host.exts.module_error {
        return Err(e.clone());
    }
    Ok(m)
}
fn msg(t: Trap) -> String {
    format!("meta layer: {}", t.0)
}

/// Lookup `key` in a Lean `NameMap V` (`Std.DTreeMap.Internal.Impl Name V`).
fn name_map_lookup<'a>(mut tree: Ref<'a, lean::TreeImpl<lean::Name, Any>>, key: Ref<'_, lean::Name>) -> Option<Ref<'a, Any>> {
    while let lean::TreeImplView::Inner(n) = tree.view() {
        match key.quick_cmp(n.k()) {
            std::cmp::Ordering::Less => tree = n.l(),
            std::cmp::Ordering::Greater => tree = n.r(),
            std::cmp::Ordering::Equal => return Some(n.v()),
        }
    }
    None
}

/// Read the process-wide alias table when an initializer has changed it.
pub fn registered_aliases<C: Core>(e: &mut Elab<C>) -> Result<Vec<(Name, AliasInfo)>, String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(Vec::new()) };
    let rt = &mut meta.rt;
    let cell = lean_rt::calls::parser_aliases_ref(rt).map_err(msg)?;
    let aliases = cell.borrow().get_owned();
    if rt.host.parsing.aliases.as_ref().is_some_and(|a| a.borrow().addr() == aliases.borrow().addr()) {
        return Ok(Vec::new());
    }
    // Read `parserAlias2kindRef` and `parserAliases2infoRef` directly in Rust instead of running
    // interpreted `Leap.parserAliasEntries` (~9.7M instr/lane).
    let kinds_obj = rt.find_str("Lean.Parser.parserAlias2kindRef")
        .and_then(|f| rt.call_objs(f, Vec::new()).ok())
        .and_then(|r| r.borrow().downcast::<lean_rt::view::StRef<lean::TreeImpl<lean::Name, Any>>>().ok().map(|sr| sr.get_owned()));
    let infos_obj = rt.find_str("Lean.Parser.parserAliases2infoRef")
        .and_then(|f| rt.call_objs(f, Vec::new()).ok())
        .and_then(|r| r.borrow().downcast::<lean_rt::view::StRef<lean::TreeImpl<lean::Name, Any>>>().ok().map(|sr| sr.get_owned()));
    let result = if let (Some(kinds), Some(infos)) = (kinds_obj, infos_obj) {
        let mut out = Vec::new();
        let mut stack = vec![aliases.borrow()];
        let kinds_ref = kinds.borrow();
        let infos_ref = infos.borrow();
        while let Some(node) = stack.pop() {
            if let lean::TreeImplView::Inner(inner) = node.view() {
                stack.push(inner.r());
                let key = inner.k();
                let val = inner.v();
                let arity = val.obj_tag() as usize;
                let kind = name_map_lookup(kinds_ref, key)
                    .and_then(|v| v.downcast::<lean::Name>().ok())
                    .map(|k| native_name_ref(&mut rt.host, k));
                let (decl, stack_sz, auto_group) = if let Some(info) = name_map_lookup(infos_ref, key) {
                    let decl = info.field(0).downcast::<lean::Name>()
                        .map(|d| native_name_ref(&mut rt.host, d))
                        .unwrap_or(Name::ANON);
                    let stack_opt = info.field(1);
                    let stack_sz = if stack_opt.is_scalar() {
                        None
                    } else {
                        let n = stack_opt.field(0).downcast::<Nat>().map_err(|e| msg(Trap(e)))?;
                        Some(small(n).map_err(msg)?)
                    };
                    let auto_group = info.scalar_field::<u8>(2, 0) != 0;
                    (decl, stack_sz, auto_group)
                } else {
                    // Default `ParserAliasInfo := { declName := .anonymous, stackSz? := some 1, autoGroupArgs := true }`.
                    (Name::ANON, Some(1), true)
                };
                let name = native_name_ref(&mut rt.host, key);
                out.push((name, AliasInfo { decl, stack_sz, auto_group, arity, kind, resolves_name: false }));
                stack.push(inner.l());
            }
        }
        out
    } else {
        let out = lean_rt::calls::parser_alias_entries(rt, aliases.borrow(), Erased).map_err(msg)?;
        let entries = super::io_value(rt, out, "the parser aliases").map_err(msg)?;
        entries.borrow().iter().map(|e| {
            let (name, p) = (e.fst(), e.snd());
            let (arity, p) = (p.fst(), p.snd());
            let (decl, p) = (p.fst(), p.snd());
            let (kind, p) = (p.fst(), p.snd());
            let (stack, auto_group) = (p.fst(), p.snd().unbox() != 0);
            let name = native_name_ref(&mut rt.host, name);
            let decl = native_name_ref(&mut rt.host, decl);
            let kind = kind.get().map(|k| native_name_ref(&mut rt.host, k));
            let stack_sz = stack.get().map(small).transpose()?;
            Ok((name, AliasInfo { decl, stack_sz, auto_group, arity: small(arity)?, kind, resolves_name: false }))
        }).collect::<R<Vec<_>>>().map_err(msg)?
    };
    rt.host.parsing.aliases = Some(aliases);
    Ok(result)
}

/// A Lean parser stored behind a native parser handle: already evaluated, or an imported declaration
/// deferred until first execution (`Lean.Parser.ParserExtension.mkLazyImportedParser`).
pub(super) enum LeanParserSlot {
    Ready(Obj),
    Lazy(Name),
}

/// Keep the Lean parser produced by a declaration or alias applied to the supplied parsers.
pub fn eval_parser<C: Core>(e: &mut Elab<C>, parser: LeanParser, args: &[Obj]) -> Result<(u32, PInfo), String> {
    let mut m = meta(e)?;
    let rt = &mut m.rt;
    if args.is_empty()
        && let LeanParser::Declaration(decl) = parser
        && let Some(first) = super::env::imported_parser_first_tokens(rt, decl).map_err(msg)?
    {
        let info = PInfo { first, tokens: Vec::new(), kinds: Vec::new() };
        rt.host.lean_parsers.push(LeanParserSlot::Lazy(decl));
        return Ok(((rt.host.lean_parsers.len() - 1) as u32, info));
    }
    let obj = match parser {
        LeanParser::Declaration(decl) => {
            let n = lean_name_ref(&mut rt.host, decl);
            let f = rt.fun_id_of(n);
            if rt.arity(f).is_none() && !H::<C>::resolve(rt, f).map_err(msg)? {
                return Err(format!("no IR for parser {}", lean_rt::name::to_string(n)));
            }
            rt.call_objs(f, args.to_vec()).map_err(msg)?
        }
        LeanParser::Alias(name) => {
            let name = super::syntax::lean_name_owned(&mut rt.host, name);
            let args = Obj::<Array<Any>>::array_of(args.iter().cloned());
            let out = lean_rt::calls::apply_parser_alias(rt, name, args.borrow(), Erased).map_err(msg)?;
            super::io_value(rt, out, "applying a parser alias").map_err(msg)?
        }
    };
    obj.mark_persistent();
    let parts = lean_rt::calls::parser_info_parts(rt, obj.clone()).map_err(msg)?;
    let parts = parts.borrow();
    let names = |l: Ref<'_, List<Str>>| l.iter().map(|t| crate::parse::tokens::TokenStr::new(t.as_str())).collect::<Vec<_>>();
    let first = match parts.fst().view() {
        FirstTokensView::Epsilon => First::Epsilon,
        FirstTokensView::Unknown => First::Unknown,
        FirstTokensView::Tokens(t) => First::Tokens(names(t.field0())),
        FirstTokensView::OptTokens(t) => First::Opt(names(t.field0())),
    };
    let tokens = names(parts.snd().fst());
    let kinds = parts.snd().snd().iter().map(|k| native_name_ref(&mut rt.host, k)).collect();
    let info = PInfo { first, tokens, kinds };
    rt.host.lean_parsers.push(LeanParserSlot::Ready(obj));
    Ok(((rt.host.lean_parsers.len() - 1) as u32, info))
}

/// The `Parser` whose function runs native parser `id`.
pub fn native_parser<C: Core>(e: &mut Elab<C>, id: u32, info: Option<&PInfo>) -> Result<Obj, String> {
    let mut m = meta(e)?;
    let rt = &mut m.rt;
    let parts = info.map_or_else(Obj::none, |info| {
        let strings = |tokens: &[crate::parse::tokens::TokenStr]| Obj::<List<Str>>::list_of(tokens.iter().map(|t| Obj::string_of(t)));
        let first = match &info.first {
            First::Epsilon => Obj::<lean::FirstTokens>::epsilon(),
            First::Unknown => Obj::<lean::FirstTokens>::unknown(),
            First::Tokens(tokens) => Obj::<lean::FirstTokens>::tokens(strings(tokens)),
            First::Opt(tokens) => Obj::<lean::FirstTokens>::opt_tokens(strings(tokens)),
        };
        let kinds = Obj::<Array<lean::Name>>::array_of(info.kinds.iter().map(|&kind| super::syntax::lean_name_owned(&mut rt.host, kind)).collect::<Vec<_>>().into_iter());
        Obj::some(Obj::pair(first, Obj::pair(strings(&info.tokens), kinds)))
    });
    lean_rt::calls::native_parser(rt, Obj::small(id as usize), parts).map_err(msg)
}

/// Run the function of the parser with handle `h` on `input` (named `file`) in context `ctx` from state `st`, with
/// `native` running the native parsers the Lean code calls.
pub fn run_parser_fn<C: Core>(e: &mut Elab<C>, h: u32, input: &str, file: &str, ctx: &Ctx, st: &mut St, native: &mut dyn NativeParsers<C>) -> Result<(), String> {
    let mut m = meta(e)?;
    let rt = &mut m.rt;
    let p = match &rt.host.lean_parsers[h as usize] {
        LeanParserSlot::Ready(obj) => obj.clone(),
        LeanParserSlot::Lazy(decl) => {
            let decl = *decl;
            let n = lean_name_ref(&mut rt.host, decl);
            let f = rt.fun_id_of(n);
            if rt.arity(f).is_none() && !H::<C>::resolve(rt, f).map_err(msg)? {
                return Err(format!("no IR for parser {}", lean_rt::name::to_string(n)));
            }
            let obj = rt.call_objs(f, Vec::new()).map_err(msg)?;
            obj.mark_persistent();
            rt.host.lean_parsers[h as usize] = LeanParserSlot::Ready(obj.clone());
            obj
        }
    };
    // The native parsers are lent to the Lean code's callbacks (`native_parser_fn`) for the run.
    let slot = rt.host.parsing.native.clone();
    let r = slot.lend(native, || tokens(rt, &ctx.scope.tokens).and_then(|tokens| {
        rt.host.parsing.ctxs.push((tokens.clone(), ctx.clone()));
        let r = run_go(rt, p.borrow(), input, file, ctx, tokens, st);
        rt.host.parsing.ctxs.pop();
        r
    }));
    r.map_err(msg)
}

fn run_go<C: Core>(rt: &mut Rt<H<C>>, p: Ref<'_>, input: &str, file: &str, ctx: &Ctx, tokens: Obj<lean::DataTrie<Str>>, st: &mut St) -> R<()> {
    // `Parser { info, fn }`.
    let f = p.field(1).to_owned();
    let inp = Obj::<Str>::string_of(input);
    let cc = cacheable(rt, ctx)?;
    let s = encode_state(rt, inp.borrow(), st)?;
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?.ref_handle().to_owned();
    let opts = super::options::caller(rt)?;
    let ns = rt.elab().scope.ns;
    let ns = super::syntax::lean_name_owned(&mut rt.host, ns);
    let r = lean_rt::calls::run_parser_fn(rt, f, inp, Obj::string_of(file), env, opts, ns, tokens, cc, s)?;
    decode_state(rt, r.borrow(), st)
}

/// Share the interpreted trie across parser invocations until the token scope changes.
fn tokens<C: Core>(rt: &mut Rt<H<C>>, table: &TokenTable) -> R<Obj<lean::DataTrie<Str>>> {
    if let Some((old, trie)) = &rt.host.parsing.tokens && old.shares_root(table) {
        return Ok(trie.clone());
    }
    let mut items = Vec::new();
    table.for_each(|tk| items.push(Obj::<Str>::string_of(tk)));
    let names = Obj::array_of(items.into_iter());
    let trie = lean_rt::calls::parser_tokens(rt, names.borrow())?;
    rt.host.parsing.tokens = Some((table.clone(), trie.clone()));
    Ok(trie)
}

/// The `CacheableParserContext` of `ctx`.
fn cacheable<C: Core>(rt: &mut Rt<H<C>>, ctx: &Ctx) -> R<Obj> {
    let saved = ctx.saved_pos.map_or_else(Obj::none, |p| Obj::some(Obj::<Nat>::small(p as usize)));
    let forbidden = Obj::array_of(ctx.forbidden.iter().map(|t| Obj::<Str>::string_of(t)));
    lean_rt::calls::cacheable_context(rt, Obj::small(ctx.prec as usize), Obj::small(ctx.quot_depth as usize), ctx.suppress_inside_quot, saved, forbidden)
}

/// A `ParserState` on input `inp` with `st`'s stack, precedence, position and errors.
fn encode_state<C: Core>(rt: &mut Rt<H<C>>, inp: Ref<'_, Str>, st: &St) -> R<Obj> {
    let stack = syntax_stack(&mut rt.host, inp, &st.stack, st.drop);
    let err = match &st.err {
        Some(e) => Obj::some(error(&mut rt.host, inp, e)),
        None => Obj::none(),
    };
    let recovered: Vec<_> = st
        .recovered
        .iter()
        .map(|(p, trailing, e)| {
            // The stack Lean keeps with a recovered error is read only for its `lastTrailing`: an empty atom ending
            // where that whitespace starts carries it.
            let tail: Vec<Stx> = trailing.iter().map(|&(end, trail)| Stx::Atom(Info::Orig { lead: end, pos: end, trail, end }, "".into())).collect();
            let stack = syntax_stack(&mut rt.host, inp, &tail, 0);
            let e = error(&mut rt.host, inp, e);
            Obj::pair(Obj::<Nat>::small(*p as usize), Obj::pair(stack, e))
        })
        .collect();
    lean_rt::calls::parser_state(rt, inp, stack, Obj::small(st.lhs_prec as usize), Obj::small(st.pos as usize), err, Obj::array_of(recovered.into_iter()))
}

/// A stack's syntax and how many of it is dropped.
fn decode_stack<C: Core>(h: &mut H<C>, s: Ref<'_, lean::SyntaxStack>) -> R<(Vec<Stx>, usize)> {
    Ok((s.raw_().iter().map(|x| stx_of(h, x)).collect::<R<_>>()?, small(s.drop())?))
}

/// Read `ParserState` `s` into `st`: its stack, precedence, position and errors.
fn decode_state<C: Core>(rt: &mut Rt<H<C>>, s: Ref<'_>, st: &mut St) -> R<()> {
    let parts = lean_rt::calls::parser_state_parts(rt, s)?;
    let p = parts.borrow();
    let (stack, rest) = (p.fst(), p.snd());
    let (lhs, rest) = (rest.fst(), rest.snd());
    let (pos, rest) = (rest.fst(), rest.snd());
    let (err, recovered) = (rest.fst(), rest.snd());
    (st.stack, st.drop) = decode_stack(&mut rt.host, stack)?;
    st.lhs_prec = small(lhs)?;
    st.pos = small(pos)?;
    st.err = err.get().map(|e| decode_error(&mut rt.host, e)).transpose()?;
    st.recovered = recovered.iter()
        .map(|r| {
            // The stack's `lastTrailing`, which is all `mkErrorMessage` reads of it.
            let mut at = St::new(0, 0);
            (at.stack, at.drop) = decode_stack(&mut rt.host, r.snd().fst())?;
            Ok((small(r.fst())?, at.last_trailing(), decode_error(&mut rt.host, r.snd().snd())?))
        })
        .collect::<R<_>>()?;
    Ok(())
}

/// `nativeParserFn (id) (c) (s)`: run native parser `id` in the context Lean code gives, on its input.
fn native_parser_fn_in<C: Core>(rt: &mut Rt<H<C>>, id: Ref<'_, Nat>, c: Ref<'_>, s: Ref<'_>) -> R<Obj> {
    let id = small(id)?;
    let parts = lean_rt::calls::parser_context_parts(rt, c)?;
    let p = parts.borrow();
    let (input, file) = (p.fst().as_str().to_string(), p.snd().fst().as_str().to_string());
    let (cc, tokens) = (p.snd().snd().fst(), p.snd().snd().snd());
    let Some((_, ctx)) = rt.host.parsing.ctxs.iter().rev().find(|(trie, _)| trie.borrow().addr() == tokens.addr()) else {
        return trap("a native parser called with an unknown token table");
    };
    let mut ctx = ctx.clone();
    let ccp = lean_rt::calls::cacheable_context_parts(rt, cc.to_owned())?;
    let (r0, r1) = (ccp.borrow(), ccp.borrow().snd());
    let (r2, r3) = (r1.snd(), r1.snd().snd());
    ctx.prec = small(r0.fst())?;
    ctx.quot_depth = small(r1.fst())?;
    ctx.suppress_inside_quot = r2.fst().unbox() != 0;
    ctx.saved_pos = r3.fst().get().map(small).transpose()?;
    ctx.forbidden = Rc::new(r3.snd().iter().map(|t| Rc::from(t.as_str())).collect());
    drop(parts);
    let mut st = St::new(input.len(), 0);
    decode_state(rt, s, &mut st)?;
    // The native parser runs in the elaborator this primitive lends: Lean parsers it runs in turn enter the layer
    // through the lend.
    let slot = rt.host.parsing.native.clone();
    if slot.with(|native| native.run(rt.elab(), id, &input, &file, &ctx, &mut st)).is_none() {
        return trap("a native parser outside of a parsing call");
    }
    let inp = Obj::<Str>::string_of(&input);
    encode_state(rt, inp.borrow(), &st)
}

fn small<T: TryFrom<u64>>(n: Ref<'_, Nat>) -> R<T> {
    n.to_machine().ok_or_else(|| Trap("parser position or count out of range".into()))
}

/// `SyntaxStack`: `raw` and `drop`.
fn syntax_stack<C: Core>(h: &mut H<C>, inp: Ref<'_, Str>, raw: &[Stx], drop: usize) -> Obj<lean::SyntaxStack> {
    let xs: Vec<_> = raw.iter().map(|s| encode_stx(h, inp, s)).collect();
    Obj::<lean::SyntaxStack>::new(Obj::array_of(xs.into_iter()), Obj::small(drop))
}

/// `Parser.Error`: `unexpectedTk`, `unexpected`, `expected`.
fn error<C: Core>(h: &mut H<C>, inp: Ref<'_, Str>, e: &Error) -> Obj<lean::ParserError> {
    let expected = Obj::<List<Str>>::list_of(e.expected.iter().map(|s| Obj::string_of(s)));
    Obj::<lean::ParserError>::new(encode_stx(h, inp, &e.unexpected_tk), Obj::string_of(&e.unexpected), expected)
}
/// `Parser.Error { unexpectedTk, unexpected, expected }` `o`.
fn decode_error<C: Core>(h: &mut H<C>, o: Ref<'_, lean::ParserError>) -> R<Error> {
    let unexpected_tk = stx_of(h, o.unexpected_tk())?;
    let expected = o.expected().iter().map(|t| Rc::from(t.as_str())).collect();
    Ok(Error { unexpected_tk, unexpected: Rc::from(o.unexpected().as_str()), expected })
}

/// `Substring.Raw` of input `inp` from `a` to `b`.
pub(super) fn substring(inp: Ref<'_, Str>, a: u32, b: u32) -> Obj<lean::SubstringRaw> {
    Obj::<lean::SubstringRaw>::new(inp.to_owned(), Obj::small(a as usize), Obj::small(b as usize))
}

/// `SourceInfo`: `original` (leading, pos, trailing, endPos), `synthetic` (pos, endPos; canonical), `none`.
pub(super) fn encode_info(inp: Ref<'_, Str>, i: Info) -> Obj<lean::SourceInfo> {
    match i {
        Info::None => Obj::<lean::SourceInfo>::none_(),
        Info::Orig { lead, pos, trail, end } => Obj::<lean::SourceInfo>::original(substring(inp, lead, pos), Obj::small(pos as usize), substring(inp, end, trail), Obj::small(end as usize)),
        Info::Synth { pos, end, canonical } => Obj::<lean::SourceInfo>::synthetic(Obj::small(pos as usize), Obj::small(end as usize), canonical as u8),
    }
}
/// `Syntax` `s` over the input `inp`, owned: `missing`, `node` (info, kind, args), `atom` (info, val), `ident` (info,
/// rawVal, val, preresolved).
pub(super) fn encode_stx<C: Core>(h: &mut H<C>, inp: Ref<'_, Str>, s: &Stx) -> Obj<lean::Syntax> {
    match s {
        Stx::Missing => Obj::<lean::Syntax>::missing(),
        Stx::Node(i, k, args) => {
            let xs: Vec<_> = args.iter().map(|a| encode_stx(h, inp, a)).collect();
            Obj::<lean::Syntax>::node(encode_info(inp, *i), super::syntax::lean_name_owned(h, *k), Obj::array_of(xs.into_iter()))
        }
        Stx::Atom(i, v) => Obj::<lean::Syntax>::atom(encode_info(inp, *i), Obj::string_of(v)),
        Stx::Ident(i, (a, b), n, pre) => {
            let val = super::syntax::lean_name_owned(h, *n);
            Obj::<lean::Syntax>::ident(encode_info(inp, *i), substring(inp, *a, *b), val, encode_preresolved(h, pre))
        }
    }
}
/// An identifier's preresolved names as Lean's `List Syntax.Preresolved`.
pub(super) fn encode_preresolved<C: Core>(h: &mut H<C>, pre: &[crate::syntax::Pre]) -> Obj<List<lean::Preresolved>> {
    let xs: Vec<_> = pre.iter().map(|p| match p {
        crate::syntax::Pre::Namespace(ns) => Obj::<lean::Preresolved>::namespace(super::syntax::lean_name_owned(h, *ns)),
        crate::syntax::Pre::Decl(d, fs) => {
            let fields = Obj::<List<Str>>::list_of(fs.iter().map(|f| Obj::string_of(f)).collect::<Vec<_>>().into_iter());
            Obj::<lean::Preresolved>::decl(super::syntax::lean_name_owned(h, *d), fields)
        }
    }).collect();
    Obj::list_of(xs.into_iter())
}
pub(super) fn stx_of<C: Core>(h: &mut H<C>, s: Ref<'_, lean::Syntax>) -> R<Stx> {
    use super::syntax::info_of;
    use lean::{PreresolvedView, SyntaxView};
    Ok(match s.view() {
        SyntaxView::Missing => Stx::Missing,
        SyntaxView::Node(n) => {
            let info = info_of(n.info())?;
            let xs = n.args().iter().map(|x| stx_of(h, x)).collect::<R<Vec<_>>>()?;
            Stx::Node(info, native_name_ref(h, n.kind()), xs.into())
        }
        SyntaxView::Atom(a) => Stx::Atom(info_of(a.info())?, Rc::from(a.val().as_str())),
        SyntaxView::Ident(x) => {
            let info = info_of(x.info())?;
            let pre = x.preresolved().iter().map(|p| match p.view() {
                PreresolvedView::Namespace(ns) => crate::syntax::Pre::Namespace(native_name_ref(h, ns.ns())),
                PreresolvedView::Decl(d) => crate::syntax::Pre::Decl(native_name_ref(h, d.n()), d.fields().iter().map(|f| Rc::from(f.as_str())).collect()),
            }).collect();
            let raw = x.raw_val();
            Stx::Ident(info, (small(raw.start_pos())?, small(raw.stop_pos())?), native_name_ref(h, x.val()), pre)
        }
    })
}
