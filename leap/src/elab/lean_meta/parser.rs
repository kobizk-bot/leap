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
use std::sync::Arc;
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
    /// Reusable Lean string objects for the current source file and file name across `run_go` calls.
    input_cache: Option<(Obj<Str>, Obj<Str>)>,
    /// Last `FileMap.ofString` result, keyed by the owned `Obj<Str>` heap address (which cannot be
    /// recycled while this cache holds an owned reference).
    pub(super) file_map_cache: Option<(Obj<Str>, Obj<lean::FileMap>)>,
    /// Last successful header in this task's command. A hit consumes fewer heartbeats, so
    /// switching tasks must preserve the caller's entry and start each child with an empty one.
    pub(super) parsed_header: Option<(Obj<Str>, usize, Obj<lean::ModuleHeader>)>,
}

impl<C: Core + 'static> Default for Parsing<C> {
    fn default() -> Self {
        Parsing {
            native: Rc::default(),
            ctxs: Vec::new(),
            tokens: None,
            aliases: None,
            input_cache: None,
            file_map_cache: None,
            parsed_header: None,
        }
    }
}

impl<C: Core + 'static> Parsing<C> {
    /// Drop cached source strings, `FileMap`, and parsed header when leaving a module.
    pub(super) fn clear_input_cache(&mut self) {
        self.input_cache = None;
        self.file_map_cache = None;
        self.parsed_header = None;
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
        if let Some((text, examined, header)) = &rt.host.parsing.parsed_header
            && crate::build::plan::same_header_input(text.borrow().bytes(), input.borrow().bytes(), *examined)
        {
            return Ok(Obj::<IoResult<lean::ModuleHeader>>::ok(header.clone()));
        }
        rt.host.parsing.parsed_header = None;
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
                if rt.host.command {
                    rt.host.parsing.parsed_header = Some((input, examined, header.clone()));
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
    let (inp, file_obj) = match &rt.host.parsing.input_cache {
        Some((cached_inp, cached_file))
            if cached_inp.borrow().as_str() == input && cached_file.borrow().as_str() == file =>
        {
            (cached_inp.clone(), cached_file.clone())
        }
        _ => {
            let inp = Obj::<Str>::string_of(input);
            let file_obj = Obj::<Str>::string_of(file);
            rt.host.parsing.input_cache = Some((inp.clone(), file_obj.clone()));
            (inp, file_obj)
        }
    };
    let cc = cacheable(rt, ctx)?;
    let s = encode_state(rt, inp.borrow(), st)?;
    let module = rt.elab().module;
    let env = super::env::environment(rt, module)?.ref_handle().to_owned();
    let opts = super::options::caller(rt)?;
    let ns = rt.elab().command.scope.ns;
    let ns = super::syntax::lean_name_owned(&mut rt.host, ns);
    let r = lean_rt::calls::run_parser_fn(rt, f, inp, file_obj, env, opts, ns, tokens, cc, s)?;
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
    ctx.forbidden = Rc::new(r3.snd().iter().map(|t| Arc::from(t.as_str())).collect());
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
    let expected = o.expected().iter().map(|t| Arc::from(t.as_str())).collect();
    Ok(Error { unexpected_tk, unexpected: Arc::from(o.unexpected().as_str()), expected })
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
        SyntaxView::Atom(a) => Stx::Atom(info_of(a.info())?, Arc::from(a.val().as_str())),
        SyntaxView::Ident(x) => {
            let info = info_of(x.info())?;
            let pre = x.preresolved().iter().map(|p| match p.view() {
                PreresolvedView::Namespace(ns) => crate::syntax::Pre::Namespace(native_name_ref(h, ns.ns())),
                PreresolvedView::Decl(d) => crate::syntax::Pre::Decl(native_name_ref(h, d.n()), d.fields().iter().map(|f| Arc::from(f.as_str())).collect()),
            }).collect();
            let raw = x.raw_val();
            Stx::Ident(info, (small(raw.start_pos())?, small(raw.stop_pos())?), native_name_ref(h, x.val()), pre)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};
    use crate::parse::chars::is_whitespace;
    use crate::parse::engine::{Kinds, Scope, line_starts};
    use crate::parse::verso::{VersoKinds, run_verso_comment_body_with};

    struct NoNative;
    impl NativeParsers<crate::meta::Meta> for NoNative {
        fn run(&mut self, _: &mut Elab<crate::meta::Meta>, _: u32, _: &str, _: &str, _: &Ctx, _: &mut St) {
            unreachable!("versoCommentBody does not invoke native parser callbacks")
        }
    }

    fn init_doc_open_state(src: &str, open_pos: usize, delim: &str) -> St {
        let stop = open_pos + delim.len();
        let mut ws_end = stop;
        for ch in src[stop..].chars() {
            if is_whitespace(ch) {
                ws_end += ch.len_utf8();
            } else {
                break;
            }
        }
        let mut st = St::new(src.len(), ws_end as u32);
        st.stack.push(Stx::Atom(
            Info::Orig {
                lead: open_pos as u32,
                pos: open_pos as u32,
                end: stop as u32,
                trail: ws_end as u32,
            },
            delim.into(),
        ));
        st
    }

    fn info_eq(a: Info, b: Info) -> bool {
        match (a, b) {
            (Info::None, Info::None) => true,
            (
                Info::Orig { lead: l1, pos: p1, trail: t1, end: e1 },
                Info::Orig { lead: l2, pos: p2, trail: t2, end: e2 },
            ) => l1 == l2 && p1 == p2 && t1 == t2 && e1 == e2,
            (
                Info::Synth { pos: p1, end: e1, canonical: c1 },
                Info::Synth { pos: p2, end: e2, canonical: c2 },
            ) => p1 == p2 && e1 == e2 && c1 == c2,
            _ => false,
        }
    }

    fn stx_eq(a: &Stx, b: &Stx) -> bool {
        match (a, b) {
            (Stx::Missing, Stx::Missing) => true,
            (Stx::Atom(i1, v1), Stx::Atom(i2, v2)) => info_eq(*i1, *i2) && v1 == v2,
            (Stx::Ident(i1, r1, n1, p1), Stx::Ident(i2, r2, n2, p2)) => {
                info_eq(*i1, *i2) && r1 == r2 && n1 == n2 && p1 == p2
            }
            (Stx::Node(i1, k1, a1), Stx::Node(i2, k2, a2)) => {
                info_eq(*i1, *i2)
                    && k1 == k2
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2.iter()).all(|(x, y)| stx_eq(x, y))
            }
            _ => false,
        }
    }

    fn stack_eq(a: &[Stx], b: &[Stx]) -> bool {
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| stx_eq(x, y))
    }

    fn check_verso_case(
        el: &mut Elab<crate::meta::Meta>,
        lean_h: u32,
        k: &Kinds,
        vk: VersoKinds,
        ctx: &Ctx,
        label: &str,
        src: &str,
        open_pos: usize,
        delim: &str,
        expect_fallback: bool,
    ) {
        let lines = line_starts(src);
        let mut st_rust = init_doc_open_state(src, open_pos, delim);
        let mut st_lean = init_doc_open_state(src, open_pos, delim);

        let handled = run_verso_comment_body_with(
            src,
            &lines,
            k,
            vk,
            &mut el.m.st().names,
            &ctx.scope.tokens,
            &mut st_rust,
        );
        assert_eq!(handled, !expect_fallback, "{label}: unexpected fallback flag");
        if expect_fallback {
            // State must be left unmodified for fallback to Lean.
            assert!(stack_eq(&st_rust.stack, &st_lean.stack), "{label}: fallback mutated stack");
            assert_eq!(st_rust.pos, st_lean.pos, "{label}: fallback mutated pos");
            assert_eq!(st_rust.err.is_some(), st_lean.err.is_some(), "{label}: fallback mutated err");
            return;
        }

        run_parser_fn(el, lean_h, src, "test.lean", ctx, &mut st_lean, &mut NoNative)
            .unwrap_or_else(|e| panic!("{label}: Lean versoCommentBody failed: {e}"));

        assert_eq!(
            st_rust.err,
            st_lean.err,
            "{label}: error mismatch\n  src={src:?}"
        );
        assert_eq!(st_rust.pos, st_lean.pos, "{label}: pos mismatch\n  src={src:?}");
        assert!(
            stack_eq(&st_rust.stack, &st_lean.stack),
            "{label}: Stx mismatch!\n  src={src:?}\n  rust={:#?}\n  lean={:#?}",
            st_rust.stack,
            st_lean.stack,
        );
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn verso_comment_body_matches_lean_and_caches_file_map() {
        let h = std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                type Native = crate::meta::Meta;
                super::super::set_imports(&["Lean".into()]);
                let mut el = Elab::new(Native::new(
                    Store::empty(),
                    Env::new(Vec::new()),
                    Default::default(),
                ));
                let verso_name = el.m.n("Lean.Parser.Command.versoCommentBody");
                let (lean_h, _) = eval_parser(&mut el, LeanParser::Declaration(verso_name), &[])
                    .expect("eval Lean.Parser.Command.versoCommentBody");
                let k = Kinds::new(&mut el.m.st().names);
                let vk = VersoKinds::new(&mut el.m.st().names);
                let scope = std::sync::Arc::new(Scope {
                    tokens: TokenTable::default(),
                    cats: Default::default(),
                    scoped: Default::default(),
                    deferred_scoped: Default::default(),
                    active: Default::default(),
                    kinds: Default::default(),
                });
                let ctx = Ctx {
                    prec: 0,
                    quot_depth: 0,
                    suppress_inside_quot: false,
                    saved_pos: None,
                    forbidden: Rc::new(Vec::new()),
                    scope,
                    opened: Rc::new(Vec::new()),
                    verso: true,
                    verso_module: Some(true),
                };

                let cases: &[(&str, &str, bool)] = &[
                    ("empty", "/-- -/ def x := 1", false),
                    ("empty_newlines", "/--\n\n-/ def x := 1", false),
                    ("simple_para", "/-- Hello world! -/ def x := 1", false),
                    ("multiline_para", "/--\nLine one\nLine two\n\nSecond para.\n-/", false),
                    ("indented_doc", "  /--\n  Indented line 1\n    Indented line 2\n  -/", false),
                    ("escapes", r"/-- Escaped \* \_ \[ \] \{ \} \` \\ \!\[ \$` \$$` -/", false),
                    ("dollars_and_bang", "/-- Price is $5, $$10, !bang, $$$`x` -/", false),
                    ("emph_and_bold", "/-- _em_ and *bold* and **nested *bold* and __deep _em___** -/", false),
                    ("inline_code", "/-- `x + 1` and `` `a` `` and `` ` `` and `  ` -/", false),
                    ("inline_code_boundary_spaces", "/-- ` a ` and ` a\nb ` and `` `a` `` -/", false),
                    ("inline_code_multiline", "  /--\n  `line1\n  line2\n    indented`\n  -/", false),
                    ("math", "/-- $`x^2` and $$`\\sum_i x_i` -/", false),
                    ("links_and_images", "/-- [click](https://example.com/a\\)b) [ref][r1] ![alt\\]text](img.png) [^fn1] -/", false),
                    ("roles_bracketed", "/-- {lean}[Nat.add] and {name +flag -off (k := \"v\") x := 42 1.5}[body] -/", false),
                    ("roles_non_bracketed", "/-- {lean}`Nat.add` and {tech}_term_ -/", false),
                    ("header_first_line", "/-! # Title\n\nBody text. -/", false),
                    ("header_multiline", "  /-!\n  ## Subheading\n  Paragraph\n  -/", false),
                    ("unordered_lists", "/--\n* item 1\n  cont\n* item 2\n\n- dash 1\n- dash 2\n\n+ plus 1\n-/", false),
                    ("ordered_lists", "/--\n1. first\n2. second\n\n1) paren one\n2) paren two\n-/", false),
                    ("desc_list", "/--\n: term 1\n  desc 1\n: term 2\n  desc 2\n-/", false),
                    ("blockquote", "/--\n> quoted line\n> second line\n>\n> > nested\n-/", false),
                    ("code_block", "  /--\n  ```lean +show (name := \"ex\")\n  def f := 1\n\n    def g := 2\n  ```\n  -/", false),
                    ("code_block_nested_ticks", "/--\n````\n```\ninside\n```\n````\n-/", false),
                    ("directive_nested", "/--\n:::: outer a := 1\n::: inner +flag\nbody\n:::\n::::\n-/", false),
                    ("block_command", "/--\n{include 1 \"foo\"}\n\nAfter.\n-/", false),
                    ("link_and_footnote_refs", "/--\n[r1]: https://example.com   \n[^fn1]: Footnote body.\n-/", false),
                    ("unicode_columns", "  /--\n  αβγ `code\n  δ` _ε_\n  -/", false),
                    ("comment_after_close", "/-- ok -/ -- line comment\ndef x := 1", false),
                    ("nested_comment_in_doc", "/-- a /- nested -/ b -/", false),
                    ("err_unclosed_code", "/-- `unclosed -/", false),
                    ("err_too_many_ticks", "/-- `a `` b` -/", false),
                    ("err_unclosed_emph", "/-- _unclosed -/", false),
                    ("err_header_no_space", "/--\n#nospace\n-/", false),
                    ("err_header_indented", "/--\n  # indented header\n-/", false),
                    ("err_tab", "/--\n\ttabbed\n-/", false),
                    ("err_trailing_backslash", "/-- trailing \\-/", false),
                    ("err_multiline_str_arg", "/-- {foo \"a\nb\"}[x] -/", false),
                    ("err_midline_link_ref", "/--\n> [r]: url\n-/", false),
                    ("err_unclosed_comment", "/-- unclosed", true),
                    ("err_unclosed_trailing_dash", "/-- x-", true),
                    ("err_unclosed_trailing_slash", "/-- x/", true),
                    ("err_trailing_unclosed_comment", "/-- ok -/ /- x-", true),
                    ("metadata_fallback", "/-!\n%%%\nfoo := 1\n%%%\n-/", true),
                ];

                for &(label, src, expect_fallback) in cases {
                    let (open_pos, delim) = if let Some(p) = src.find("/--") {
                        (p, "/--")
                    } else {
                        (src.find("/-!").unwrap(), "/-!")
                    };
                    check_verso_case(&mut el, lean_h, &k, vk, &ctx, label, src, open_pos, delim, expect_fallback);
                }

                // Verify `run_go` input cache and `FileMap.ofString` cache reuse and invalidation.
                let src1 = "/-- first -/\n/-- second -/";
                let mut st1 = init_doc_open_state(src1, 0, "/--");
                run_parser_fn(&mut el, lean_h, src1, "a.lean", &ctx, &mut st1, &mut NoNative).unwrap();
                let (inp_addr1, fm_addr1) = {
                    let meta = Meta::enter(&mut el).unwrap();
                    let inp_addr = meta.rt.host.parsing.input_cache.as_ref().unwrap().0.borrow().addr();
                    let fm_addr = meta.rt.host.parsing.file_map_cache.as_ref().unwrap().1.borrow().addr();
                    (inp_addr, fm_addr)
                };
                let mut st2 = init_doc_open_state(src1, src1.rfind("/--").unwrap(), "/--");
                run_parser_fn(&mut el, lean_h, src1, "a.lean", &ctx, &mut st2, &mut NoNative).unwrap();
                {
                    let mut meta = Meta::enter(&mut el).unwrap();
                    assert_eq!(
                        meta.rt.host.parsing.input_cache.as_ref().unwrap().0.borrow().addr(),
                        inp_addr1,
                        "second run_go on same input should reuse cached Obj<Str>"
                    );
                    assert_eq!(
                        meta.rt.host.parsing.file_map_cache.as_ref().unwrap().1.borrow().addr(),
                        fm_addr1,
                        "second run_go on same input should reuse cached FileMap"
                    );
                    meta.rt.host.parsing.clear_input_cache();
                    assert!(meta.rt.host.parsing.input_cache.is_none());
                    assert!(meta.rt.host.parsing.file_map_cache.is_none());
                }
            })
            .unwrap();
        h.join().unwrap();
    }

    /// Differential corpus sweep over every `.lean` file in `LEAP_VERSO_CORPUS_DIR` (defaults to
    /// the checked-in `tests/fixtures` directory; set `LEAP_VERSO_CORPUS_DIR` to sweep Mathlib).
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn verso_comment_body_corpus_parity() {
        let dir = std::env::var("LEAP_VERSO_CORPUS_DIR")
            .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures").to_string());
        let h = std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                type Native = crate::meta::Meta;
                super::super::set_imports(&["Lean".into()]);
                let mut el = Elab::new(Native::new(
                    Store::empty(),
                    Env::new(Vec::new()),
                    Default::default(),
                ));
                let verso_name = el.m.n("Lean.Parser.Command.versoCommentBody");
                let (lean_h, _) = eval_parser(&mut el, LeanParser::Declaration(verso_name), &[])
                    .expect("eval Lean.Parser.Command.versoCommentBody");
                let k = Kinds::new(&mut el.m.st().names);
                let vk = VersoKinds::new(&mut el.m.st().names);
                let scope = std::sync::Arc::new(Scope {
                    tokens: TokenTable::default(),
                    cats: Default::default(),
                    scoped: Default::default(),
                    deferred_scoped: Default::default(),
                    active: Default::default(),
                    kinds: Default::default(),
                });
                let ctx = Ctx {
                    prec: 0,
                    quot_depth: 0,
                    suppress_inside_quot: false,
                    saved_pos: None,
                    forbidden: Rc::new(Vec::new()),
                    scope,
                    opened: Rc::new(Vec::new()),
                    verso: true,
                    verso_module: Some(true),
                };

                let mut files = Vec::new();
                fn walk(p: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
                    let Ok(rd) = std::fs::read_dir(p) else { return };
                    for e in rd.flatten() {
                        let path = e.path();
                        if path.is_dir() {
                            walk(&path, out);
                        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
                            out.push(path);
                        }
                    }
                }
                walk(std::path::Path::new(&dir), &mut files);
                files.sort();

                let mut checked = 0usize;
                let mut fallbacks = 0usize;
                let mut failures = 0usize;
                let mut diffs = Vec::new();

                for path in &files {
                    let Ok(src) = std::fs::read_to_string(path) else { continue };
                    let bytes = src.as_bytes();
                    let lines = line_starts(&src);
                    let mut i = 0usize;
                    while i + 2 < bytes.len() {
                        // Skip line comments and string literals to avoid false doc markers.
                        if bytes[i] == b'"' {
                            i += 1;
                            while i < bytes.len() {
                                if bytes[i] == b'\\' {
                                    i = (i + 2).min(bytes.len());
                                } else if bytes[i] == b'"' {
                                    i += 1;
                                    break;
                                } else {
                                    i += 1;
                                }
                            }
                            continue;
                        }
                        if bytes[i] == b'-' && bytes[i + 1] == b'-' {
                            while i < bytes.len() && bytes[i] != b'\n' {
                                i += 1;
                            }
                            continue;
                        }
                        if bytes[i] == b'/' && bytes[i + 1] == b'-' {
                            let is_doc = matches!(bytes[i + 2], b'-' | b'!')
                                && !(bytes[i + 2] == b'-' && i + 3 < bytes.len() && bytes[i + 3] == b'/');
                            if is_doc {
                                let delim = if bytes[i + 2] == b'-' { "/--" } else { "/-!" };
                                let mut st_rust = init_doc_open_state(&src, i, delim);
                                let mut st_lean = init_doc_open_state(&src, i, delim);
                                let handled = run_verso_comment_body_with(
                                    &src,
                                    &lines,
                                    &k,
                                    vk,
                                    &mut el.m.st().names,
                                    &ctx.scope.tokens,
                                    &mut st_rust,
                                );
                                if !handled {
                                    fallbacks += 1;
                                    i += 3;
                                    continue;
                                }
                                run_parser_fn(&mut el, lean_h, &src, "corpus.lean", &ctx, &mut st_lean, &mut NoNative)
                                    .unwrap();
                                checked += 1;
                                let is_parse_fail = st_rust.stack.last().is_some_and(|n| {
                                    n.args().first().and_then(|c| c.node_kind()) == Some(vk.parse_failure)
                                });
                                if is_parse_fail {
                                    failures += 1;
                                }
                                if st_rust.err != st_lean.err
                                    || st_rust.pos != st_lean.pos
                                    || !stack_eq(&st_rust.stack, &st_lean.stack)
                                {
                                    let end = st_lean.pos.min(src.len() as u32) as usize;
                                    let clip = src.floor_char_boundary(end.min(i + 240).min(src.len()));
                                    let snippet = &src[i..clip];
                                    diffs.push(format!(
                                        "{}:{i} (rust_pos={} lean_pos={} rust_err={:?} lean_err={:?}): {snippet:?}",
                                        path.display(),
                                        st_rust.pos,
                                        st_lean.pos,
                                        st_rust.err,
                                        st_lean.err,
                                    ));
                                    if diffs.len() >= 20 {
                                        break;
                                    }
                                }
                                i = (st_lean.pos as usize).max(i + 3);
                                continue;
                            } else {
                                // Regular block comment: skip nested /- ... -/
                                let mut depth = 1usize;
                                i += 2;
                                while i + 1 < bytes.len() && depth > 0 {
                                    if bytes[i] == b'/' && bytes[i + 1] == b'-' {
                                        depth += 1;
                                        i += 2;
                                    } else if bytes[i] == b'-' && bytes[i + 1] == b'/' {
                                        depth -= 1;
                                        i += 2;
                                    } else {
                                        i += 1;
                                    }
                                }
                                continue;
                            }
                        }
                        i += 1;
                    }
                    if diffs.len() >= 20 {
                        break;
                    }
                }
                eprintln!(
                    "verso corpus parity: checked={checked} parse_failures={failures} fallbacks={fallbacks} diffs={}",
                    diffs.len()
                );
                assert!(checked > 0, "expected at least one docstring in {dir}");
                assert!(diffs.is_empty(), "verso corpus diffs:\n{}", diffs.join("\n"));
            })
            .unwrap();
        h.join().unwrap();
    }
}
