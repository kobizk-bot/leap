//! Decode the IR that Lean emits for a closed Name literal.
#![forbid(unsafe_code)]
use super::{Sym, Symbols};
use lean_rt::{ir::Ty, obj::*, view::Nat, views::{IrType, Name as LeanName}};
use lean_rt::view::Str;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
enum NameConstructor {
    Str,
    Num,
    MkStr(usize),
}

/// The prefix and last component of a name whose last component is a string.
fn string_component(n: Ref<'_>) -> Option<(Ref<'_>, &str)> {
    (!n.is_scalar() && n.obj_tag() == 1).then(|| (n.field(0), n.field(1).str()))
}

fn name_namespace(n: Ref<'_>) -> bool {
    let Some((lean, name)) = string_component(n) else { return false; };
    let Some((root, namespace)) = string_component(lean) else { return false; };
    root.same(Ref::scalar(0)) && namespace == "Lean" && name == "Name"
}

fn name_constructor(n: Ref<'_>) -> Option<NameConstructor> {
    use NameConstructor::*;
    let (prefix, last) = string_component(n)?;
    let (prefix, last, overridden) = if last == "_override" {
        let (prefix, last) = string_component(prefix)?;
        (prefix, last, true)
    } else {
        (prefix, last, false)
    };
    if !name_namespace(prefix) { return None; }
    match (last, overridden) {
        ("str", true) | ("mkStr", false) => Some(Str),
        ("num", true) | ("mkNum", false) => Some(Num),
        ("mkStr1", false) => Some(MkStr(1)),
        ("mkStr2", false) => Some(MkStr(2)),
        ("mkStr3", false) => Some(MkStr(3)),
        ("mkStr4", false) => Some(MkStr(4)),
        ("mkStr5", false) => Some(MkStr(5)),
        ("mkStr6", false) => Some(MkStr(6)),
        ("mkStr7", false) => Some(MkStr(7)),
        ("mkStr8", false) => Some(MkStr(8)),
        _ => None,
    }
}

fn anonymous_constructor(n: Ref<'_>) -> bool {
    let Some((prefix, last)) = string_component(n) else { return false; };
    // The lowered implementation of Name carries its computed hash in non-scalar constructors.
    let ctor = if last == "_impl" { prefix } else { n };
    string_component(ctor).is_some_and(|(prefix, last)| name_namespace(prefix) && last == "anonymous")
}

/// The straight-line fragment that constructs closed values: its result variable. Variables are IR's VarIds.
fn closed_body<'a>(decl: Ref<'a>, mut binding: impl FnMut(Ref<'a>, Ref<'a>, Ref<'a>) -> Option<()>) -> Option<Ref<'a>> {
    if decl.obj_tag() != 0 || decl.field(1).array_size() != 0 { return None; }
    let mut body = decl.field(3);
    while !body.is_scalar() {
        body = match body.obj_tag() {
            0 => {
                binding(body.field(0), body.field(1), body.field(2))?;
                body.field(3)
            }
            6 | 7 => body.field(2),
            10 => {
                let arg = body.field(0);
                return (!arg.is_scalar()).then(|| arg.field(0));
            }
            _ => return None,
        };
    }
    None
}

#[derive(Clone)]
enum Constant {
    Name(Obj<LeanName>),
    Str(Obj<Str>),
    Nat(Obj<Nat>),
}

pub(super) struct NameValue {
    pub value: Obj<LeanName>,
    pub declaration: Option<usize>,
}

pub(super) struct Constants<'a> {
    symbols: &'a Symbols<'a>,
    cache: FxHashMap<usize, Option<Constant>>,
    names: Vec<Option<Option<NameValue>>>,
}

impl<'a> Constants<'a> {
    pub(super) fn new(symbols: &'a Symbols<'a>) -> Self {
        Self {
            symbols,
            cache: FxHashMap::default(),
            names: (0..symbols.decls.len()).map(|_| None).collect(),
        }
    }

    fn lookup(&mut self, i: usize) -> Option<Constant> {
        if let Some(value) = self.cache.get(&i) { return value.clone(); }
        self.cache.insert(i, None);
        let value = self.decode(self.symbols.decls[i]);
        self.cache.insert(i, value.clone());
        value
    }

    /// Read a closed value without executing any IR. Each binding must feed the return value
    /// through literals, local zero-argument constants or the known Name constructors.
    fn decode(&mut self, decl: Ref<'a>) -> Option<Constant> {
        use Constant::*;
        // Each variable's value, by its VarId's word, and whether a later binding used it.
        let mut values = FxHashMap::<usize, (Constant, bool)>::default();
        let result = closed_body(decl, |var, ty, expr| {
            let value = match expr.obj_tag() {
                0 => {
                    let info = expr.field(0);
                    if !anonymous_constructor(info.field(0)) || expr.field(1).array_size() != 0
                        || (1..5).any(|i| !info.field(i).same(Ref::scalar(0)))
                    {
                        return None;
                    }
                    Name(Obj::<LeanName>::anonymous_impl())
                }
                6 => {
                    let symbol = expr.field(0);
                    let args = expr.field(1);
                    let len = args.array_size();
                    let mut arg = |i| {
                        let a = args.array_get(i);
                        if a.is_scalar() { return None; }
                        let (value, used) = values.get_mut(&a.field(0).addr())?;
                        *used = true;
                        Some(value.clone())
                    };
                    match name_constructor(symbol) {
                        Some(NameConstructor::Str) if len == 2 => {
                            let (Name(p), Str(s)) = (arg(0)?, arg(1)?) else { return None; };
                            Name(Obj::<LeanName>::str(p, s))
                        }
                        Some(NameConstructor::Num) if len == 2 => {
                            let (Name(p), Nat(n)) = (arg(0)?, arg(1)?) else { return None; };
                            Name(Obj::<LeanName>::num(p, n))
                        }
                        Some(NameConstructor::MkStr(arity)) if len == arity => {
                            let mut p = Obj::<LeanName>::anonymous_impl();
                            for i in 0..arity {
                                let Str(s) = arg(i)? else { return None; };
                                p = Obj::<LeanName>::str(p, s);
                            }
                            Name(p)
                        }
                        None if len == 0 => self.lookup(self.symbols.find(Sym::of(symbol))?)?,
                        _ => return None,
                    }
                }
                11 => {
                    let lit = expr.field(0);
                    let payload = lit.field(0);
                    if !ty.is_scalar() { return None; }
                    match (lit.obj_tag(), lean_rt::ir::decode_ty(ty.downcast::<IrType>().ok()?)) {
                        (0, Ty::Object | Ty::TObject | Ty::Tagged) => Nat(payload.downcast::<lean_rt::view::Nat>().ok()?.to_owned()),
                        (1, Ty::Object | Ty::TObject) => Str(payload.downcast::<lean_rt::view::Str>().ok()?.to_owned()),
                        _ => return None,
                    }
                }
                _ => return None,
            };
            values.insert(var.addr(), (value, false));
            Some(())
        })?;
        let (result, _) = values.remove(&result.addr())?;
        values.values().all(|(_, used)| *used).then_some(result)
    }

    pub(super) fn name(&mut self, i: usize) -> Option<&NameValue> {
        if self.names[i].is_none() {
            self.names[i] = Some(self.decode_name(i));
        }
        self.names[i].as_ref().and_then(Option::as_ref)
    }

    fn decode_name(&mut self, i: usize) -> Option<NameValue> {
        if !may_construct_name(self.symbols.decls[i]) { return None; }
        let Constant::Name(value) = self.lookup(i)? else { return None; };
        let declaration = self.symbols.find(Sym(value.borrow())).filter(|&i| self.symbols.aux[i]);
        Some(NameValue { value, declaration })
    }
}

/// A name builder's literal components may vary with its paired declaration.
fn may_construct_name(d: Ref<'_>) -> bool {
    let mut constructs_name = false;
    let closed = closed_body(d, |_, _, e| {
        constructs_name |= e.obj_tag() == 6 && name_constructor(e.field(0)).is_some();
        Some(())
    }).is_some();
    closed && constructs_name
}
