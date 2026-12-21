//! Command scopes between the native elaborator and Lean code. A command Lean code runs sees the scopes of the code that
//! runs it and leaves its changes there (`Command.State.scopes`, innermost first): the native scope stack goes to
//! Lean's list in a command's frame, and Lean's list replaces the native stack when a command Lean code runs starts and
//! when a Lean command returns. The fields Lean's scopes do not hold (active namespaces, local instances and attribute
//! entries, local macros) stay the native scope's of the same depth, or are the enclosing scope's for a new one.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{syntax, MetaHost};
use crate::core::Core;
use crate::elab::{Elab, OpenDecl, Scope, command::OuterScope};
use crate::shared::Shared;
use crate::name::Name;
use lean_rt::{interp::{R, Rt, trap}, obj::{Obj, Ref}, typed::Erased, view::{Array, List, Str}, views::{self as lean, OpenDeclView}};

type H<C> = MetaHost<C>;

fn name_list<C: Core>(h: &mut H<C>, ns: &[Name]) -> Obj<List<lean::Name>> {
    ns.iter().rev().fold(Obj::list_of(std::iter::empty()), |l, &n| Obj::<List<lean::Name>>::cons(syntax::lean_name_owned(h, n), l))
}

/// Lean's `openDecls` (newest first) of the native `opens` (oldest first).
pub(super) fn open_decls<C: Core>(h: &mut H<C>, opens: &[OpenDecl]) -> Obj<List<lean::OpenDecl>> {
    let mut l = Obj::list_of(std::iter::empty());
    for o in opens {
        let d = match o {
            OpenDecl::Simple(ns, exs) => Obj::simple(syntax::lean_name_owned(h, *ns), name_list(h, exs)),
            OpenDecl::Explicit(id, decl) => Obj::explicit(syntax::lean_name_owned(h, *id), syntax::lean_name_owned(h, *decl)),
        };
        l = Obj::<List<lean::OpenDecl>>::cons(d, l);
    }
    l
}

/// Lean's `openDecls` (newest first) of the native `opens` (oldest first), cached by `std::sync::Arc` identity.
pub(super) fn open_decls_cached<C: Core>(h: &mut H<C>, opens: &std::sync::Arc<Vec<OpenDecl>>) -> Obj<List<lean::OpenDecl>> {
    if let Some((cached, list)) = &h.open_decls_cache && std::sync::Arc::ptr_eq(cached, opens) {
        return list.clone();
    }
    let list = open_decls(h, opens);
    h.open_decls_cache = Some((opens.clone(), list.clone()));
    list
}

/// The names of the Lean `List Name` `l` (borrowed).
pub(super) fn names_of<C: Core>(h: &mut H<C>, l: Ref<List<lean::Name>>) -> Vec<Name> {
    l.iter().map(|n| syntax::native_name_ref(h, n)).collect()
}

/// The header a scope was opened with as Lean has it: the component (`namespace A.B` opens `A`, then `B`).
fn header_string<C: Core>(h: &mut H<C>, header: Name) -> String {
    h.elab_held().m.st_ref().names.last_str(header).unwrap_or("").to_string()
}

/// Lean's `Scope` of the native `scope`, opened with `header`.
fn to_lean<C: Core>(rt: &mut Rt<H<C>>, header: Name, scope: &Scope) -> R<Obj<lean::CommandScope>> {
    let h = header_string(&mut rt.host, header);
    let opts = super::options::of_scope(rt, &scope.options)?;
    let ns = syntax::lean_name_owned(&mut rt.host, scope.ns);
    let opens = open_decls_cached(&mut rt.host, &scope.opens);
    let levels = scope.univs.iter().fold(Obj::list_of(std::iter::empty()), |l, &n| Obj::<List<lean::Name>>::cons(syntax::lean_name_owned(&mut rt.host, n), l));
    let (decls, uids) = super::frame::section_variables_of(rt, &scope.var_decls, &scope.var_uids);
    let included = name_list(&mut rt.host, &scope.includes);
    let omitted = name_list(&mut rt.host, &scope.omits);
    lean_rt::calls::mk_scope(rt, Obj::<Str>::string_of(&h), opts, ns, opens, levels, decls, uids, included, omitted,
        scope.noncomputable, scope.public, scope.meta, scope.expose)
}

/// The header of the native current scope.
fn current_header<C: Core>(rt: &mut Rt<H<C>>) -> Name {
    rt.elab().command.scopes.last().map_or(Name::ANON, |o| o.header)
}

/// The current native scope's header as Lean has it.
pub(super) fn current_header_string<C: Core>(rt: &mut Rt<H<C>>) -> String {
    let h = current_header(rt);
    header_string(&mut rt.host, h)
}

/// The scopes around the native current one, innermost first: the tail of Lean's `scopes`. Reuses the cached prefix
/// across pushes, pops, and unchanged outer scopes.
pub(super) fn outer<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<List<lean::CommandScope>>> {
    let keys: Vec<(u64, Name)> = {
        let e = rt.elab();
        (0..e.command.scopes.len())
            .map(|d| (e.command.scopes[d].id, if d == 0 { Name::ANON } else { e.command.scopes[d - 1].header }))
            .collect()
    };
    let keep = rt.host.outer_scopes.iter().zip(&keys).take_while(|(c, (id, header))| c.0 == *id && c.1 == *header).count();
    rt.host.outer_scopes.truncate(keep);
    if keep == keys.len() {
        return Ok(rt.host.outer_scopes.last().map_or_else(|| Obj::list_of(std::iter::empty()), |c| c.3.clone()));
    }
    let tail_scopes: Vec<(u64, Name, Shared<Scope>)> = {
        let e = rt.elab();
        (keep..keys.len()).map(|d| (keys[d].0, keys[d].1, e.command.scopes[d].saved.clone())).collect()
    };
    let mut l = rt.host.outer_scopes.last().map_or_else(|| Obj::list_of(std::iter::empty()), |c| c.3.clone());
    for (id, header, scope) in &tail_scopes {
        let s = to_lean(rt, *header, scope)?;
        l = Obj::<List<lean::CommandScope>>::cons(s.clone(), l);
        rt.host.outer_scopes.push((*id, *header, s, l.clone()));
    }
    Ok(l)
}

/// Lean's `scopes` of the native stack, innermost first.
pub(super) fn all<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<List<lean::CommandScope>>> {
    let header = current_header(rt);
    let scope = rt.elab().command.scope.clone();
    let current = to_lean(rt, header, &scope)?;
    let rest = outer(rt)?;
    Ok(Obj::<List<lean::CommandScope>>::cons(current, rest))
}

/// The native scope stack at a command frame's entry. A forwarded command may replace it
/// temporarily, for example when a Verso code block uses its own `Command.State`.
#[derive(Default)]
pub(super) struct CommandFrame {
    original: Option<(Shared<Scope>, Shared<Vec<OuterScope>>)>,
}

impl CommandFrame {
    pub(super) fn is_unchanged(&self) -> bool {
        self.original.is_none()
    }

    /// The stack at the frame's entry, with the local entries the stack holds now at each depth: they are the
    /// environment's (`crate::elab::local_entries`), and leave with the layers Lean code drops.
    pub(super) fn restore<C: Core>(self, elab: &mut Elab<C>) {
        if let Some((mut current, mut outer)) = self.original {
            let saved = &elab.command;
            let at = |d: usize| saved.scopes.get(d).map(|o| &o.saved)
                .or_else(|| (d == saved.scopes.len()).then_some(&saved.scope));
            if !Shared::ptr_eq(&outer, &saved.scopes) {
                for d in 0..outer.len() {
                    if let Some(now) = at(d) && !Shared::ptr_eq(&outer[d].saved, now) {
                        outer[d].saved.take_local_entries(now);
                    }
                }
            }
            if let Some(now) = at(outer.len()) && !Shared::ptr_eq(&current, now) {
                current.take_local_entries(now);
            }
            elab.command.scope = current;
            elab.command.scopes = outer;
        }
    }
}

/// The native stack of Lean's `scopes` (`list`, borrowed, innermost first).
pub(super) fn set_native<C: Core>(rt: &mut Rt<H<C>>, list: Ref<List<lean::CommandScope>>) -> R<crate::meta::R<()>> {
    let base = super::options::of_scope(rt, &Default::default())?;
    let mut lean: Vec<(Ref<'_, lean::CommandScope>, Ref<'_, List<lean::CommandScope>>)> = Vec::new();
    let mut cur = list;
    while let Some((h, t)) = cur.uncons() {
        lean.push((h, cur));
        cur = t;
    }
    lean.reverse();
    let outer_count = lean.len().saturating_sub(1);
    let (old_outer, old_current) = {
        let e = rt.elab();
        (e.command.scopes.clone(), e.command.scope.clone())
    };
    let old_scope = |d: usize| -> Option<&Shared<Scope>> {
        if d < old_outer.len() { Some(&old_outer[d].saved) } else if d == old_outer.len() { Some(&old_current) } else { None }
    };
    let mut stack: Vec<(Name, Shared<Scope>, Option<u64>)> = Vec::with_capacity(lean.len());
    let mut new_outer_cache: Vec<(u64, Name, Obj<lean::CommandScope>, Obj<List<lean::CommandScope>>)> = Vec::with_capacity(outer_count);
    for (d, &(s, cell)) in lean.iter().enumerate() {
        if d < outer_count
            && let Some((cid, cheader, cscope, clist)) = rt.host.outer_scopes.get(d)
            && cscope.borrow().same(s)
            && old_outer.get(d).is_some_and(|o| o.id == *cid)
        {
            let id = *cid;
            let header = *cheader;
            new_outer_cache.push((id, header, cscope.clone(), clist.clone()));
            stack.push((header, old_outer[d].saved.clone(), Some(id)));
            continue;
        }
        let out = lean_rt::calls::scope_parts(rt, base.clone(), s.to_owned(), Erased)?;
        let p = match out.into_result() {
            Ok(parts) => parts,
            Err(error) => {
                let message = lean_rt::calls::io_error_to_string(rt, error)?;
                return trap(format!("building command scope failed: {}", message.borrow().as_str()));
            }
        };
        let p = p.borrow();
        let h = &mut rt.host;
        let header = p.header().as_str().to_string();
        let header = if header.is_empty() { Name::ANON } else { h.elab_held().m.st().names.str(Name::ANON, &header) };
        let mut scope = match old_scope(d) {
            Some(s) => s.clone(),
            None => {
                let mut s = stack.last().map(|x| x.1.clone()).unwrap_or_default();
                s.simp_depth = d;
                s
            }
        };
        let entries = p.changes().iter().map(|kv| (kv.fst().as_str().to_string(), kv.snd().as_str().to_string())).collect();
        scope.options = super::ScopeOptions::forwarded(rt, p.opts(), entries)?;
        let h = &mut rt.host;
        scope.ns = syntax::native_name_ref(h, p.curr_namespace());
        if let Some((cached_opens, cached_lean)) = &h.open_decls_cache && cached_lean.borrow().same(p.open_decls()) {
            scope.opens = cached_opens.clone();
        } else {
            let mut opens = Vec::new();
            for o in p.open_decls().iter() {
                opens.push(match o.view() {
                    OpenDeclView::Simple(v) => OpenDecl::Simple(syntax::native_name_ref(h, v.ns()), names_of(h, v.except())),
                    OpenDeclView::Explicit(v) => OpenDecl::Explicit(syntax::native_name_ref(h, v.id_()), syntax::native_name_ref(h, v.decl_name())),
                });
            }
            opens.reverse();
            scope.opens = std::sync::Arc::new(opens);
            if d == outer_count {
                h.open_decls_cache = Some((scope.opens.clone(), p.open_decls().to_owned()));
            }
        }
        let mut univs = names_of(h, p.level_names());
        univs.reverse();
        scope.univs = univs;
        let same_vars = h.section_vars.as_ref().is_some_and(|(_, (ds, us))| {
            let ds = ds.borrow();
            let pds = p.var_decls();
            (ds.same(pds) || (ds.len() == pds.len() && ds.iter().zip(pds.iter()).all(|(a, b)| a.same(b))))
                && us.borrow().same(p.var_u_ids())
        });
        if same_vars {
            let (cached_decls, cached_uids) = h.section_vars.as_ref().expect("checked").0.clone();
            let reuse_elab_vars = scope.var_uids == cached_uids
                && scope.var_decls.len() == cached_decls.len()
                && scope.var_decls.iter().zip(&cached_decls).all(|(a, b)| std::sync::Arc::ptr_eq(&a.0, &b.0) && a.1 == b.1);
            scope.var_decls = cached_decls;
            scope.var_uids = cached_uids;
            if !reuse_elab_vars {
                let (decls, uids) = (scope.var_decls.clone(), scope.var_uids.clone());
                scope.vars = match h.elab_held().vars_of_decls(&decls, &uids) {
                    Ok(v) => v,
                    Err(e) => return Ok(Err(e)),
                };
            }
        } else {
            scope.var_decls = p.var_decls().iter().map(|v| syntax::of_lean(h, v.erase())).collect::<R<_>>()?;
            scope.var_uids = p.var_u_ids().iter().map(|v| syntax::native_name_ref(h, v)).collect();
            let (decls, uids) = (scope.var_decls.clone(), scope.var_uids.clone());
            scope.vars = match h.elab_held().vars_of_decls(&decls, &uids) {
                Ok(v) => v,
                Err(e) => return Ok(Err(e)),
            };
            if d == outer_count {
                h.section_vars = Some(((scope.var_decls.clone(), scope.var_uids.clone()), (p.var_decls().to_owned(), p.var_u_ids().to_owned())));
            }
        }
        scope.includes = names_of(h, p.included_vars());
        scope.omits = names_of(h, p.omitted_vars());
        scope.noncomputable = p.is_noncomputable();
        scope.public = p.is_public();
        scope.meta = p.is_meta();
        scope.expose = p.expose();
        if d < outer_count {
            let id = h.elab_held().alloc_scope_id();
            new_outer_cache.push((id, header, s.to_owned(), cell.to_owned()));
            stack.push((header, scope, Some(id)));
        } else {
            stack.push((header, scope, None));
        }
    }
    rt.host.outer_scopes = new_outer_cache;
    let e = rt.elab();
    let mut stack = stack.into_iter();
    let (_, mut current, mut current_id) = stack.next().expect("a scope");
    let mut outer = Vec::new();
    for (header, scope, next_id) in stack {
        let id = current_id.unwrap_or_else(|| e.alloc_scope_id());
        let local_attrs_from = e.command.scopes.iter().find(|o| o.id == id).and_then(|o| o.local_attrs_from);
        outer.push(OuterScope { id, header, saved: std::mem::replace(&mut current, scope), local_attrs_from });
        current_id = next_id;
    }
    let previous = (std::mem::replace(&mut e.command.scope, current), std::mem::replace(&mut e.command.scopes, outer.into()));
    if let Some(frame) = &mut rt.host.scope_frame {
        frame.original.get_or_insert(previous);
    }
    Ok(Ok(()))
}
