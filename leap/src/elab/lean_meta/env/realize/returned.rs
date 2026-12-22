//! Results point back into the same persistent command version that
//! supplied their inputs. Rebind private handles before releasing the
//! reader store. Unmodified extension subtrees retain owner identity.
#![forbid(unsafe_code)]
use super::*;
use crate::branch_terms::{BranchTerms, TermRoots};
use lean_rt::obj::ObjKind;

enum Binding {
    Expr(usize),
    Level(usize),
    Part(Arc<Extension>, usize),
    Saved(Arc<Declaration>),
    Input(usize),
    ProofEnvironment {
        input: usize,
        names: std::ops::Range<usize>,
        extensions: Option<(Vec<usize>, Marks)>,
    },
    Interactive,
    Attribute(lean_rt::containers::SendObjs),
    Opaque(usize),
    Server(usize),
}

pub(in crate::elab::lean_meta) struct Returned {
    values: Heap<Binding>,
    terms: BranchTerms,
    frozen: Vec<(lean_meta::info::FrozenKind, usize)>,
}

impl Returned {
    pub(in crate::elab::lean_meta) fn capture(
        rt: &mut Runtime,
        roots: &Roots,
        inputs: &[Obj],
        environment: usize,
    ) -> Result<Self> {
        let source = Env::of(inputs[environment].borrow()).map_err(|Trap(t)| t)?;
        let mut terms = TermRoots::default();
        let inputs: FxHashMap<_, _> = inputs.iter().enumerate().filter(|(_, o)| !o.borrow().is_scalar())
            .map(|(i, o)| (o.borrow().addr(), i)).collect();
        let values = roots.values.iter().map(State::ref_handle).collect::<Vec<_>>();
        let (values, frozen) = Heap::publish_indexed(&values, rt, |rt, o| {
            if let Some(&i) = inputs.get(&o.addr()) { return Ok(Access::Handle(Binding::Input(i))); }
            // An info context reconstructs the frozen environment from its
            // template. Reuse its owner version, including the owner header,
            // when the proof sees precisely the input declaration view.
            if matches!(o.object_kind(), ObjKind::Ctor(0)) && o.num_objs() == 13
                && let Ok(view) = Env::of(o) && view.engine()
            {
                let current = constants_ref(view.constants());
                let original = constants_ref(source.constants());
                let same = current.bindings.ptr_eq(&original.bindings);
                let exts = exts_version(view.exts()).map_err(|Trap(t)| t)?;
                let initial = exts_version(source.exts()).map_err(|Trap(t)| t)?;
                if view.scope() != source.scope() || view.exporting() != source.exporting() {
                    return Err(format!("proof context differs: scope {} vs {}, epoch {} vs {}, exts {} vs {}, exporting {} vs {}",
                        view.scope(), source.scope(), view.epoch(), source.epoch(), exts, initial,
                        view.exporting(), source.exporting()));
                }
                if same && current.extra.is_none() && current.epoch_scope == original.epoch_scope && exts == initial {
                    return Ok(Access::Handle(Binding::Input(environment)));
                }
                // A realization can extend this proof's info context. Keep
                // the particular declarations visible at this node, even
                // after the owner has advanced past the theorem.
                let start = terms.names.len();
                let mut declarations = Vec::new();
                // Branching or rolling back can retain an earlier
                // installation of an existing name. Compare the binding
                // each environment actually sees, including absence.
                let mut changes = FxHashSet::default();
                if !same || current.epoch_scope != original.epoch_scope {
                    let epochs = &rt.host.exts.epochs;
                    for &n in current.bindings.keys().chain(original.bindings.keys()) {
                        let old = original.bindings.get(&n).and_then(|b| b.seen_by(epochs, source.epoch()));
                        let new = current.bindings.get(&n).and_then(|b| b.seen_by(epochs, view.epoch()));
                        match (old, new) {
                            (None, None) => {}
                            (Some(a), Some(b)) if Arc::ptr_eq(&a.identity, &b.identity) => {}
                            _ => { changes.insert(n); }
                        }
                    }
                }
                if let Some(extra) = &current.extra { changes.extend(extra.keys().copied()); }
                for n in changes {
                    let value = constant_at(rt, view.constants(), Name(n)).map_err(|Trap(t)| t)?;
                    terms.names.push(Name(n));
                    declarations.push(current.cache.keep(value.map_or_else(|| Obj::scalar(0), State::into_obj)));
                }
                // Numbered versions over a frozen scope hold just the
                // extension states changed by this branch. Their version
                // numbers are private to the reader.
                let extensions = if exts == initial {
                    None
                } else {
                    if exts == 0 || exts & FROZEN != 0 || rt.host.exts.checked_views.contains_key(&exts) {
                        return Err("unrelated extension version in a proof".into());
                    }
                    let mut keys = Vec::new();
                    for (&index, state) in &rt.host.exts.versions[exts - 1] {
                        keys.push(index);
                        declarations.push(current.cache.keep(state.clone().into_obj()));
                    }
                    Some((keys, rt.host.exts.version_records[exts - 1].clone()))
                };
                return Ok(Access::Project(Binding::ProofEnvironment {
                    input: environment, names: start..terms.names.len(), extensions,
                }, declarations));
            }
            if o.is_shared() {
                if let Some(Handle::Subtree(version, index)) = rt.host.exts.published_extensions.subtree(o) {
                    return Ok(Access::Handle(Binding::Part(version, index)));
                }
            }
            if o.is_persistent() && rt.host.hs.immutable_image_contains(&rt.host.im, o.addr()) {
                return Ok(Access::Shared);
            }
            if matches!(o.object_kind(), ObjKind::Ref) && roots.interactive.contains(&o.addr()) {
                return Ok(Access::Handle(Binding::Interactive));
            }
            if matches!(o.object_kind(), ObjKind::Ctor(_) | ObjKind::Closure)
                && let Some(key) = rt.host.exts.builtin_attributes.names.get(&o.addr())
            {
                let name = lean_rt::containers::SendObjs::try_new(vec![key.name().to_owned().erase()])?;
                return Ok(Access::Handle(Binding::Attribute(name)));
            }
            if let Some(f) = o.closure().map(|c| c.fun_id()) {
                if rt.has_local_constant_value(f) {
                    return Err("result closed over a private runtime constant".into());
                }
            }
            if let Some(saved) = o.external::<SavedRealization>() {
                return Ok(Access::Handle(Binding::Saved(Arc::clone(&saved.get().version))));
            }
            let Some((kind, data)) = o.external_word() else { return Ok(Access::Inspect) };
            let binding = match kind & 0xff {
                handles::K_EXPR | handles::K_LEVEL => {
                    let (kind, id) = handles::handle_id(o).map_err(|Trap(t)| t)?;
                    if kind == handles::K_EXPR {
                        terms.exprs.push(Expr(id));
                        Binding::Expr(terms.exprs.len() - 1)
                    } else {
                        terms.levels.push(Level(id));
                        Binding::Level(terms.levels.len() - 1)
                    }
                }
                lean_meta::lazy_value::K_LAZY_EXPR => return Ok(Access::Shared),
                K_OPAQUE => Binding::Opaque(data),
                K_SERVER_EXTS => Binding::Server(data),
                other => return Err(format!("unbound result resource {other}")),
            };
            Ok(Access::Handle(binding))
        }, |rt, o| rt.host.frozen_mctxs.mark(o))?;
        let terms = BranchTerms::relative(rt.elab().m.st_ref(), &terms);
        Ok(Self { values, terms, frozen })
    }

    pub(in crate::elab::lean_meta) fn install(self, rt: &mut Runtime, inputs: &[State]) -> Result<(Vec<Obj>, lean_rt::containers::SendObjs)> {
        let roots = self.terms.read(rt.elab().m.st_ref());
        let values = self.values.open(rt.tasks.owner_id(), |binding, declarations| {
            Ok(match binding {
                Binding::Expr(i) => handles::expr(&mut rt.host, roots.exprs[*i]),
                Binding::Level(i) => handles::level(&mut rt.host, roots.levels[*i]).erase(),
                Binding::Part(version, slot) => rt.host.exts.published_extensions.installed.get(version)
                    .ok_or("missing command input version")?[*slot].clone().into_obj(),
                Binding::Saved(version) => {
                    let slot = version.original.ok_or("missing saved realization slot")?;
                    let (original, _, _) = rt.host.exts.published_declarations.published.get(&slot)
                        .filter(|(_, key, _)| Arc::ptr_eq(key, version))
                        .ok_or("missing saved realization")?;
                    original.clone().into_obj()
                }
                Binding::Input(i) => inputs[*i].clone().into_obj(),
                Binding::ProofEnvironment { input, names, extensions } => {
                    let env = inputs[*input].ref_handle();
                    let view = Env::of(env).map_err(|Trap(t)| t)?;
                    let mut children = declarations.into_iter();
                    let constants = if names.is_empty() {
                        view.constants().to_owned()
                    } else {
                        let c = constants_ref(view.constants());
                        let mut extra = c.extra.clone().unwrap_or_default();
                        for (&n, value) in roots.names[names.clone()].iter().zip(&mut children) {
                            let value = (!value.borrow().is_scalar()).then_some(value);
                            extra.insert(n.0, Rc::new(ExtraConst(value, rt.host.exts.retired_objects.clone())));
                        }
                        constants_object_with_extra(&rt.host.exts, c.epoch_scope, &c.bindings, c.imported.clone(), Some(extra))
                    };
                    let extensions = extensions.as_ref().map(|(keys, marks)| {
                        let states = keys.iter().copied().zip(children.map(State::from)).collect();
                        rt.host.exts.push_marked_version(states, view.scope(), marks.clone())
                    });
                    with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env, |kernel| {
                        let mut updated = replace_field(kernel, 0, constants);
                        if let Some(exts) = extensions { updated.set(3, exts); }
                        updated
                    })
                }
                Binding::Interactive => Obj::<lean_rt::view::StRef<Any>>::unattached(Obj::scalar(0)).erase(),
                Binding::Attribute(name) => {
                    let key = super::NameRef::from_any(name.as_slice()[0].borrow());
                    rt.host.exts.builtin_attributes.entries.get(&key)
                        .ok_or_else(|| format!("unregistered attribute {}", lean_rt::name::to_string(key.0)))?
                        .clone().into_obj()
                },
                Binding::Opaque(data) => Obj::external_word(K_OPAQUE, *data),
                Binding::Server(data) => Obj::external_word(K_SERVER_EXTS, *data),
            })
        })?;
        rt.host.frozen_mctxs.install(self.frozen, &values)?;
        Ok((values, self.values.into_shared()))
    }
}
