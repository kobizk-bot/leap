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
    Input(usize),
    Interactive,
    Attribute(lean_rt::containers::SendObjs),
    Opaque(usize),
    Server(usize),
}

pub(in crate::elab::lean_meta) struct Returned {
    values: Heap<Binding>,
    terms: BranchTerms,
}

impl Returned {
    pub(in crate::elab::lean_meta) fn capture(
        rt: &mut Runtime,
        roots: &Roots,
        inputs: &[Obj],
    ) -> Result<Self> {
        let mut terms = TermRoots::default();
        let inputs: FxHashMap<_, _> = inputs.iter().enumerate().filter(|(_, o)| !o.borrow().is_scalar())
            .map(|(i, o)| (o.borrow().addr(), i)).collect();
        let values = roots.values.iter().map(State::ref_handle).collect::<Vec<_>>();
        let values = Heap::publish(&values, |o| {
            if o.is_shared() {
                if let Some(&i) = inputs.get(&o.addr()) { return Ok(Access::Handle(Binding::Input(i))); }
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
        })?;
        let terms = BranchTerms::returning(rt.elab().m.st_ref(), &terms);
        Ok(Self { values, terms })
    }

    pub(in crate::elab::lean_meta) fn install(self, rt: &mut Runtime, inputs: &[State]) -> Result<Vec<Obj>> {
        let roots = self.terms.replay(rt.elab().m.st());
        self.values.open(rt.tasks.owner_id(), |binding, _| {
            Ok(match binding {
                Binding::Expr(i) => handles::expr(&mut rt.host, roots.exprs[*i]),
                Binding::Level(i) => handles::level(&mut rt.host, roots.levels[*i]).erase(),
                Binding::Part(version, slot) => rt.host.exts.published_extensions.installed.get(version)
                    .ok_or("missing command input version")?[*slot].clone().into_obj(),
                Binding::Input(i) => inputs[*i].clone().into_obj(),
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
        })
    }
}
