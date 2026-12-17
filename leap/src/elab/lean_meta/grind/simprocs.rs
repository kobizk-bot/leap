//! Cached grind simprocs built from immutable environment inputs.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::{Array, StRef};
use lean_rt::views::{ConstantInfo, Name};

/// The completed grind simproc table, keyed by its immutable environment inputs. Its keys and closed procedures
/// contain no declaration-local expressions, so the table can be shared by declarations of the module.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct Simprocs {
    pub(super) last: Option<SimprocTable>,
    reading: Option<Vec<ConstantRead>>,
}

pub(super) struct SimprocTable {
    pub(super) seval: Obj<lean::MetaSimpSimprocs>,
    pub(super) declarations: Obj<Any>,
    pub(super) builtin: Obj<Any>,
    pub(super) options: Obj<lean::Options>,
    pub(super) constants: Vec<ConstantRead>,
    pub(super) result: Obj<Array<lean::MetaSimpSimprocs>>,
}

pub(super) struct ConstantRead {
    pub(super) name: Obj<Name>,
    pub(super) value: Option<Obj<ConstantInfo>>,
}

impl SimprocTable {
    fn matches(
        &self,
        seval: Ref<lean::MetaSimpSimprocs>,
        declarations: Ref,
        builtin: Ref,
        options: Ref<lean::Options>,
    ) -> bool {
        self.seval.borrow().same(seval)
            && self.declarations.borrow().same(declarations)
            && self.builtin.borrow().same(builtin)
            && self.options.borrow().same(options)
    }
}

impl Simprocs {
    #[inline(always)]
    pub fn is_reading(&self) -> bool {
        self.reading.is_some()
    }

    pub fn clear(&mut self) {
        self.last = None;
    }

    /// The closed simprocs' construction reads constant bindings through `Environment.find?`.
    pub fn read_constant(&mut self, name: Ref<Name>, value: Option<Ref<ConstantInfo>>) {
        if let Some(reads) = &mut self.reading {
            if reads.iter().any(|read| read.name.borrow().eq(name)) {
                return;
            }
            reads.push(ConstantRead {
                name: name.to_owned(),
                value: value.map(Ref::to_owned),
            });
        }
    }
}

lean_rt::prim! {
    /// `getSimprocs._redArg (ctx) (coreRef) (world)`.
    fn get_simprocs[C: Core](rt: H<C>) for lean_rt::overrides::GrindGetSimprocsredArg => (ctx, core_ref, _w) -> Obj<IoResult<Array<lean::MetaSimpSimprocs>>> {
        get_simprocs_in(rt, ctx, core_ref)
    }
}

fn get_simprocs_in<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: Ref<lean::CoreContext>,
    core_ref: Ref<StRef<lean::CoreState>>,
) -> R<Obj<IoResult<Array<lean::MetaSimpSimprocs>>>> {
    let seval = lean_rt::calls::get_seval_simprocs(rt, ctx, core_ref, Erased)?;
    let Some(seval_value) = seval.borrow().ok() else {
        return Ok(seval.rethrow());
    };
    let state = core_ref.get_owned();
    let env = state.borrow().env();
    let decl_ext = lean_rt::calls::simproc_decl_ext(rt)?;
    let Some(declarations) = super::super::env::built_persistent_state_view(rt, decl_ext.borrow().erase(), env)?
    else {
        return rt.fallback_fn((ctx, core_ref, Erased));
    };
    let builtin_ref = lean_rt::calls::builtin_simproc_decls_ref(rt)?;
    let builtin = builtin_ref.borrow().get_owned();
    let options = ctx.to_cold().options();
    if let Some(table) = rt.host.grind_simprocs.last.take() {
        let mut same = table.matches(
            seval_value,
            declarations.borrow(),
            builtin.borrow(),
            options,
        );
        if same {
            for read in &table.constants {
                let found = super::super::env::lookup_constant_info(rt, env, read.name.borrow())?;
                let found = found.as_ref().map(Obj::borrow);
                let prior = read.value.as_ref().map(Obj::borrow);
                let same_value = match (found, prior) {
                    (None, None) => true,
                    (Some(a), Some(b)) => a.same(b),
                    _ => false,
                };
                if !same_value {
                    same = false;
                    break;
                }
            }
        }
        if same {
            let out = Obj::<IoResult<Array<lean::MetaSimpSimprocs>>>::ok(table.result.clone());
            rt.host.grind_simprocs.last = Some(table);
            return Ok(out);
        }
    }
    rt.host.grind_simprocs.reading = Some(Vec::new());
    let out = rt.fallback_fn((ctx, core_ref, Erased));
    let constants = rt
        .host
        .grind_simprocs
        .reading
        .take()
        .expect("simproc constant reads");
    let out: Obj<IoResult<Array<lean::MetaSimpSimprocs>>> = out?;
    if let Some(result) = out.borrow().ok() {
        rt.host.grind_simprocs.last = Some(SimprocTable {
            seval: seval_value.to_owned(),
            declarations,
            builtin,
            options: options.to_owned(),
            constants,
            result: result.to_owned(),
        });
    }
    Ok(out)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(get_simprocs::<C>());
}
