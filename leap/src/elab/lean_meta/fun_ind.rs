//! Re-entry for source-defined functional principles. Imported recursion metadata stays in Lean's extension states.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use crate::elab::predef::fun_ind::FunIndInfo;
use super::{Meta, MetaHost, env};
use super::syntax::{lean_name_owned, native_name_ref};
use crate::core::Core;
use crate::env::Kind;
use crate::meta::{Ctx, Transparency};
use crate::name::Name;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::{Erased, Signature as _, Value};
use lean_rt::view::{Array, IoResult, Opt, StRef};
use lean_rt::views::{self as lean, EstOutView};

// `getFunInduct? (unfolding) (cases) (declName)` and the Core context, state reference and world.
fn get_fun_induct_in<C: Core>(
    rt: &mut Rt<MetaHost<C>>, unfolding: bool, cases: bool, name: Obj<lean::Name>,
    cctx: Ref<lean::CoreContext>, csref: Ref<StRef<lean::CoreState>>, world: Erased,
) -> R<Obj<IoResult<Opt<lean::Name>>>> {
    let native_name = native_name_ref(&mut rt.host, name.borrow());
    let state = csref.get_owned();
    let hidden = env::hidden(rt, super::env::Env::of(state.borrow().env())?, native_name);
    drop(state);
    if hidden {
        return Ok(Obj::<IoResult<Opt<lean::Name>>>::ok(Obj::none()));
    }
    let cases_enabled = cases;
    let native = {
        let e = rt.elab();
        e.m.find(native_name).is_some_and(|c| !c.unsafe_ && matches!(c.kind, Kind::Def { .. }))
            && (cases_enabled || e.has_rec_eqn_info(native_name))
    };
    if !native {
        // Lean's imported extension lookup also performs reserved-name actions.
        return rt.fallback_fn((unfolding, cases, name, cctx, csref, world));
    }
    let suffix = match (cases_enabled, unfolding) {
        (false, false) => "induct",
        (false, true) => "induct_unfolding",
        (true, false) => "fun_cases",
        (true, true) => "fun_cases_unfolding",
    };
    super::boundary::decl_ngen_from_core(&mut rt.host, csref)?;
    let (principle, added, replays, success) = super::boundary::for_core_state(rt, csref, |rt| {
        let e = rt.elab();
        let principle = e.m.st().names.str(native_name, suffix);
        let consts = e.effects.consts.len();
        let aux = e.aux_decls.len();
        let replayed = e.replayed.len();
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        e.m.set_lctx(Ctx(0));
        e.m.set_transparency(Transparency::Default);
        let saved_level_depth = e.m.enter_depth();
        let result = e.realize_reserved(principle);
        e.m.exit_depth(saved_level_depth);
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        let mut added: Vec<_> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        let replays: Vec<_> = { let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
        (principle, added, replays, result.is_ok() && e.m.find(principle).is_some())
    })?;
    super::boundary::decl_ngen_to_core(rt, csref)?;
    env::added_constants(rt, &added, csref)?;
    env::replayed_constants(rt, &replays, csref)?;
    let result = if success { Obj::some(lean_name_owned(&mut rt.host, principle)) } else { Obj::none() };
    Ok(Obj::<IoResult<Opt<lean::Name>>>::ok(result))
}

lean_rt::prim! {
    /// `getFunInduct? (unfolding) (cases) (declName)` in `CoreM`.
    fn get_fun_induct[C: Core](rt: MetaHost<C>) for lean_rt::overrides::GetFunInduct => (unfolding, cases, name, cctx, csref, world) -> Obj<IoResult<Opt<lean::Name>>> {
        get_fun_induct_in(rt, unfolding, cases, name, cctx, csref, world)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(get_fun_induct::<C>());
}

fn decode_fun_ind_info<C: Core>(rt: &mut Rt<MetaHost<C>>, opt: Ref<'_>) -> R<Option<FunIndInfo>> {
    if opt.is_scalar() {
        return Ok(None);
    }
    let info = opt.field(0);
    let fun_name = native_name_ref(&mut rt.host, info.field(0).downcast::<lean::Name>().map_err(Trap)?);
    let induct_name = native_name_ref(&mut rt.host, info.field(1).downcast::<lean::Name>().map_err(Trap)?);
    let mask_arr = info.field(2).downcast::<Array<Any>>().map_err(Trap)?;
    let level_mask: Vec<bool> = mask_arr.iter().map(|b| b.unbox() != 0).collect();
    let params_arr = info.field(3).downcast::<Array<Any>>().map_err(Trap)?;
    let mut params = Vec::with_capacity(params_arr.len());
    for p in params_arr.iter() {
        let kind = match p.unbox() {
            0 => "dropped",
            1 => "param",
            2 => "target",
            k => return Err(Trap(format!("invalid FunIndParamKind tag {k}"))),
        };
        params.push(kind);
    }
    Ok(Some(FunIndInfo { fun_name, induct_name, level_mask, params }))
}

fn fun_ind_info_lean_fallback<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    ext_ref: Ref<'_>,
    env: Obj,
    lean_name: Obj<lean::Name>,
) -> R<Option<Obj>> {
    let Some(find_fn) = rt.find_str("Lean.MapDeclarationExtension.find?._redArg") else { return Ok(None) };
    let async_mode = ext_ref.field(0).field(2).to_owned();
    rt.call_ir_values(find_fn, vec![
        Value::Obj(ext_ref.to_owned()),
        Value::Obj(env),
        Value::Obj(lean_name.erase()),
        Value::Obj(async_mode),
        Value::Scalar(0),
    ]).map(Some)
}

impl<C: Core> crate::elab::Elab<C> {
    /// Look up `induct_name` in Lean's `Lean.Meta.funIndInfoExt` (`getFunIndInfoForInduct?`),
    /// reading imported `.olean` entries natively without entering Lean bytecode where possible.
    pub(in crate::elab) fn lean_meta_fun_ind_info(&mut self, induct_name: Name) -> crate::meta::R<Option<FunIndInfo>> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let result = (|| -> R<Option<FunIndInfo>> {
            let ext_ref = match rt.host.exts.fun_ind_info_ext {
                Some(p) => p,
                None => {
                    let Some(f) = rt.find_str("Lean.Meta.funIndInfoExt") else { return Ok(None) };
                    let p = rt.call_values(f, Vec::new())?.persist();
                    rt.host.exts.fun_ind_info_ext = Some(p);
                    p
                }
            };
            let env = env::environment(rt, module)?;
            let lean_name = lean_name_owned(&mut rt.host, induct_name);
            let checked = env::Env::of(env.ref_handle())?;
            let opt = match env::map_decl_ext_find(rt, ext_ref, checked, lean_name.borrow().erase())? {
                Some(opt) => opt,
                None => {
                    let Some(opt) = fun_ind_info_lean_fallback(rt, ext_ref, env.into_obj(), lean_name)? else {
                        return Ok(None);
                    };
                    opt
                }
            };
            decode_fun_ind_info(rt, opt.borrow())
        })();
        drop(meta);
        result.map_err(crate::meta::Ex::trap)
    }

    /// Realize an imported stock `.olean` function's functional induction principle via Lean's
    /// `Lean.Meta.getFunInduct?`, taking up the realized constants, records, and diagnostics.
    pub(in crate::elab) fn lean_meta_get_fun_induct(
        &mut self, unfolding: bool, cases: bool, fun_name: Name,
    ) -> crate::meta::R<Option<Name>> {
        let reference = self.get_ref().clone();
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let caller = rt.host.sync.suspend();
        let (lctx, transparency, floor, depth) = {
            let m = &rt.elab().m;
            (m.lctx(), m.transparency(), m.level_floor(), m.mctx_depth())
        };
        let result = (|| -> R<crate::meta::R<Option<Name>>> {
            if rt.find_str(lean_rt::overrides::GetFunInduct::NAME).is_none() {
                return Ok(Ok(None));
            }
            let f = rt.ir_fn::<lean_rt::overrides::GetFunInduct>()?;
            if let Some(cell) = rt.host.core_state() {
                super::frame::take_macro_scope(cell.borrow())?;
            }
            let ref_stx = super::syntax::to_lean_owned(&mut rt.host, &reference);
            let epoch0 = rt.host.exts.newest_epoch();
            let spec = super::frame::current_scope_spec(rt, super::frame::FrameIn {
                lctx: Ctx(0), roots: &[], ref_stx, command: false,
            })?;
            let env0 = env::State::of(spec.borrow().env());
            let cctx = lean_rt::calls::frame_spec_core_context(rt, spec.clone(), Erased)?;
            let cctx = super::io_value(rt, cctx, "Core context")?;
            let cstate = lean_rt::calls::frame_spec_core_state(rt, spec.borrow(), Erased)?;
            let csref = rt.new_ref(cstate);
            let initial = super::messages::resume_core(rt, csref.borrow())?;
            let lean_name = lean_name_owned(&mut rt.host, fun_name);
            let outer_core = rt.host.replace_core_state(Some(csref.clone()));
            let out = super::layers::in_lean_frame(rt, |rt| {
                rt.call_ir_sig(f, (unfolding, cases, lean_name, cctx.borrow(), csref.borrow(), Erased))
            });
            rt.host.replace_core_state(outer_core);
            let out = out?;
            super::boundary::decl_ngen_from_core(&mut rt.host, csref.borrow())?;
            let final_state = csref.borrow().get_owned();
            super::advance_macro_scope(final_state.borrow().next_macro_scope())?;
            if let Some(cell) = rt.host.core_state() {
                super::frame::give_macro_scope(rt, cell.borrow())?;
            }
            super::frame::finish_environment(rt, &env0, final_state.borrow().env(), epoch0)?;
            super::messages::finish_core(rt, initial, csref.borrow())?;
            let res = match out.borrow().view() {
                EstOutView::Ok(v) => Ok(v.field0().get().map(|n| native_name_ref(&mut rt.host, n))),
                EstOutView::Error(v) => Err(super::frame::exception(rt, v.field0())?),
            };
            Ok(res)
        })();
        {
            let m = &mut rt.elab().m;
            m.set_mctx_depth(depth);
            m.set_level_floor(floor);
            m.set_lctx(lctx);
            m.set_transparency(transparency);
        }
        super::state::resume(rt, caller);
        drop(meta);
        result.unwrap_or_else(|t| Err(crate::meta::Ex::trap(t)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::Elab;
    use crate::env::{Env, Store};
    use crate::info::Info;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lean_fallback_finds_and_decodes_fun_ind_info() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let f = rt.find_str("Lean.Meta.funIndInfoExt").expect("funIndInfoExt");
                let ext_ref = rt.call_values(f, Vec::new()).unwrap().persist();
                // Construct a non-engine Lean environment so `env::map_decl_ext_find` hits `Lookup::Lean` (`Ok(None)`),
                // then insert a `FunIndInfo` entry into `funIndInfoExt` via Lean's `MapDeclarationExtension.insert`
                // and verify `fun_ind_info_lean_fallback` + `decode_fun_ind_info` round-trips both present and absent entries.
                let mk_empty = rt.find_str("Lean.mkEmptyEnvironment").expect("mkEmptyEnvironment");
                let out = rt.call_ir_values(mk_empty, vec![Value::Scalar(0), Value::Scalar(0)]).unwrap();
                let lean_env = out.borrow().field(0).to_owned();
                let fun_name = Obj::<lean::Name>::of_str("FunIndFallbackTest.f");
                let induct_name = Obj::<lean::Name>::of_str("FunIndFallbackTest.f.induct");
                let absent = Obj::<lean::Name>::of_str("FunIndFallbackTest.absent");
                assert!(
                    env::map_decl_ext_find(rt, ext_ref, env::Env::of(lean_env.borrow()).unwrap(), induct_name.borrow().erase())
                        .unwrap()
                        .is_none(),
                    "non-engine env must take the Lookup::Lean fallback"
                );
                let fb_absent = fun_ind_info_lean_fallback(rt, ext_ref, lean_env.clone(), absent)
                    .unwrap()
                    .expect("find?._redArg present");
                assert!(decode_fun_ind_info(rt, fb_absent.borrow()).unwrap().is_none());

                let mask = Obj::array([Obj::scalar(1), Obj::scalar(0)].into_iter());
                let params = Obj::array([Obj::scalar(0), Obj::scalar(1), Obj::scalar(2)].into_iter());
                let info_obj = Obj::ctor(0, [fun_name.erase(), induct_name.clone().erase(), mask, params], 0);
                let insert_fn = rt.find_str("Lean.MapDeclarationExtension.insert._redArg").expect("MapDeclarationExtension.insert._redArg");
                let lean_env = rt.call_ir_values(insert_fn, vec![
                    Value::Obj(ext_ref.to_owned()),
                    Value::Obj(lean_env),
                    Value::Obj(induct_name.clone().erase()),
                    Value::Obj(info_obj),
                    Value::Scalar(0),
                ]).unwrap();
                assert!(
                    env::map_decl_ext_find(rt, ext_ref, env::Env::of(lean_env.borrow()).unwrap(), induct_name.borrow().erase())
                        .unwrap()
                        .is_none(),
                    "populated non-engine env must still take the Lookup::Lean fallback"
                );
                let fb_hit = fun_ind_info_lean_fallback(rt, ext_ref, lean_env, induct_name)
                    .unwrap()
                    .expect("find?._redArg present");
                let decoded = decode_fun_ind_info(rt, fb_hit.borrow()).unwrap().expect("decoded FunIndInfo");
                let names = &rt.elab().m.st_ref().names;
                assert_eq!(names.display(decoded.fun_name), "FunIndFallbackTest.f");
                assert_eq!(names.display(decoded.induct_name), "FunIndFallbackTest.f.induct");
                assert_eq!(decoded.level_mask, vec![true, false]);
                assert_eq!(decoded.params, vec!["dropped", "param", "target"]);
            });
        }).unwrap().join().unwrap();
    }
}
