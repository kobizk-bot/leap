#![forbid(unsafe_code)]

use lean_native::{compile, emit, link, tools};
use lean_rt::interp::{Host, R, Rt};
use lean_rt::native::{Image, ModuleSource};
use lean_rt::obj::{Obj, Ref};
use lean_rt::view::{Array, Nat, Opt, Str};
use lean_rt::views::{IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrLitVal, IrParam, IrType, Name};
use leap_sys::process;
use std::io::{Read, Write};

struct TestHost;
impl Host for TestHost {
    fn can_hold_local_handles(&self) -> bool { false }
    fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
    fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
    fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
}

fn mk_decl_call(name: &str, callee: &str) -> Obj<IrDecl> {
    let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
    let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
    let arg = Obj::<IrArg>::var(Obj::<Nat>::small(0));
    let ys: Obj<Array<IrArg>> = Obj::array([arg.erase()].into_iter()).downcast().unwrap();
    let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
    let body = Obj::<IrFnBody>::vdecl(
        Obj::<Nat>::small(1),
        Obj::<IrType>::object(),
        e,
        Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
    );
    let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
    let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
    Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
}

fn mk_decl_str_lit(name: &str, text: &str) -> Obj<IrDecl> {
    let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
    let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
    let s = Obj::<Str>::string_of(text);
    let e = Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(s));
    let body = Obj::<IrFnBody>::vdecl(
        Obj::<Nat>::small(1),
        Obj::<IrType>::object(),
        e,
        Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
    );
    let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
    let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
    Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
}

/// Dedicated single-test binary so `fork()` runs with no sibling test threads.
/// Verifies that a forked child lazily initializing inherited native module tables exports
/// inherited slots cleanly to the parent, while filtering out libraries `dlopen`ed after `fork()`.
#[test]
fn fork_child_lazy_table_init_and_parent_slot_absorption() {
    let dir = std::env::temp_dir().join(format!("leap-lazy-native-fork-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("work")).unwrap();

    let decl_a = mk_decl_call("ForkA.entry", "ForkB.leaf");
    let decl_b = mk_decl_str_lit("ForkB.leaf", "fork-lazy-ok");
    let decl_unused = mk_decl_str_lit("ForkUnused.leaf", "unused");
    let decl_post = mk_decl_call("ForkPost.entry", "ForkB.leaf");
    let img_a = (decl_a.borrow().addr(), 64usize, [31u8; 32]);
    let img_b = (decl_b.borrow().addr(), 64usize, [32u8; 32]);
    let img_unused = (decl_unused.borrow().addr(), 64usize, [34u8; 32]);
    let img_post = (decl_post.borrow().addr(), 64usize, [33u8; 32]);

    let layout = emit::Layout {
        profile: false,
        indirect: Default::default(),
        exported: Default::default(),
    };
    let bin = tools();
    let build_so = |name: &str, mods: &[(&str, &str, (usize, usize, [u8; 32]), Ref<'_, IrDecl>)]| {
        let mut objects = Vec::new();
        let mut symbols = Vec::new();
        let mut all_prims = std::collections::BTreeSet::new();
        for &(mname, sym, (begin, size, hash), decl) in mods {
            let emitted = emit::emit_module(
                Obj::<Name>::of_str(mname).borrow(),
                &hash,
                emit::Source::Image(begin, size),
                &[decl],
                sym,
                &layout,
            );
            all_prims.extend(emitted.prims);
            let ll_path = dir.join("work").join(format!("{sym}.ll"));
            let obj_path = dir.join("work").join(format!("{sym}.o"));
            std::fs::write(&ll_path, emitted.ll).unwrap();
            compile(&bin, &ll_path, &obj_path, false).unwrap();
            objects.push(obj_path);
            symbols.push(sym.to_owned());
        }
        let prims: Vec<(String, String)> = all_prims.into_iter().collect();
        let lib = dir.join(name);
        link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();
        lib
    };
    let lib_inherited = build_so("inherited.so", &[
        ("ForkA", "leap_desc_fork_a", img_a, decl_a.borrow()),
        ("ForkB", "leap_desc_fork_b", img_b, decl_b.borrow()),
        ("ForkUnused", "leap_desc_fork_unused", img_unused, decl_unused.borrow()),
    ]);
    let lib_post = build_so("post.so", &[
        ("ForkPost", "leap_desc_fork_post", img_post, decl_post.borrow()),
    ]);

    let mut rt = Rt::new(TestHost);
    rt.add_ir_decl(decl_a.borrow());
    rt.add_ir_decl(decl_b.borrow());
    rt.add_ir_decl(decl_unused.borrow());
    rt.add_ir_decl(decl_post.borrow());
    rt.finish_imports();
    let mut src_inherited = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
        "ForkA" => Some(ModuleSource::Image(Image { hash: img_a.2, begin: img_a.0, size: img_a.1 })),
        "ForkB" => Some(ModuleSource::Image(Image { hash: img_b.2, begin: img_b.0, size: img_b.1 })),
        "ForkUnused" => Some(ModuleSource::Image(Image { hash: img_unused.2, begin: img_unused.0, size: img_unused.1 })),
        _ => None,
    };
    rt.load_native(&lib_inherited, &mut src_inherited).unwrap();
    assert_eq!(rt.initialized_native_tables(), 0, "parent starts with zero initialized tables before fork");

    let (mut rd, mut wr) = std::io::pipe().unwrap();
    if let Some((pid, _pidfd)) = process::fork_child_pidfd("testing lazy native fork slot absorption").unwrap() {
        drop(wr);
        let mut buf = Vec::new();
        rd.read_to_end(&mut buf).unwrap();
        let status = process::wait(pid).unwrap();
        assert_eq!(status, 0, "forked child exited with status {status:#x}");
        let (learned, learned_tables): (Vec<(usize, u32, u32)>, Vec<usize>) =
            bincode::deserialize(&buf).unwrap();
        assert_eq!(learned.len(), 1, "child must export only the inherited module slot, got {learned:?}");
        assert_eq!(
            learned_tables.len(),
            2,
            "child must export both inherited initialized tables (ForkA + ForkB) and exclude post-fork ForkPost, got {learned_tables:?}"
        );
        // Parent absorbs slots (ForkA) and tables (ForkB), initializing both before executing anything.
        assert_eq!(rt.initialized_native_tables(), 0);
        assert_eq!(rt.absorb_slots(&learned), 1);
        assert_eq!(rt.initialized_native_tables(), 1);
        assert_eq!(rt.absorb_tables(&learned_tables), 1);
        assert_eq!(rt.initialized_native_tables(), 2);
        let f_entry = rt.fun_id_of(Obj::<Name>::of_str("ForkA.entry").borrow());
        let res = rt.call_values(f_entry, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res.borrow().str(), "fork-lazy-ok");
        assert_eq!(rt.initialized_native_tables(), 2);

        // Exercise `save_resolved_slots` + `warm_native_tables` through a real loader-derived directory
        // over `Init.Prelude` (no artificial directory key).
        let libdir_out = std::process::Command::new("lean")
            .arg("--print-libdir")
            .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("lean-meta"))
            .output()
            .expect("running lean --print-libdir");
        assert!(libdir_out.status.success(), "lean --print-libdir failed");
        let libdir = std::path::PathBuf::from(String::from_utf8(libdir_out.stdout).unwrap().trim());
        let decl_real = mk_decl_call("WarmReal.pred", "Nat.pred");
        let decl_real_unused = mk_decl_str_lit("WarmUnused.leaf", "unused");
        let build_decl_so = |name: &str, mods: &[(&str, &str, Ref<'_, IrDecl>)]| {
            let mut objects = Vec::new();
            let mut symbols = Vec::new();
            let mut all_prims = std::collections::BTreeSet::new();
            for &(mname, sym, decl) in mods {
                let emitted = emit::emit_module(
                    Obj::<Name>::of_str(mname).borrow(),
                    &[0u8; 32],
                    emit::Source::Declarations,
                    &[decl],
                    sym,
                    &layout,
                );
                all_prims.extend(emitted.prims);
                let ll_path = dir.join("work").join(format!("{sym}.ll"));
                let obj_path = dir.join("work").join(format!("{sym}.o"));
                std::fs::write(&ll_path, emitted.ll).unwrap();
                compile(&bin, &ll_path, &obj_path, false).unwrap();
                objects.push(obj_path);
                symbols.push(sym.to_owned());
            }
            let prims: Vec<(String, String)> = all_prims.into_iter().collect();
            let lib = dir.join(name);
            link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();
            lib
        };
        let lib_real = build_decl_so("warm_real.so", &[
            ("WarmReal", "leap_desc_warm_real", decl_real.borrow()),
            ("WarmUnused", "leap_desc_warm_unused", decl_real_unused.borrow()),
        ]);
        let startup_cache = dir.join("startup").join("ir-functions.bin");
        std::fs::create_dir_all(startup_cache.parent().unwrap()).unwrap();
        let load_real_rt = || {
            let root = Obj::<Name>::of_str("Init.Prelude").persist();
            let mut im = lean_rt::images::Images::imported(vec![libdir.clone()], &[root], &mut |_| None).unwrap();
            let mut h = blake3::Hasher::new();
            for m in im.modules() {
                h.update(&m.ir.fingerprint);
            }
            im.registration_cache = Some((startup_cache.clone(), h.finalize()));
            let (mut rt_real, im) = lean_rt::load::load(TestHost, im, &[], |_| {}).unwrap();
            let slots_dir = dir.join("slots");
            rt_real.set_slots_cache(lean_rt::native::SlotsCache {
                read_dirs: vec![slots_dir.clone()],
                write_dir: Some(slots_dir),
            });
            rt_real.add_ir_decl(decl_real.borrow());
            rt_real.add_ir_decl(decl_real_unused.borrow());
            rt_real.load_native(&lib_real, &mut |_| Some(ModuleSource::Declarations)).unwrap();
            (rt_real, im)
        };
        let (mut rt_save, _im_save) = load_real_rt();
        assert!(startup_cache.exists(), "first load must publish ir-functions.bin so second load restores MappedRows");
        assert_eq!(rt_save.initialized_native_tables(), 0);
        let f_pred = rt_save.fun_id_of(Obj::<Name>::of_str("WarmReal.pred").borrow());
        let five = Obj::<Nat>::small(5).erase();
        let four = rt_save.call_values(f_pred, vec![lean_rt::typed::Value::Obj(five)]).unwrap();
        assert_eq!(four.borrow().downcast::<Nat>().unwrap().to_u64_wrapping(), 4);
        assert_eq!(rt_save.initialized_native_tables(), 1);
        rt_save.save_resolved_slots();

        let (mut rt_warm, _im_warm) = load_real_rt();
        assert_eq!(rt_warm.initialized_native_tables(), 0);
        assert_eq!(rt_warm.warm_native_tables(), 1, "only WarmReal has persisted resolved slots");
        assert_eq!(rt_warm.initialized_native_tables(), 1);
        let f_pred2 = rt_warm.fun_id_of(Obj::<Name>::of_str("WarmReal.pred").borrow());
        let six = Obj::<Nat>::small(6).erase();
        let five_res = rt_warm.call_values(f_pred2, vec![lean_rt::typed::Value::Obj(six)]).unwrap();
        assert_eq!(five_res.borrow().downcast::<Nat>().unwrap().to_u64_wrapping(), 5);
        assert_eq!(rt_warm.initialized_native_tables(), 1, "WarmUnused stays uninitialized");
        let _ = std::fs::remove_dir_all(&dir);
    } else {
        drop(rd);
        rt.begin_learning();
        let mut src_post = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ForkPost" => Some(ModuleSource::Image(Image { hash: img_post.2, begin: img_post.0, size: img_post.1 })),
            _ => None,
        };
        if rt.load_native(&lib_post, &mut src_post).is_err() {
            process::exit_now(10);
        }
        let f_a = rt.fun_id_of(Obj::<Name>::of_str("ForkA.entry").borrow());
        let f_post = rt.fun_id_of(Obj::<Name>::of_str("ForkPost.entry").borrow());
        let r1 = rt.call_values(f_a, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]);
        let r2 = rt.call_values(f_post, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]);
        if r1.ok().map(|v| v.borrow().str().to_owned()).as_deref() != Some("fork-lazy-ok")
            || r2.ok().map(|v| v.borrow().str().to_owned()).as_deref() != Some("fork-lazy-ok")
            || rt.initialized_native_tables() != 3
        {
            process::exit_now(11);
        }
        let payload = bincode::serialize(&(rt.learned_slots(), rt.learned_tables())).unwrap();
        if wr.write_all(&payload).is_err() {
            process::exit_now(12);
        }
        drop(wr);
        process::exit_now(0);
    }
}
