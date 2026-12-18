//! Observe typed calls and concrete MIR instances using the recorded release rustc.
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_hir;
mod allocations;
mod indirect;
use rustc_middle::mir::visit::Visitor;
extern crate rustc_hir_analysis;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_mir_build;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::mir::{CastKind, Rvalue, SourceScope, StatementKind, TerminatorKind};
use rustc_middle::mono::{CollectionMode, MonoItem};
use rustc_middle::thir::ExprKind;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, Instance, TyCtxt, TyKind};
use rustc_middle::util::Providers;
use std::collections::{HashMap, HashSet};
use std::io::{BufWriter, Write};

fn type_key<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> String {
    // The TypeId fingerprint is independent of the observing crate's local DefIds.
    format!("{:032x}|{ty:?}", tcx.type_id_hash(ty).as_u128())
}

// Recover the function-pointer type of a function or noncapturing closure in CTFE data.
fn address_signature<'tcx>(tcx: TyCtxt<'tcx>, item: MonoItem<'tcx>) -> String {
    let MonoItem::Fn(instance) = item else {
        return String::new();
    };
    let env = ty::TypingEnv::fully_monomorphized();
    let sig = match instance.def {
        ty::InstanceKind::Item(_) => match *instance.ty(tcx, env).kind() {
            ty::FnDef(def, args) => tcx.normalize_erasing_regions(
                env,
                tcx.fn_sig(def)
                    .instantiate(tcx, args.no_bound_vars().unwrap()),
            ),
            ty::Closure(_, args) if args.as_closure().upvar_tys().is_empty() => {
                tcx.signature_unclosure(args.as_closure().sig(), rustc_hir::Safety::Safe)
            }
            _ => return String::new(),
        },
        ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce { .. }) => {
            let ty::Closure(_, args) = *instance.args.type_at(0).kind() else {
                return String::new();
            };
            if !args.as_closure().upvar_tys().is_empty() {
                return String::new();
            }
            tcx.signature_unclosure(args.as_closure().sig(), rustc_hir::Safety::Safe)
        }
        _ => return String::new(),
    };
    type_key(tcx, ty::Ty::new_fn_ptr(tcx, sig))
}

struct Observer;
impl Callbacks for Observer {
    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        rustc_hir_analysis::check_crate(tcx);
        tcx.dcx().abort_if_errors();
        let path = std::env::var_os("LEAP_TYPED_EDGES").expect("typed output path");
        let mut output = BufWriter::new(std::fs::File::create(path).unwrap());
        let mode_path = std::env::var_os("LEAP_CALL_DETAILS").expect("call detail output path");
        let mut details = BufWriter::new(std::fs::File::create(mode_path).unwrap());
        let source = tcx.sess.source_map();
        let loc = |span| source.span_to_diagnostic_string(span);
        let mut providers = Providers::default();
        rustc_mir_build::provide(&mut providers);
        for owner in tcx.hir_body_owners() {
            let from = tcx.def_path_debug_str(owner.to_def_id());
            // Use the THIR provider directly, as rustc does for -Zunpretty=thir-flat.
            // Const evaluation may have consumed the copy cached by the query system.
            let (body, _) = (providers.queries.thir_body)(tcx, owner).expect("typed body");
            let body = body.steal();
            writeln!(
                output,
                "body\t{from}\t{}\t{}",
                body.exprs.len(),
                tcx.sess
                    .source_map()
                    .span_to_diagnostic_string(tcx.def_span(owner))
            )
            .unwrap();
            let mut called = HashSet::new();
            let path = tcx.def_path_str(owner.to_def_id());
            for expr in &body.exprs {
                if matches!(
                    path.as_str(),
                    "command" | "cli::dispatch" | "cli::lean_main"
                ) && let ExprKind::Match {
                    scrutinee, arms, ..
                } = &expr.kind
                {
                    for &arm in arms.iter() {
                        let arm = &body[arm];
                        writeln!(
                            details,
                            "arm\t{from}\t{}\t{}\t{}",
                            loc(body[*scrutinee].span),
                            loc(arm.pattern.span),
                            loc(body[arm.body].span)
                        )
                        .unwrap();
                    }
                }

                let (kind, target, span) = match &expr.kind {
                    ExprKind::Call {
                        ty,
                        fun,
                        fn_span,
                        args,
                        ..
                    } => {
                        if let TyKind::FnDef(def, _) = ty.kind() {
                            let callee = tcx.def_path_debug_str(*def);
                            if tcx.crate_name(def.krate).as_str() == "leap_kernel"
                                || tcx
                                    .def_path_str(*def)
                                    .starts_with("std::process::Command::")
                            {
                                for (i, arg) in args.iter().enumerate() {
                                    writeln!(
                                        details,
                                        "arg\t{from}\t{callee}\t{}\t{i}\t{}\t{:?}",
                                        loc(*fn_span),
                                        loc(body[*arg].span),
                                        body[*arg].ty
                                    )
                                    .unwrap();
                                }
                            }
                            let mut operand = *fun;
                            loop {
                                match body[operand].kind {
                                    ExprKind::Scope { value, .. } => operand = value,
                                    ExprKind::ValueExpr { source } => operand = source,
                                    _ => break,
                                }
                            }
                            if matches!(body[operand].kind, ExprKind::ZstLiteral { .. })
                                && matches!(body[operand].ty.kind(), TyKind::FnDef(other, _) if def == other)
                            {
                                called.insert(operand);
                            }
                            ("call", tcx.def_path_debug_str(*def), *fn_span)
                        } else {
                            ("indirect", String::new(), *fn_span)
                        }
                    }
                    ExprKind::Closure(closure) => (
                        "closure",
                        tcx.def_path_debug_str(closure.closure_id.to_def_id()),
                        expr.span,
                    ),
                    _ => continue,
                };
                writeln!(
                    output,
                    "{kind}\t{from}\t{target}\t{}",
                    tcx.sess.source_map().span_to_diagnostic_string(span)
                )
                .unwrap();
            }
            for (id, expr) in body.exprs.iter_enumerated() {
                if !called.contains(&id)
                    && matches!(expr.kind, ExprKind::ZstLiteral { .. })
                    && let TyKind::FnDef(def, _) = expr.ty.kind()
                {
                    writeln!(
                        output,
                        "function-value\t{from}\t{}\t{}",
                        tcx.def_path_debug_str(*def),
                        tcx.sess.source_map().span_to_diagnostic_string(expr.span)
                    )
                    .unwrap();
                }
            }
        }
        output.flush().unwrap();
        details.flush().unwrap();
        Compilation::Continue
    }
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let path = std::env::var("LEAP_MONO_EDGES").expect("inventory output");
        let mut out = BufWriter::new(std::fs::File::create(path).unwrap());
        let mut ids = HashMap::new();
        let mut item_id = |item: MonoItem<'tcx>| {
            let next = ids.len();
            *ids.entry(item).or_insert(next)
        };
        if let Some((def, _)) = tcx.entry_fn(()) {
            let item = MonoItem::Fn(Instance::mono(tcx, def));
            let entry = item_id(item);
            writeln!(
                out,
                "entry\t{entry}\t{entry}\t{}\t{}",
                span_text_global(tcx, def),
                address_signature(tcx, item)
            )
            .unwrap();
        }
        let cgus = tcx.collect_and_partition_mono_items(()).codegen_units;
        let env = ty::TypingEnv::fully_monomorphized();
        let mut visited = std::collections::HashSet::new();
        for cgu in cgus {
            for item in cgu.items().keys() {
                let parent = item_id(*item);
                let from = match *item {
                    MonoItem::Fn(inst) => inst,
                    MonoItem::Static(def) => {
                        for reference in allocations::static_targets(tcx, def) {
                            writeln!(
                                out,
                                "static-address\t{parent}\t{}\t{}\t{}",
                                item_id(reference),
                                span_text_global(tcx, def),
                                address_signature(tcx, reference)
                            )
                            .unwrap();
                        }
                        continue;
                    }
                    MonoItem::GlobalAsm(_) => {
                        writeln!(
                            out,
                            "global-asm\t{parent}\t-\t{}",
                            span_text_global(tcx, item.def_id())
                        )
                        .unwrap();
                        continue;
                    }
                };
                let mut id = |inst| item_id(MonoItem::Fn(inst));
                if !visited.insert(from) {
                    continue;
                }
                let body = tcx.instance_mir(from.def);
                let span_text = |span| tcx.sess.source_map().span_to_diagnostic_string(span);
                let instantiate = |v| {
                    from.instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        env,
                        ty::EarlyBinder::bind(tcx, v),
                    )
                };
                let owner = |scope: SourceScope| {
                    scope
                        .inlined_instance(&body.source_scopes)
                        .map(|inst| {
                            from.instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                env,
                                ty::EarlyBinder::bind(tcx, inst),
                            )
                        })
                        .unwrap_or(from)
                };
                for scope in &body.source_scopes {
                    if let Some((inst, span)) = scope.inlined {
                        let child = from.instantiate_mir_and_normalize_erasing_regions(
                            tcx,
                            env,
                            ty::EarlyBinder::bind(tcx, inst),
                        );
                        let caller = id(scope.parent_scope.map(owner).unwrap_or(from));
                        writeln!(out, "inline\t{caller}\t{}\t{}", id(child), span_text(span))
                            .unwrap();
                    }
                }
                let mut consts = allocations::Constants {
                    tcx,
                    instance: from,
                    body,
                    references: Vec::new(),
                };
                for (bb, block) in rustc_middle::mir::traversal::mono_reachable(body, tcx, from) {
                    consts.visit_basic_block_data(bb, block);
                    for stmt in &block.statements {
                        let StatementKind::Assign(assign) = &stmt.kind else {
                            continue;
                        };
                        let Rvalue::Cast(
                            CastKind::PointerCoercion(coercion, _),
                            operand,
                            destination,
                        ) = &assign.1
                        else {
                            continue;
                        };
                        let ty = instantiate(operand.ty(body, tcx));
                        let caller = id(owner(stmt.source_info.scope));
                        let destination = instantiate(*destination);
                        if matches!(coercion, PointerCoercion::Unsize) {
                            indirect::vtable_targets(
                                tcx,
                                stmt.source_info.span,
                                ty,
                                destination,
                                |slot, object, target| {
                                    let target_id = id(target);
                                    let method = tcx
                                        .opt_associated_item(target.def_id())
                                        .map(|m| m.trait_item_or_self().expect("trait method"))
                                        .unwrap_or(target.def_id());
                                    writeln!(
                                        out,
                                        "vtable\t{caller}\t{target_id}\t{}\t{slot}\t{}\t{}",
                                        span_text(stmt.source_info.span),
                                        tcx.def_path_debug_str(method),
                                        type_key(tcx, object)
                                    )
                                    .unwrap();
                                },
                            );
                            continue;
                        }
                        let target = match (coercion, *ty.kind()) {
                            (PointerCoercion::ReifyFnPointer(_), ty::FnDef(def, args)) => {
                                Instance::resolve_for_fn_ptr(
                                    tcx,
                                    env,
                                    def,
                                    args.no_bound_vars().unwrap(),
                                )
                                .expect("function address")
                            }
                            (PointerCoercion::ClosureFnPointer(_), ty::Closure(def, args)) => {
                                Instance::resolve_closure(tcx, def, args, ty::ClosureKind::FnOnce)
                            }
                            _ => continue,
                        };
                        writeln!(
                            out,
                            "address\t{caller}\t{}\t{}\t{}",
                            id(target),
                            span_text(stmt.source_info.span),
                            type_key(tcx, destination)
                        )
                        .unwrap();
                    }
                    let term = block.terminator();
                    let caller = id(owner(term.source_info.scope));
                    if let TerminatorKind::Drop { place, .. } = &term.kind {
                        let ty = instantiate(place.ty(body, tcx).ty);
                        let glue = Instance::resolve_drop_glue(tcx, ty);
                        writeln!(
                            out,
                            "drop\t{caller}\t{}\t{}",
                            id(glue),
                            span_text(term.source_info.span)
                        )
                        .unwrap();
                    }
                    let (TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. }) =
                        &term.kind
                    else {
                        continue;
                    };
                    let span = term.source_info.span;
                    let ty = instantiate(func.ty(body, tcx));
                    if let ty::FnDef(def, args) = *ty.kind() {
                        let inst = Instance::expect_resolve(
                            tcx,
                            env,
                            def,
                            args.no_bound_vars().unwrap(),
                            span,
                        );
                        if let ty::InstanceKind::Virtual(_, slot) = inst.def {
                            writeln!(
                                out,
                                "virtual\t{caller}\t{}\t{}\t{slot}\t{}",
                                id(inst),
                                span_text(span),
                                type_key(tcx, inst.args.type_at(0))
                            )
                            .unwrap();
                        } else {
                            writeln!(out, "call\t{caller}\t{}\t{}", id(inst), span_text(span))
                                .unwrap();
                        }
                    } else if let Some(constant) = func.constant()
                        && let value = from.instantiate_mir_and_normalize_erasing_regions(
                            tcx,
                            env,
                            ty::EarlyBinder::bind(tcx, constant.const_),
                        )
                        && let Some(rustc_middle::mir::interpret::Scalar::Ptr(p, _)) =
                            value.try_eval_scalar(tcx, env)
                        && let rustc_middle::mir::interpret::GlobalAlloc::Function { instance } =
                            tcx.global_alloc(p.provenance.alloc_id())
                    {
                        writeln!(
                            out,
                            "const-call\t{caller}\t{}\t{}",
                            id(instance),
                            span_text(span)
                        )
                        .unwrap();
                    } else {
                        writeln!(
                            out,
                            "indirect\t{caller}\t-\t{}\t{}",
                            span_text(span),
                            type_key(tcx, ty)
                        )
                        .unwrap();
                    }
                }
                for (scope, span, target) in consts.references {
                    let caller = item_id(MonoItem::Fn(owner(scope)));
                    writeln!(
                        out,
                        "const-address\t{caller}\t{}\t{}\t{}",
                        item_id(target),
                        span_text(span),
                        address_signature(tcx, target)
                    )
                    .unwrap();
                }
                let (used, _) = tcx
                    .items_of_instance((from, CollectionMode::UsedItems))
                    .unwrap();
                for usage in used {
                    writeln!(
                        out,
                        "use\t{parent}\t{}\t{}",
                        item_id(usage.node),
                        span_text(usage.span)
                    )
                    .unwrap();
                }
            }
        }
        for (item, n) in ids {
            let def = item.def_id();
            writeln!(
                out,
                "node\t{n}\t{}\t{}\t{}\t{item:?}",
                tcx.def_path_debug_str(def),
                tcx.def_path_str(def),
                span_text_global(tcx, def)
            )
            .unwrap();
        }
        out.flush().unwrap();
        Compilation::Stop
    }
}

fn span_text_global(tcx: TyCtxt<'_>, def: rustc_span::def_id::DefId) -> String {
    tcx.sess
        .source_map()
        .span_to_diagnostic_string(tcx.def_span(def))
}

fn main() {
    rustc_driver::run_compiler(&std::env::args().skip(1).collect::<Vec<_>>(), &mut Observer);
}
