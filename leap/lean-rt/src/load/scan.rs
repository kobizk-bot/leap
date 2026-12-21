//! The imported IR declarations of a load whose function directory the cache misses, read in parallel into the rows
//! of the directory they make, then numbered in one pass as [`Rt::add_ir_decl_checked`] numbers them: without a
//! [`crate::interp::Fun`] or a name table entry each.
#![forbid(unsafe_code)]
use super::directory::{Location, Regions, encode_binding, encode_flat_row};
use crate::images::{Images, Module};
use crate::interp::{Host, Kind, Registry, Rt};
use crate::obj::Ref;
use crate::region::Error;
use crate::views::{IrDeclView, Name};
use rustc_hash::{FxBuildHasher, FxHashSet};
use std::hash::BuildHasher;

/// A declaration as read: its name's hash (as [`super::FunctionIndex`] hashes it), the locations of its name and of
/// itself, where its packed signature starts in its module's, whether it is an `extern` one, and its function's kind
/// and host flag should it be the name's first declaration.
struct Decl<H: Host> {
    hash: u64,
    name: Location,
    decl: Location,
    sig: u32,
    ext: bool,
    kind: Kind<H>,
    host: bool,
}

/// A module's declarations as read, and their packed signatures one after the other.
struct Scan<H: Host> {
    decls: Vec<Decl<H>>,
    sigs: Vec<u8>,
}

fn scan_module<H: Host>(regions: &Regions, registry: &Registry<'_, H>, m: &Module) -> Result<Scan<H>, Error> {
    let mut out = Scan { decls: Vec::new(), sigs: Vec::new() };
    let Some(ds) = Images::ir_decls(m) else { return Ok(out) };
    out.decls.reserve(ds.len());
    for d in ds.iter() {
        let (name, ext) = match d.view() {
            IrDeclView::Fdecl(x) => (x.f(), false),
            IrDeclView::Extern(x) => (x.f(), true),
        };
        let (Some(name_loc), Some(decl_loc)) = (regions.locate(name.addr()), regions.locate(d.addr())) else {
            return Err(Error::Format("imported IR function outside its compacted images".into()));
        };
        let sig = u32::try_from(out.sigs.len()).expect("packed signatures below 4 GiB");
        crate::ir::pack_signature(d, &mut out.sigs);
        // As `add_ir_decl_checked`: runtime primitives apply to externs; host replacements to both kinds.
        let (mut kind, host) = registry.kind(name);
        if !host && !ext { kind = Kind::Ir; }
        out.decls.push(Decl { hash: FxBuildHasher.hash_one(crate::name::hash(name)), name: name_loc, decl: decl_loc, sig, ext, kind, host });
    }
    Ok(out)
}

/// Read the declarations of `modules`, each module's apart, on as many threads as the machine has.
fn scan<H: Host>(im: &Images, registry: &Registry<'_, H>, modules: &[Module]) -> Result<Vec<Scan<H>>, Error> {
    let workers = std::thread::available_parallelism().map_or(1, usize::from).clamp(1, 16).min(modules.len().max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut scans: Vec<Option<Result<Scan<H>, Error>>> = (0..modules.len()).map(|_| None).collect();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let regions = Regions::new(im);
                    let mut done = Vec::new();
                    loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(m) = modules.get(i) else { break };
                        done.push((i, scan_module(&regions, registry, m)));
                    }
                    done
                })
            })
            .collect();
        for w in workers {
            for (i, scan) in w.join().expect("an IR scan thread") {
                scans[i] = Some(scan);
            }
        }
    });
    scans.into_iter().map(|s| s.expect("every module scanned")).collect()
}

/// The functions the imported declarations add after those of the restored prefix, in ID order: their rows (bindings
/// as [`Rt::add_ir_decl_checked`] leaves them), name hashes and packed signatures, the registered ones with their
/// kind and whether the host replaces them, and the `@[export]` implementation each new `extern` takes from the
/// prefix's symbols, in declaration order.
pub(super) struct Scanned<H: Host> {
    pub(super) rows: Vec<u8>,
    pub(super) hashes: Vec<u64>,
    pub(super) signatures: Vec<u8>,
    pub(super) registered: Vec<(u32, Kind<H>, bool)>,
    pub(super) exports: Vec<(u32, u32)>,
}

/// Number the declarations of modules `start_mod..` of `im` after `rt`'s functions (a restored prefix's, or none):
/// those of the modules `first` marks first, then the others', each in module and declaration order, a name's first
/// declaration its function. Record each module pair a repeated name links in `dup_collisions`, and the typed
/// primitives whose signatures disagree with their declarations in `rt`'s signature errors.
pub(super) fn link<H: Host>(
    rt: &mut Rt<H>, im: &Images, first: &[bool], start_mod: usize, sig_base: usize, regions: &Regions,
    dup_collisions: &mut FxHashSet<(u32, u32)>,
) -> Result<Scanned<H>, Error> {
    let scans = scan(im, &rt.registry(), &im.modules()[start_mod..])?;
    let total: usize = scans.iter().map(|s| s.decls.len()).sum();
    let start_fn = rt.fns.len();
    let mut out = Scanned {
        rows: Vec::with_capacity(total * super::directory::FLAT_ROW_BYTES),
        hashes: Vec::with_capacity(total),
        signatures: Vec::new(),
        registered: Vec::new(),
        exports: Vec::new(),
    };
    // The new functions' names and the locations of their declarations, by ID after `start_fn`, and the IDs by name.
    let mut names: Vec<Ref<'static, Name>> = Vec::with_capacity(total);
    let mut decls: Vec<Location> = Vec::with_capacity(total);
    let mut by_name: hashbrown::HashTable<u32> = hashbrown::HashTable::with_capacity(total);
    let marked = |i: usize| first.get(i).copied().unwrap_or(false);
    for pass in [true, false] {
        for (k, s) in scans.iter().enumerate() {
            let i = start_mod + k;
            if marked(i) != pass { continue; }
            for (j, d) in s.decls.iter().enumerate() {
                let name = regions.object(d.name).and_then(|n| n.downcast::<Name>().ok())
                    .ok_or_else(|| Error::Format("imported IR function name is not a name".into()))?;
                let first_mod = if let Some(id) = rt.find_hashed(d.hash, |c| crate::name::eq(name, c)) {
                    Some(rt.fns.quick_decl_addr(id as usize).and_then(|a| regions.locate(a)).and_then(Location::module))
                } else {
                    by_name.find(d.hash, |&k| crate::name::eq(names[k as usize], name)).map(|&k| decls[k as usize].module())
                };
                if let Some(first_mod) = first_mod {
                    if let Some(first_mod) = first_mod && first_mod != i as u32 {
                        dup_collisions.insert((first_mod.min(i as u32), first_mod.max(i as u32)));
                    }
                    continue;
                }
                let id = u32::try_from(start_fn + names.len()).expect("IR function count");
                let (kind, host) = (d.kind.clone(), d.host);
                let sig_end = s.decls.get(j + 1).map_or(s.sigs.len(), |n| n.sig as usize);
                let sig = &s.sigs[d.sig as usize..sig_end];
                if let Kind::PrimTyped(b) = &kind
                    && let Err(e) = b.1.check_packed(sig)
                {
                    rt.signature_errors.push(format!("primitive {}: {e}", name.to_string()));
                }
                if d.ext && !rt.export_symbols.is_empty()
                    && let Some(imp) = crate::ir::packed_extern_symbols(sig).find_map(|sym| rt.export_symbols.get(sym).copied())
                {
                    out.exports.push((id, imp));
                }
                let (binding, is_registered) = encode_binding(&kind);
                let offset = u32::try_from(sig_base + out.signatures.len()).expect("packed signatures below 4 GiB");
                encode_flat_row(&mut out.rows, d.name, d.decl, binding, offset);
                out.signatures.extend_from_slice(sig);
                if is_registered {
                    out.registered.push((id, kind, host));
                }
                let hashes = &out.hashes;
                by_name.insert_unique(d.hash, names.len() as u32, |&k| hashes[k as usize]);
                out.hashes.push(d.hash);
                names.push(name);
                decls.push(d.decl);
            }
        }
    }
    Ok(out)
}
