//! `Lean.CompactedRegion`: Lean's `library/module.cpp` compacted-region primitives, over [`crate::region`].
//!
//! A `CompactedRegion` is { filePath, root; size, baseAddr, bufferOffset : USize; isMemoryMapped : Bool }: the file it
//! was read from, its root object, the size of its mapping, the address its pointers assume and the root's offset from
//! the mapping's start. A `Compactor` is an external object of kind [`K_COMPACTOR`] owning a [`Compactor`].
#![forbid(unsafe_code)]
use super::io::{ok, unit, user_fail};
use crate::obj::*;
use crate::region::{CompactedMapping, Compactor, Region};
use crate::containers::{External, ExternalKind};
use crate::typed::Erased;
use crate::view::Opt;
use std::cell::RefCell;

pub const K_COMPACTOR: usize = 205;
const ALIGN: usize = 1 << 16;


/// The regions of an `Array CompactedRegion`, as dependencies.
fn regions(a: Ref) -> Vec<Region> {
    (0..a.array_size()).map(|i| CompactedMapping::of_object(a.array_get(i)).dependency()).collect()
}

/// A `Compactor` object's value: the image it writes, part by part.
pub(crate) struct CompactorObj(RefCell<Compactor>);
impl ExternalKind for CompactorObj {
    const KIND: usize = K_COMPACTOR;
}

crate::prim! {
    /// `CompactedRegion.save (fname key data : @&) (depRegions : @&) (prev : Option Compactor) (allowClosures)`: the
    /// next part of `prev`'s image, or the first of a new one at the address `key`'s hash gives; closures only with
    /// `allowClosures`.
    pub(crate) fn save(rt, _t: Erased, fname: Ref, key: Ref, data: Ref, deps: Ref, prev: Obj<Opt<Any>>, allow_closures: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (resolved_path, _) = rt.io.resolve_path(std::path::Path::new(fname.str()));
        let path = resolved_path.display().to_string();
        let compactor: Obj<External<CompactorObj>> = match prev.borrow().get() {
            None => {
                let key = key.downcast::<crate::views::Name>().map_err(crate::interp::Trap)?;
                let base = ((crate::name::hash(key) as usize) % 0x7f00_0000_0000) & !(ALIGN - 1);
                Obj::<External<CompactorObj>>::new(CompactorObj(RefCell::new(Compactor::new(base, regions(deps)))))
            }
            Some(c) => c.external::<CompactorObj>().ok_or_else(|| crate::interp::Trap("a compactor".into()))?.to_owned(),
        };
        drop(prev);
        let mut c = compactor.borrow().get().0.borrow_mut();
        // A closure is written with its function's name, which the reading process resolves (`read`).
        let names: Vec<Ref<'static>> = if allow_closures != 0 { rt.fns.iter().map(|f| f.raw_name()).collect() } else { Vec::new() };
        let mut name_of = |f: usize| names[f];
        let closures: Option<&mut dyn FnMut(usize) -> Ref<'static>> = if allow_closures != 0 { Some(&mut name_of) } else { None };
        let r = c.save(&resolved_path, data, &mut |o| H::ext_value(rt, o).map_err(|crate::interp::Trap(t)| t), closures);
        drop(c);
        match r {
            Ok(_) => ok(compactor.erase()),
            Err(e) => user_fail(&format!("failed to write '{path}': {e}")),
        }
    }
}
crate::prim! {
    /// `CompactedRegion.read (fname depRegions : @&)`: the file's root object and its region.
    pub(crate) fn read(rt, _t: Erased, fname: Ref, deps: Ref, _w: Erased) -> Obj {
        let (resolved_path, _) = rt.io.resolve_path(std::path::Path::new(fname.str()));
        let path = resolved_path.display().to_string();
        // Each closure names its function: it calls this process's function of that name, registered under a copy of
        // the name when new (the region can be freed).
        let r = match CompactedMapping::read(&resolved_path, &regions(deps), |name| rt.fun_of_name_in_region(name) as usize) {
            Ok(r) => r,
            Err(e) => return user_fail(&format!("failed to read '{path}': {e}")),
        };
        let (size, base, offset) = r.layout();
        let mut region = Obj::ctor(0, [fname.to_owned(), r.root().to_owned()], 25);
        region.set_scalar_field(2, 0, size);
        region.set_scalar_field(2, 8, base);
        region.set_scalar_field(2, 16, offset);
        region.set_scalar_field(2, 24, 1u8);
        ok(Obj::ctor(0, [r.root().to_owned(), region], 0))
    }
}
crate::prim! {
    /// `CompactedRegion.free (region)`: the region's mapping goes; nothing may point into it.
    pub(crate) fn free(rt, region: Obj, _w: Erased) -> Obj {
        CompactedMapping::of_object(region.borrow()).free(region.borrow());
        drop(region);
        unit()
    }
}
