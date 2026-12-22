//! The images of an import closure: each module's `.ir` (with `.ir.sig`) and, on demand, its `.olean`
//! parts, found on a search path laid out as Lean's `LEAN_PATH` (`A/B/C.ir` for module `A.B.C`).
use crate::name::{Comp, NameKey, NameMap, NameRef, NameSet, name_components};
use crate::obj::*;
use crate::region::{self, Region, module_data};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::sync::atomic::{AtomicUsize, Ordering};
use rustc_hash::FxHashMap;

pub struct Module {
    pub name: Ref<'static, crate::views::Name>,
    pub ir: Region,
    pub ir_sig: Option<Region>,
    /// `.olean`, `.olean.server`, `.olean.private`, once loaded.
    olean: OnceLock<[Region; 3]>,
    /// Cold compiler/LSP `.olean` parts (`Section::ColdEntries`), when separated from `olean`.
    cold: Option<Cold>,
    pub path: PathBuf,
    /// For a module whose `.olean` parts are provided and whose IR is the search path's, the image built with that IR:
    /// its private `.olean` part (or, outside the module system, the IR's own `.olean`), once loaded.
    ir_olean: OnceLock<Region>,
    ir_provided: bool,
    /// Whether `ir` is an actual separate `.ir` / artifact IR part (true for provided artifact IR or a search-path
    /// `.ir` file; false when the search path fell back to `.olean`, e.g. non-module or `writeIR := false`).
    pub has_ir_part: bool,
}

/// A module's cold `.olean` parts: mapped, or mapped on first use ([`DeferredCold`]).
struct Cold {
    parts: OnceLock<[Region; 3]>,
    deferred: Option<DeferredCold>,
}

/// Cold `.olean` parts whose bytes are not mapped at import (a partial artifact lacks them until it is completed): not
/// in the images' entry directory, an extension's entries of them read on first use ([`Images::cold_entries`]).
pub struct DeferredCold {
    /// The parts' fingerprint, which the startup caches key on: another than that of the parts mapped.
    pub fingerprint: [u8; 32],
    /// Whether the parts may hold entries of an extension of this name.
    pub holds: fn(&str) -> bool,
    /// The extensions the parts hold entries of, when known: those of no other extension are absent.
    pub exts: Option<Vec<String>>,
    /// Map the parts, called once, on the thread that first reads them: each a `ModuleData` root.
    pub map: Box<dyn Fn() -> [Region; 3] + Send + Sync>,
}

// SAFETY: names are made persistent at import, region mappings live for the process, and
// the mutable fields publish each module's mapped parts once.
unsafe impl Send for Module {}
unsafe impl Sync for Module {}

impl Module {
    pub fn mapped_olean(&self) -> Option<[Region; 3]> { self.olean.get().copied() }
    pub fn mapped_cold_olean(&self) -> Option<[Region; 3]> { self.cold.as_ref().and_then(|c| c.parts.get().copied()) }

    /// The cold parts' fingerprint, mapped or not.
    pub fn cold_fingerprint(&self) -> Option<[u8; 32]> {
        let cold = self.cold.as_ref()?;
        Some(cold.deferred.as_ref().map_or_else(|| cold.parts.get().expect("mapped cold parts")[2].fingerprint, |d| d.fingerprint))
    }

    /// The cold parts the entry directory scans: those mapped at import.
    fn scanned_cold(&self) -> Option<[Region; 3]> {
        self.cold.as_ref().filter(|c| c.deferred.is_none()).and_then(|c| c.parts.get().copied())
    }

    /// Whether the module's cold parts are deferred and may hold entries of extension `ext`.
    fn defers(&self, ext: &str) -> bool {
        self.cold.as_ref().and_then(|c| c.deferred.as_ref()).is_some_and(|d| d.may_hold(ext))
    }

    /// Whether the module's cold parts are deferred and known to hold no entries of extension `ext`.
    fn lacks(&self, ext: &str) -> bool {
        self.cold.as_ref().and_then(|c| c.deferred.as_ref()).is_some_and(|d| !d.may_hold(ext))
    }
}

impl DeferredCold {
    fn may_hold(&self, ext: &str) -> bool {
        (self.holds)(ext) && self.exts.as_ref().is_none_or(|exts| exts.iter().any(|e| e == ext))
    }
}

/// A module's image made from elsewhere than its `.olean` and `.ir` on the search path (an artifact of our own build):
/// its `.olean` parts, and its IR unless the module's `.ir` on the search path is to be loaded as its IR. A root is a
/// `ModuleData`; the IR's imports are the module's.
pub struct Provided {
    pub ir: Option<Region>,
    pub olean: [Region; 3],
    pub cold_olean: Option<ProvidedCold>,
    pub path: PathBuf,
}

/// A provided module's cold `.olean` parts.
pub enum ProvidedCold {
    Mapped([Region; 3]),
    Deferred(DeferredCold),
}

/// Nonempty directory rows are kept in module order. `None` denotes a missing entry.
pub type ImageEntries = FxHashMap<Arc<str>, Vec<(usize, [Option<Persistent>; 2])>>;

/// Packed record byte length for one lazy extension entry location (`module: u32, private: u8, part: u8, offset: u64`).
pub const LAZY_LOCATION_LEN: usize = 4 + 1 + 1 + 8;

struct LazyExt {
    offset: usize,
    count: usize,
    resolved: OnceLock<Result<Vec<(usize, [Option<Persistent>; 2])>, String>>,
}

struct LazyDirectory {
    raw: Arc<[u8]>,
    entries: FxHashMap<Arc<str>, LazyExt>,
}

struct Directory(ImageEntries);

struct MappedImages {
    modules: Vec<Module>,
    generation: AtomicUsize,
    mapping: Mutex<()>,
    entries: OnceLock<Directory>,
    lazy_entries: OnceLock<LazyDirectory>,
    indexing: Mutex<()>,
    ir_entries: OnceLock<Directory>,
    lazy_ir_entries: OnceLock<LazyDirectory>,
    ir_indexing: Mutex<()>,
}

#[derive(Clone)]
pub struct Images {
    search: Arc<[PathBuf]>,
    mapped: Arc<MappedImages>,
    pub registration_cache: Option<(PathBuf, blake3::Hash)>,
    /// Startup cache roots (`~/.cache/leap/startup` and any prebuilt `<toolchain>/startup`) searched for
    /// exact or longest-prefix `ir-functions.bin` caches.
    pub startup_search_dirs: Vec<PathBuf>,
    /// Running prefix keys matching `image_index`'s `startup_cache` directory names for `modules[..=i]`,
    /// enabling O(1) prefix-cache lookup without reading unrelated cache directories.
    pub startup_prefix_keys: Vec<blake3::Hash>,
    /// Salt (`LEAP_IMAGE_CACHE_ID`) for lazily computing [`Self::startup_prefix_keys`] on `ir-functions.bin`
    /// miss when an exact `olean-entries.bin` hit skipped eager prefix-key hashing.
    pub startup_prefix_key_salt: Option<&'static str>,
}

fn rel_path(n: Ref<'_, crate::views::Name>) -> PathBuf {
    let mut p = PathBuf::new();
    for c in name_components(n) {
        match c {
            Comp::Str(s) => p.push(s),
            Comp::Num(k) => p.push(k.to_string()),
        }
    }
    p
}

impl Images {
    pub fn new(search: Vec<PathBuf>) -> Self {
        Images {
            search: search.into(),
            mapped: Arc::new(MappedImages {
                modules: Vec::new(), generation: AtomicUsize::new(1), mapping: Mutex::new(()),
                entries: OnceLock::new(), lazy_entries: OnceLock::new(), indexing: Mutex::new(()),
                ir_entries: OnceLock::new(), lazy_ir_entries: OnceLock::new(), ir_indexing: Mutex::new(()),
            }),
            registration_cache: None,
            startup_search_dirs: Vec::new(),
            startup_prefix_keys: Vec::new(),
            startup_prefix_key_salt: None,
        }
    }

    /// Compute running prefix keys matching `image_index`'s `startup_cache` directory names for `modules[..=i]`.
    pub fn compute_startup_prefix_keys(&self, salt: &str) -> Vec<blake3::Hash> {
        let mut h = blake3::Hasher::new();
        h.update(salt.as_bytes());
        let mut pkeys = Vec::with_capacity(self.modules().len());
        let mut name_buf = Vec::with_capacity(64);
        for (i, m) in self.modules().iter().enumerate() {
            let Some(parts) = m.mapped_olean() else {
                return Vec::new();
            };
            crate::name::write_to_buf(self.module_name(i), &mut name_buf);
            h.update(&(name_buf.len() as u64).to_le_bytes());
            h.update(&name_buf);
            h.update(&m.ir.fingerprint);
            h.update(&parts[2].fingerprint);
            h.update(&m.cold_fingerprint().unwrap_or([0; 32]));
            pkeys.push(h.finalize());
        }
        pkeys
    }

    #[cfg(test)]
    pub(crate) fn from_test_modules(specs: &[(&str, [u8; 32], [u8; 32])]) -> Self {
        let dummy = |fp: [u8; 32]| Region {
            base: 0,
            begin: 0,
            root: std::ptr::null_mut(),
            size: 0,
            map_begin: 0,
            map_len: 0,
            fingerprint: fp,
        };
        let specs: Vec<_> = specs.iter().map(|&(name, ir_fp, olean2_fp)| (name, dummy(ir_fp), olean2_fp)).collect();
        Self::from_test_ir_regions(&specs)
    }

    #[cfg(test)]
    pub(crate) fn from_test_ir_regions(specs: &[(&str, Region, [u8; 32])]) -> Self {
        let dummy = |fp: [u8; 32]| Region {
            base: 0,
            begin: 0,
            root: std::ptr::null_mut(),
            size: 0,
            map_begin: 0,
            map_len: 0,
            fingerprint: fp,
        };
        let modules = specs
            .iter()
            .map(|&(name, ir, olean2_fp)| {
                let olean = OnceLock::new();
                let _ = olean.set([dummy([0; 32]), dummy([0; 32]), dummy(olean2_fp)]);
                Module {
                    name: Obj::<crate::views::Name>::of_str(name).persist(),
                    ir,
                    ir_sig: None,
                    olean,
                    cold: None,
                    path: PathBuf::new(),
                    ir_olean: OnceLock::new(),
                    ir_provided: false,
                    has_ir_part: ir.fingerprint != [0; 32],
                }
            })
            .collect();
        Images {
            search: Arc::from([]),
            mapped: Arc::new(MappedImages {
                modules,
                generation: AtomicUsize::new(1),
                mapping: Mutex::new(()),
                entries: OnceLock::new(),
                lazy_entries: OnceLock::new(),
                indexing: Mutex::new(()),
                ir_entries: OnceLock::new(),
                lazy_ir_entries: OnceLock::new(),
                ir_indexing: Mutex::new(()),
            }),
            registration_cache: None,
            startup_search_dirs: Vec::new(),
            startup_prefix_keys: Vec::new(),
            startup_prefix_key_salt: None,
        }
    }

    pub fn modules(&self) -> &[Module] { &self.mapped.modules }
    /// The name of module `i`, an object of its image.
    pub fn module_name(&self, i: usize) -> Ref<'static, crate::views::Name> {
        self.mapped.modules[i].name
    }

    /// Changes when another immutable object region is mapped.
    pub fn generation(&self) -> usize { self.mapped.generation.load(Ordering::Acquire) }

    /// Append the active image ranges and return their generation.
    pub fn mapped_ranges(&self, ranges: &mut Vec<(usize, usize)>) -> usize {
        let _mapping = self.mapped.mapping.lock().unwrap();
        ranges.extend(self.modules().iter().flat_map(|module| {
            std::iter::once(module.ir).chain(module.ir_sig).chain(module.mapped_olean().into_iter().flatten())
                .chain(module.mapped_cold_olean().into_iter().flatten())
                .chain(module.ir_olean.get().copied())
        }).filter(|region| region.size > 0).map(|region| {
            // Page-aligned mappings (`StartupPack`, `RegionArena`, and standalone `mmap`s) own their
            // trailing partial page exclusively; rounding `end` to the page boundary lets contiguous
            // packed sections coalesce into one interval in `ImageRanges`.
            let raw_end = region.begin.saturating_add(region.size);
            let end = if region.begin != 0 && region.begin & 4095 == 0 {
                raw_end.checked_next_multiple_of(4096).unwrap_or(raw_end)
            } else {
                raw_end
            };
            (region.begin, end)
        }));
        self.generation()
    }

    /// The images of modules `roots` and their imports, a module `provided` gives taken from it. The images keep the
    /// roots' names, which therefore live for the process.
    pub fn imported(search: Vec<PathBuf>, roots: &[Ref<'static, crate::views::Name>], provided: &mut dyn FnMut(&str) -> Option<Provided>) -> Result<Self, region::Error> {
        let mut name_buf = String::new();
        Self::imported_by_name(search, roots, &mut |n| {
            crate::name::write_to_str(n, &mut name_buf);
            provided(&name_buf)
        })
    }

    /// Like [`Images::imported`], passing each module's persistent [`crate::views::Name`] directly to `provided` so
    /// callers with an interned address-to-name table avoid converting every module name back to text.
    pub fn imported_by_name(
        search: Vec<PathBuf>,
        roots: &[Ref<'static, crate::views::Name>],
        provided: &mut dyn FnMut(Ref<'static, crate::views::Name>) -> Option<Provided>,
    ) -> Result<Self, region::Error> {
        let mut images = Self::new(search);
        let modules = images.read_imports(roots, provided)?;
        let mapped = Arc::get_mut(&mut images.mapped).expect("unpublished images");
        *mapped.generation.get_mut() += modules.len();
        mapped.modules = modules;
        Ok(images)
    }

    fn decode_lazy_entry_rows(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
    ) -> Result<Vec<(usize, [Option<Persistent>; 2])>, String> {
        let byte_len = count
            .checked_mul(LAZY_LOCATION_LEN)
            .ok_or_else(|| "extension entry table length overflow".to_string())?;
        let end = offset
            .checked_add(byte_len)
            .ok_or_else(|| "extension entry table offset overflow".to_string())?;
        let slice = raw
            .get(offset..end)
            .ok_or_else(|| "extension entry table out of bounds".to_string())?;
        let mut rows: Vec<(usize, [Option<Persistent>; 2])> = Vec::with_capacity(count);
        for rec in slice.chunks_exact(LAZY_LOCATION_LEN) {
            let module = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
            let private = match rec[4] {
                0 => 0usize,
                1 => 1usize,
                other => return Err(format!("invalid extension entry visibility flag {other}")),
            };
            let part = rec[5];
            let loc_offset = u64::from_le_bytes([rec[6], rec[7], rec[8], rec[9], rec[10], rec[11], rec[12], rec[13]]);
            if module >= self.modules().len() {
                return Err(format!("extension entry module index {module} out of bounds"));
            }
            let parts = self.olean(module).map_err(|e| e.to_string())?;
            let cold = self.modules()[module].mapped_cold_olean();
            let reg = if part < 3 {
                parts.get(part as usize)
            } else {
                cold.as_ref().and_then(|c| c.get((part - 3) as usize))
            }
            .ok_or_else(|| format!("extension entry part {part} missing for module {module}"))?;
            let array = Self::entry_at(reg, loc_offset)
                .ok_or_else(|| format!("extension entry offset {loc_offset} outside region for module {module}"))?;
            if rows.last().is_some_and(|r| r.0 > module) {
                return Err("extension entries not in module order".to_string());
            }
            if rows.last().is_none_or(|r| r.0 != module) {
                rows.push((module, [None; 2]));
            }
            let slot = &mut rows.last_mut().unwrap().1[private];
            if slot.is_some() {
                return Err(format!("duplicate extension entry for module {module}"));
            }
            *slot = Some(array);
        }
        Ok(rows)
    }

    fn decode_lazy_ir_rows(
        &self,
        raw: &[u8],
        offset: usize,
        count: usize,
    ) -> Result<Vec<(usize, [Option<Persistent>; 2])>, String> {
        let byte_len = count
            .checked_mul(LAZY_LOCATION_LEN)
            .ok_or_else(|| "IR extension entry table length overflow".to_string())?;
        let end = offset
            .checked_add(byte_len)
            .ok_or_else(|| "IR extension entry table offset overflow".to_string())?;
        let slice = raw
            .get(offset..end)
            .ok_or_else(|| "IR extension entry table out of bounds".to_string())?;
        let mut rows: Vec<(usize, [Option<Persistent>; 2])> = Vec::with_capacity(count);
        for rec in slice.chunks_exact(LAZY_LOCATION_LEN) {
            let module = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
            if rec[4] > 1 {
                return Err(format!("invalid IR extension entry visibility flag {}", rec[4]));
            }
            let part = rec[5];
            let loc_offset = u64::from_le_bytes([rec[6], rec[7], rec[8], rec[9], rec[10], rec[11], rec[12], rec[13]]);
            let m = self
                .modules()
                .get(module)
                .ok_or_else(|| format!("IR extension entry module index {module} out of bounds"))?;
            let reg = match part {
                0 => Some(&m.ir),
                1 => m.ir_sig.as_ref(),
                _ => None,
            }
            .ok_or_else(|| format!("IR extension entry part {part} missing for module {module}"))?;
            let array = Self::entry_at(reg, loc_offset)
                .ok_or_else(|| format!("IR extension entry offset {loc_offset} outside region for module {module}"))?;
            if rows.last().is_some_and(|r| r.0 >= module) {
                return Err("IR extension entries not strictly in module order".to_string());
            }
            rows.push((module, [Some(array), None]));
        }
        Ok(rows)
    }

    fn lazy_extension_rows(&self, ext: &str) -> Option<Result<&[(usize, [Option<Persistent>; 2])], region::Error>> {
        let lazy = self.mapped.lazy_entries.get()?;
        let Some(slot) = lazy.entries.get(ext) else {
            return Some(Ok(&[]));
        };
        let res = slot
            .resolved
            .get_or_init(|| self.decode_lazy_entry_rows(&lazy.raw, slot.offset, slot.count));
        Some(match res {
            Ok(rows) => Ok(rows.as_slice()),
            Err(msg) => Err(region::Error::Format(msg.clone())),
        })
    }

    fn lazy_ir_extension_rows(&self, ext: &str) -> Option<Result<&[(usize, [Option<Persistent>; 2])], region::Error>> {
        let lazy = self.mapped.lazy_ir_entries.get()?;
        let Some(slot) = lazy.entries.get(ext) else {
            return Some(Ok(&[]));
        };
        let res = slot
            .resolved
            .get_or_init(|| self.decode_lazy_ir_rows(&lazy.raw, slot.offset, slot.count));
        Some(match res {
            Ok(rows) => Ok(rows.as_slice()),
            Err(msg) => Err(region::Error::Format(msg.clone())),
        })
    }

    /// The first array of each extension in each public and private image, in import order.
    pub fn entry_directory(&self) -> Result<&ImageEntries, region::Error> {
        let images = &self.mapped;
        if let Some(directory) = images.entries.get() { return Ok(&directory.0); }
        let _indexing = images.indexing.lock().unwrap();
        if let Some(directory) = images.entries.get() { return Ok(&directory.0); }
        let directory = if let Some(lazy) = images.lazy_entries.get() {
            let mut out = ImageEntries::with_capacity_and_hasher(lazy.entries.len(), Default::default());
            for (name, slot) in &lazy.entries {
                let res = slot
                    .resolved
                    .get_or_init(|| self.decode_lazy_entry_rows(&lazy.raw, slot.offset, slot.count));
                let rows = res.as_ref().map_err(|e| region::Error::Format(e.clone()))?;
                out.insert(Arc::clone(name), rows.clone());
            }
            out
        } else {
            self.scan_entries_range(0..self.modules().len())?
        };
        Ok(&images.entries.get_or_init(|| Directory(directory)).0)
    }

    fn collect_root_entries(
        root: Ref<'static>,
        module: usize,
        side: usize,
        names: &mut NameMap<Arc<str>>,
        directory: &mut ImageEntries,
    ) {
        let entries = root.field(module_data::ENTRIES);
        for k in 0..entries.array_size() {
            let pair = entries.array_get(k);
            let name = pair.field(0).downcast::<crate::views::Name>().expect("extension name");
            let text = match names.get(&NameRef(name)) {
                Some(text) => text,
                None => names.entry(NameKey::of(name)).or_insert_with(|| Arc::from(crate::name::to_string(name))),
            };
            let rows = directory.entry(Arc::clone(text)).or_default();
            if rows.last().is_none_or(|r| r.0 != module) {
                rows.push((module, [None; 2]));
            }
            let slot = &mut rows.last_mut().unwrap().1[side];
            if slot.is_none() {
                // SAFETY: `pair.field(1)` belongs to the permanent mapped image `root`.
                *slot = Some(unsafe { Persistent::image_ref(pair.field(1)) });
            }
        }
    }

    /// Scan `ModuleData.entries` for modules in `range` only (used when extending a prefix startup cache
    /// without touching pages of earlier modules).
    pub fn scan_entries_range(&self, range: std::ops::Range<usize>) -> Result<ImageEntries, region::Error> {
        let mut directory = ImageEntries::default();
        let mut names = NameMap::default();
        for i in range {
            for parts in [Some(self.olean(i)?), self.modules()[i].scanned_cold()].into_iter().flatten() {
                for (side, part) in [0, 2].into_iter().enumerate() {
                    Self::collect_root_entries(parts[part].root(), i, side, &mut names, &mut directory);
                }
            }
        }
        Ok(directory)
    }

    /// Scan `ModuleData.entries` of `Section::Ir` / `.ir` roots for modules in `range` only.
    pub fn scan_ir_entries_range(&self, range: std::ops::Range<usize>) -> Result<ImageEntries, region::Error> {
        let mut directory = ImageEntries::default();
        let mut names = NameMap::default();
        for i in range {
            Self::collect_root_entries(self.modules()[i].ir.root(), i, 0, &mut names, &mut directory);
        }
        Ok(directory)
    }

    /// The first array of each extension in each module's IR image (`m.ir.root`), in import order.
    pub fn ir_entry_directory(&self) -> Result<&ImageEntries, region::Error> {
        let images = &self.mapped;
        if let Some(directory) = images.ir_entries.get() { return Ok(&directory.0); }
        let _indexing = images.ir_indexing.lock().unwrap();
        if let Some(directory) = images.ir_entries.get() { return Ok(&directory.0); }
        let directory = if let Some(lazy) = images.lazy_ir_entries.get() {
            let mut out = ImageEntries::with_capacity_and_hasher(lazy.entries.len(), Default::default());
            for (name, slot) in &lazy.entries {
                let res = slot
                    .resolved
                    .get_or_init(|| self.decode_lazy_ir_rows(&lazy.raw, slot.offset, slot.count));
                let rows = res.as_ref().map_err(|e| region::Error::Format(e.clone()))?;
                out.insert(Arc::clone(name), rows.clone());
            }
            out
        } else {
            self.scan_ir_entries_range(0..self.modules().len())?
        };
        Ok(&images.ir_entries.get_or_init(|| Directory(directory)).0)
    }

    /// Whether any module's IR image has entries for extension `ext`, without decoding other extensions.
    pub fn has_ir_extension(&self, ext: &str) -> Result<bool, region::Error> {
        if let Some(lazy) = self.mapped.lazy_ir_entries.get() {
            return Ok(lazy.entries.contains_key(ext));
        }
        Ok(self.ir_entry_directory()?.contains_key(ext))
    }

    /// Names of all extensions present in the images' `.olean` entry directory, without decoding their rows.
    pub fn extension_names(&self) -> Result<Vec<Arc<str>>, region::Error> {
        if let Some(lazy) = self.mapped.lazy_entries.get() {
            return Ok(lazy.entries.keys().cloned().collect());
        }
        Ok(self.entry_directory()?.keys().cloned().collect())
    }

    /// The entries of extension `ext` in module `module`'s IR image (`m.ir.root`), if any, without
    /// faulting IR pages for extensions not present in that module's IR section.
    pub fn ir_extension_entry(&self, ext: &str, module: usize) -> Result<Option<Persistent>, region::Error> {
        let rows: &[(usize, [Option<Persistent>; 2])] = match self.lazy_ir_extension_rows(ext) {
            Some(res) => res?,
            None => self.ir_entry_directory()?.get(ext).map_or(&[][..], Vec::as_slice),
        };
        Ok(rows.binary_search_by_key(&module, |&(m, _)| m).ok().and_then(|idx| rows[idx].1[0]))
    }

    /// The modules whose deferred cold parts may hold entries of extension `ext`, which the entry directory leaves out
    /// ([`Images::cold_entries`]).
    pub fn deferred_cold(&self, ext: &str) -> Vec<usize> {
        self.modules().iter().enumerate().filter(|(_, m)| m.defers(ext)).map(|(i, _)| i).collect()
    }

    /// Module `i`'s cold parts, mapped now if deferred.
    pub fn cold_olean(&self, i: usize) -> Option<[Region; 3]> {
        let cold = self.modules()[i].cold.as_ref()?;
        if let Some(parts) = cold.parts.get() { return Some(*parts); }
        let _mapping = self.mapped.mapping.lock().unwrap();
        if let Some(parts) = cold.parts.get() { return Some(*parts); }
        let parts = (cold.deferred.as_ref().expect("unmapped cold parts are deferred").map)();
        self.mapped.generation.fetch_add(1, Ordering::Relaxed);
        cold.parts.set(parts).expect("the first mapping of a module's cold parts");
        Some(parts)
    }

    /// Module `i`'s cold parts that may hold entries of extension `ext`, mapped now if deferred: none when it has none,
    /// or when its deferred parts are known to hold none of `ext`, whose entries in the module are then its `.olean`
    /// parts', none.
    pub fn cold_olean_for(&self, i: usize, ext: &str) -> Option<[Region; 3]> {
        if self.modules()[i].lacks(ext) { return None; }
        self.cold_olean(i)
    }

    /// The exported and private entries of extension `ext` in module `i`'s cold parts, mapped now if deferred.
    pub fn cold_entries(&self, i: usize, ext: &str) -> [Option<Persistent>; 2] {
        let Some(parts) = self.cold_olean(i) else { return [None; 2] };
        let mut directory = ImageEntries::default();
        let mut names = NameMap::default();
        for (side, part) in [0, 2].into_iter().enumerate() {
            Self::collect_root_entries(parts[part].root(), i, side, &mut names, &mut directory);
        }
        directory.get(ext).and_then(|rows| rows.first()).map_or([None; 2], |&(_, arrays)| arrays)
    }

    /// The entries of extension `ext` of each module whose image has them: its exported and private entries arrays.
    pub fn extension_entries(&self, ext: &str) -> Result<impl ExactSizeIterator<Item = (usize, [Option<Persistent>; 2])> + '_, region::Error> {
        let rows: &[(usize, [Option<Persistent>; 2])] = match self.lazy_extension_rows(ext) {
            Some(res) => res?,
            None => self.entry_directory()?.get(ext).map_or(&[][..], Vec::as_slice),
        };
        Ok(rows.iter().copied())
    }

    /// [`Images::extension_entries`] as arrays of `T`, each checked to hold `T`s ([`Ref::check_shape`]): each
    /// module's exported and private entries, when it has them.
    pub fn extension_entries_as<T: crate::verified::Shape>(&self, ext: &str) -> Result<Vec<(usize, [Option<Ref<'_, crate::view::Array<T>>>; 2])>, region::Error> {
        self.extension_entries(ext)?.map(|(i, [public, private])| {
            let same = matches!((public, private), (Some(a), Some(b)) if a.get().same(b.get()));
            let pub_checked = public
                .map(|a| a.get().check_shape::<crate::view::Array<T>>().map_err(region::Error::Format))
                .transpose()?;
            let priv_checked = if same {
                pub_checked
            } else {
                private
                    .map(|a| a.get().check_shape::<crate::view::Array<T>>().map_err(region::Error::Format))
                    .transpose()?
            };
            Ok((i, [pub_checked, priv_checked]))
        }).collect()
    }

    /// The entries of extension `ext` in each module's image built with the IR the runtime loads, in module order:
    /// its private `.olean` part, but for a module whose `.olean` parts are provided and whose IR is the search path's,
    /// that IR's own image. The loader reads its initializers and exports from them, so that their names are the
    /// loaded IR's, while elaboration reads the provided parts.
    pub fn ir_extension_entries(&self, ext: &str) -> Result<Vec<(usize, Ref<'static>)>, region::Error> {
        self.ir_extension_entries_range(ext, 0..self.modules().len())
    }

    /// Like [`Images::ir_extension_entries`], restricted to modules in `range`.
    pub fn ir_extension_entries_range(&self, ext: &str, range: std::ops::Range<usize>) -> Result<Vec<(usize, Ref<'static>)>, region::Error> {
        if (self.mapped.entries.get().is_some() || self.mapped.lazy_entries.get().is_some())
            && self.modules()[range.clone()].iter().all(|m| m.ir_provided)
        {
            let rows: &[(usize, [Option<Persistent>; 2])] = match self.lazy_extension_rows(ext) {
                Some(res) => res?,
                None => self.mapped.entries.get().unwrap().0.get(ext).map_or(&[][..], Vec::as_slice),
            };
            let mut out = Vec::new();
            for &(i, [_, private]) in rows {
                if range.contains(&i) && let Some(private) = private {
                    out.push((i, private.get()));
                }
            }
            let deferred: Vec<usize> = range.filter(|&i| self.modules()[i].defers(ext)).collect();
            if !deferred.is_empty() {
                out.extend(deferred.into_iter().filter_map(|i| Some((i, self.cold_entries(i, ext))).and_then(|(i, [_, p])| Some((i, p?.get())))));
                out.sort_by_key(|&(i, _)| i);
            }
            return Ok(out);
        }
        let mut out = Vec::new();
        for i in range {
            let module = &self.modules()[i];
            let root = if module.ir_provided {
                self.olean(i)?[2].root()
            } else if module.ir_sig.is_none() {
                module.ir.root()
            } else {
                if module.ir_olean.get().is_none() {
                    let _mapping = self.mapped.mapping.lock().unwrap();
                    if module.ir_olean.get().is_none() {
                        let image = module_parts(&module.path)?[2];
                        self.mapped.generation.fetch_add(1, Ordering::Relaxed);
                        module.ir_olean.set(image).expect("the first IR image mapping of a module");
                    }
                }
                module.ir_olean.get().expect("loaded above").root()
            };
            let found = Self::entries(root, ext).or_else(|| {
                if !module.ir_provided { return None; }
                let cold = if module.defers(ext) { self.cold_olean(i) } else { module.mapped_cold_olean() };
                cold.and_then(|cold| Self::entries(cold[2].root(), ext))
            });
            if let Some(es) = found {
                out.push((i, es));
            }
        }
        Ok(out)
    }

    /// The entries arrays of `entries`, an image's `(Name × Array EnvExtensionEntry)` pairs, by extension name.
    pub fn index_entries<'a>(entries: Ref<'a>) -> FxHashMap<String, Ref<'a>> {
        let mut index = FxHashMap::default();
        for pair in (0..entries.array_size()).map(|i| entries.array_get(i)) {
            let name = pair.field(0).downcast::<crate::views::Name>().expect("extension name");
            index.entry(crate::name::to_string(name)).or_insert_with(|| pair.field(1));
        }
        index
    }

    /// Resolve a cached byte offset inside a mapped region `r` into a [`Persistent`] image entry.
    pub fn entry_at(r: &Region, offset: u64) -> Option<Persistent> {
        let offset = usize::try_from(offset).ok()?;
        // The first object follows the region header and root word. An array includes its two size words.
        r.persistent_at(offset, 24)
    }

    /// Install persistent entry arrays into the image directory before sharing images across threads.
    pub fn set_entry_directory(&mut self, entries: ImageEntries, ir_entries: ImageEntries) {
        let images = Arc::get_mut(&mut self.mapped).expect("setting the directory before sharing images");
        images.entries = OnceLock::from(Directory(entries));
        images.ir_entries = OnceLock::from(Directory(ir_entries));
    }

    /// Install a verified lazy entry directory (`LOEI0002`) so individual extensions are resolved on first query.
    pub fn set_lazy_entry_directory(
        &mut self,
        raw: Arc<[u8]>,
        entries: FxHashMap<Arc<str>, (usize, usize)>,
        ir_entries: FxHashMap<Arc<str>, (usize, usize)>,
    ) {
        let images = Arc::get_mut(&mut self.mapped).expect("setting the lazy directory before sharing images");
        let to_lazy = |toc: FxHashMap<Arc<str>, (usize, usize)>, raw: Arc<[u8]>| LazyDirectory {
            raw,
            entries: toc
                .into_iter()
                .map(|(name, (offset, count))| (name, LazyExt { offset, count, resolved: OnceLock::new() }))
                .collect(),
        };
        images.lazy_entries = OnceLock::from(to_lazy(entries, Arc::clone(&raw)));
        images.lazy_ir_entries = OnceLock::from(to_lazy(ir_entries, raw));
    }

    /// The path of module `n` without extension: where its `.olean` is.
    fn locate(&self, n: Ref<'_, crate::views::Name>) -> Option<PathBuf> {
        let rel = rel_path(n);
        let mut candidate = PathBuf::new();
        for dir in self.search.iter() {
            candidate.clear();
            candidate.push(dir);
            candidate.push(&rel);
            candidate.set_extension("olean");
            if candidate.exists() {
                return Some(dir.join(&rel));
            }
        }
        None
    }

    fn locate_text(&self, n: &str) -> Option<PathBuf> {
        self.locate(Obj::<crate::views::Name>::of_str(n).borrow())
    }

    /// Load the IR of `roots` and everything they import, in import order (dependencies first), a module `provided`
    /// gives taken from it.
    fn read_imports(&self, roots: &[Ref<'static, crate::views::Name>], provided: &mut dyn FnMut(Ref<'static, crate::views::Name>) -> Option<Provided>) -> Result<Vec<Module>, region::Error> {
        let mut modules = Vec::new();
        let mut seen = NameSet::default();
        // Every root and mapped/interned import name is an immutable process-lifetime object, so remembering
        // already-seen `Name` addresses skips `NameKey` hashing and `Name` shape downcasts on repeated edges.
        let mut seen_addrs: rustc_hash::FxHashSet<usize> = Default::default();
        // Depth-first, post-order, with an explicit stack: (module, its image, next import index).
        type Image = (Region, Option<Region>, PathBuf, bool, Option<([Region; 3], Option<ProvidedCold>, bool)>);
        let mut stack: Vec<(Ref<'static, crate::views::Name>, Option<Image>, usize)> = roots.iter().rev().map(|&r| (r, None, 0)).collect();
        while let Some((n, img, next)) = stack.pop() {
            let (ir, ir_sig, path, has_ir_part, olean) = match img {
                Some(x) => x,
                None => {
                    if !seen.insert(NameKey::of(n)) {
                        seen_addrs.insert(n.addr());
                        continue;
                    }
                    seen_addrs.insert(n.addr());
                    let given = provided(n);
                    let (ir, ir_sig, path, has_ir_part) = match given.as_ref().and_then(|p| p.ir.map(|ir| (ir, p.path.clone()))) {
                        Some((ir, path)) => (ir, None, path, true),
                        None => {
                            let Some(path) = self.locate(n) else {
                                return Err(region::Error::Format(format!("module {} not found", crate::name::to_string(n))));
                            };
                            // A module of the module system has its IR in `.ir`; others in their only `.olean`.
                            let ir_path = path.with_extension("ir");
                            if ir_path.exists() {
                                let sig = region::read(&path.with_extension("ir.sig"), &[])?;
                                (region::read(&ir_path, &[sig])?, Some(sig), path, true)
                            } else {
                                (region::read(&path.with_extension("olean"), &[])?, None, path, false)
                            }
                        }
                    };
                    (ir, ir_sig, path, has_ir_part, given.map(|p| (p.olean, p.cold_olean, p.ir.is_some())))
                }
            };
            let imports = ir.root().field(module_data::IMPORTS);
            let next_import = (next..imports.array_size()).find_map(|i| {
                let raw = imports.array_get(i).field(0);
                let addr = raw.addr();
                // Already-seen import names in admitted images skip `NameKey` hashing and `Name` shape downcasts.
                if seen_addrs.contains(&addr) {
                    return None;
                }
                if seen.contains(&crate::name::AnyNameRef(raw)) {
                    seen_addrs.insert(addr);
                    return None;
                }
                let m = raw.downcast::<crate::views::Name>().expect("import module name");
                Some((i + 1, m))
            });
            if let Some((next, m)) = next_import {
                stack.push((n, Some((ir, ir_sig, path, has_ir_part, olean)), next));
                stack.push((m, None, 0));
            } else {
                let n = n.lasting();
                let ir_provided = olean.as_ref().is_none_or(|(_, _, provided)| *provided);
                let (olean, cold) = match olean {
                    Some((parts, cold, _)) => (OnceLock::from(parts), cold.map(|cold| match cold {
                        ProvidedCold::Mapped(parts) => Cold { parts: OnceLock::from(parts), deferred: None },
                        ProvidedCold::Deferred(d) => Cold { parts: OnceLock::new(), deferred: Some(d) },
                    })),
                    None => (OnceLock::new(), None),
                };
                modules.push(Module { name: n, ir, ir_sig, olean, cold, path, ir_olean: OnceLock::new(), ir_provided, has_ir_part });
            }
        }
        Ok(modules)
    }

    /// The entries of extension `ext` in module `m`'s image root (`ModuleData.entries`).
    pub fn entries<'a>(root: Ref<'a>, ext: &str) -> Option<Ref<'a>> {
        let es = root.field(module_data::ENTRIES);
        (0..es.array_size()).map(|i| es.array_get(i))
            .find(|p| p.field(0).downcast::<crate::views::Name>().is_ok_and(|n| crate::name::to_string(n) == ext))
            .map(|p| p.field(1))
    }

    /// Module `m`'s IR declarations (`Lean.IR.declMapExt`'s entries), which its mapped image holds.
    pub fn ir_decls(m: &Module) -> Option<Ref<'static, crate::view::Array<crate::views::IrDecl>>> {
        // SAFETY: an IR image's `declMapExt` entries are its `Lean.IR.Decl`s, which live for the process.
        Self::entries(m.ir.root(), "Lean.IR.declMapExt").map(|e| e.downcast().expect("declMapExt entries"))
    }

    /// Map module `i`'s `.olean` parts (a module outside the module system has one, its IR image).
    pub fn olean(&self, i: usize) -> Result<[Region; 3], region::Error> {
        let module = &self.modules()[i];
        if let Some(parts) = module.mapped_olean() { return Ok(parts); }
        let _mapping = self.mapped.mapping.lock().unwrap();
        if let Some(parts) = module.mapped_olean() { return Ok(parts); }
        let parts = if module.ir_sig.is_some() { module_parts(&module.path)? } else { [module.ir; 3] };
        self.mapped.generation.fetch_add(1, Ordering::Relaxed);
        module.olean.set(parts).expect("the first mapping of a module");
        Ok(parts)
    }

    /// Map the `.ir` (with its `.ir.sig`) of module `n` on the search path, which need not be among the loaded modules;
    /// `None` when it has none there.
    pub fn find_ir(&self, n: &str) -> Result<Option<Region>, region::Error> {
        let Some(path) = self.locate_text(n) else { return Ok(None) };
        let ir_path = path.with_extension("ir");
        if !ir_path.exists() {
            return Ok(None);
        }
        let sig = region::read(&path.with_extension("ir.sig"), &[])?;
        region::read(&ir_path, &[sig]).map(Some)
    }

    /// Map the `.olean` parts of module `n` on the search path, which need not be among the loaded modules; `None`
    /// when it is not on the path.
    pub fn find_olean(&self, n: &str) -> Result<Option<[Region; 3]>, region::Error> {
        let Some(path) = self.locate_text(n) else { return Ok(None) };
        if path.with_extension("ir").exists() {
            return module_parts(&path).map(Some);
        }
        let r = region::read(&path.with_extension("olean"), &[])?;
        Ok(Some([r, r, r]))
    }
}

/// The parts of the module-system module at `path` (without extension): `.olean`, `.olean.server`, `.olean.private`.
fn module_parts(path: &std::path::Path) -> Result<[Region; 3], region::Error> {
    let a = region::read(&path.with_extension("olean"), &[])?;
    let b = region::read(&path.with_extension("olean.server"), &[a])?;
    let c = region::read(&path.with_extension("olean.private"), &[a, b])?;
    Ok([a, b, c])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imported_images_share_lazy_mappings_and_extension_index() {
        let dir = std::env::temp_dir().join(format!("leap-shared-images-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let extension = Obj::<crate::views::Name>::of_str("fixtureExt").erase();
        let value = Obj::array([Obj::scalar(42)].into_iter());
        let entries = Obj::array([Obj::ctor(0, [extension, value], 0)].into_iter());
        let root = Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1);
        for (i, ext) in ["ir.sig", "ir", "olean", "olean.server", "olean.private"].into_iter().enumerate() {
            let region = region::compact(root.borrow(), 0x5a76_0000_0000 + i * 4096, &mut |_| unreachable!()).unwrap();
            std::fs::write(dir.join(format!("Fixture.{ext}")), region.bytes).unwrap();
        }
        let module = Obj::<crate::views::Name>::of_str("Fixture").persist();
        let images = Images::imported(vec![dir.clone()], &[module], &mut |_| None).unwrap();
        let initial = images.generation();
        let read = |images: &Images| {
            let rows: Vec<_> = images.extension_entries("fixtureExt").unwrap().collect();
            let [Some(public), Some(private)] = rows[0].1.map(|a| a.map(|a| a.get().addr())) else { panic!("both entries arrays") };
            let typed = images.extension_entries_as::<Any>("fixtureExt").unwrap();
            let [Some(typed_public), Some(typed_private)] = typed[0].1 else { panic!("both entries arrays") };
            assert_eq!([typed_public.addr(), typed_private.addr()], [public, private]);
            assert_eq!([typed_public.get(0).unwrap().addr(), typed_private.get(0).unwrap().addr()], [bx(42) as usize; 2]);
            let mut ranges = Vec::new();
            let generation = images.mapped_ranges(&mut ranges);
            let directory = images.entry_directory().unwrap() as *const ImageEntries as usize;
            (directory, public, private, generation, ranges.len())
        };
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let other = images.clone();
            let ready = &ready;
            let worker = scope.spawn(move || {
                ready.wait();
                read(&other)
            });
            ready.wait();
            let result = read(&images);
            assert_eq!(worker.join().unwrap(), result);
            assert_eq!((result.3, result.4), (initial + 1, 5));
        });
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A provided module's deferred cold parts are mapped only for an extension they hold, by their known list where
    /// there is one: the entry table's rows (`deferred_cold`), and both ways IR entries are read, before the entry
    /// directory is built and over it.
    #[test]
    fn deferred_cold_parts_map_for_their_extensions_alone() {
        let dir = std::env::temp_dir().join(format!("leap-deferred-cold-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let data = |exts: &[(&str, u64)]| {
            let entries = Obj::array(exts.iter().map(|&(ext, v)| {
                Obj::ctor(0, [Obj::<crate::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v as usize)].into_iter())], 0)
            }).collect::<Vec<_>>().into_iter());
            Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1)
        };
        let file = |name: &str, base: usize, root: Obj| {
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            region::read(&path, &[]).unwrap()
        };
        let hot = file("hot", 0x5a77_0000_0000, data(&[("hotExt", 1)]));
        let ir = file("ir", 0x5a77_0001_0000, data(&[]));
        file("cold", 0x5a77_0002_0000, data(&[("coldExt", 2)]));
        let cold = dir.join("cold");
        let maps = std::sync::Arc::new([AtomicUsize::new(0), AtomicUsize::new(0)]);
        // Module A's cold parts hold coldExt, B's nothing.
        let provided = |m: usize, exts: Vec<String>| {
            let maps = maps.clone();
            Provided { ir: Some(ir), olean: [hot; 3], path: dir.join(format!("M{m}")), cold_olean: Some(ProvidedCold::Deferred(DeferredCold {
                fingerprint: [m as u8; 32], holds: |_| true, exts: Some(exts),
                map: Box::new({ let cold = cold.clone(); move || { maps[m].fetch_add(1, Ordering::Relaxed); [region::read(&cold, &[]).unwrap(); 3] } }),
            })) }
        };
        let (a, b) = (Obj::<crate::views::Name>::of_str("A").persist(), Obj::<crate::views::Name>::of_str("B").persist());
        let mut given = |n: &str| Some(if n == "A" { provided(0, vec!["coldExt".into()]) } else { provided(1, Vec::new()) });
        let images = Images::imported(vec![dir.clone()], &[a, b], &mut given).unwrap();
        let (ia, ib) = (images.modules().iter().position(|m| crate::name::to_string(m.name) == "A").unwrap(), 1 - images.modules().iter().position(|m| crate::name::to_string(m.name) == "A").unwrap());
        let mapped = || [maps[0].load(Ordering::Relaxed), maps[1].load(Ordering::Relaxed)];
        assert_eq!(images.deferred_cold("coldExt"), vec![ia]);
        assert!(images.deferred_cold("otherExt").is_empty() && images.deferred_cold("hotExt").is_empty());
        assert!(images.cold_olean_for(ib, "coldExt").is_none());
        assert_eq!(mapped(), [0, 0]);
        // IR entries before the directory, then over it: an extension no list names maps nothing.
        for pass in 0..2 {
            assert!(images.ir_extension_entries("otherExt").unwrap().is_empty());
            if pass == 0 { assert_eq!(mapped(), [0, 0]); }
            let rows = images.ir_extension_entries("coldExt").unwrap();
            assert_eq!(rows.iter().map(|&(i, _)| i).collect::<Vec<_>>(), vec![ia]);
            images.entry_directory().unwrap();
        }
        assert_eq!(mapped(), [1, 0]);
        assert!(images.cold_entries(ia, "coldExt")[1].is_some());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn lazy_entry_directory_resolves_only_queried_extensions_and_validates_on_access() {
        let dir = std::env::temp_dir().join(format!("leap-lazy-entries-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let data = |exts: &[(&str, u64)]| {
            let entries = Obj::array(exts.iter().map(|&(ext, v)| {
                Obj::ctor(0, [Obj::<crate::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v as usize)].into_iter())], 0)
            }).collect::<Vec<_>>().into_iter());
            Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 1)
        };
        let file = |name: &str, base: usize, root: Obj| {
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            region::read(&path, &[]).unwrap()
        };
        let ol = file("ol", 0x5a78_0000_0000, data(&[("goodExt", 7)]));
        let ir = file("ir", 0x5a78_0001_0000, data(&[("irExt", 9)]));
        let good_arr = Images::entries(ol.root(), "goodExt").unwrap();
        let ir_arr = Images::entries(ir.root(), "irExt").unwrap();
        let good_off = (good_arr.addr() - ol.begin) as u64;
        let ir_off = (ir_arr.addr() - ir.begin) as u64;

        let a = Obj::<crate::views::Name>::of_str("LazyMod").persist();
        let mut given = |_n: &str| Some(Provided {
            ir: Some(ir),
            olean: [ol; 3],
            cold_olean: None,
            path: dir.join("LazyMod"),
        });
        let mut images = Images::imported(vec![dir.clone()], &[a], &mut given).unwrap();

        let mut raw = Vec::new();
        let push_loc = |buf: &mut Vec<u8>, module: u32, private: u8, part: u8, offset: u64| {
            buf.extend_from_slice(&module.to_le_bytes());
            buf.push(private);
            buf.push(part);
            buf.extend_from_slice(&offset.to_le_bytes());
        };
        let good_pos = raw.len();
        push_loc(&mut raw, 0, 0, 0, good_off);
        push_loc(&mut raw, 0, 1, 2, good_off);
        let bad_pos = raw.len();
        push_loc(&mut raw, 0, 2, 0, good_off); // invalid private flag
        let ir_pos = raw.len();
        push_loc(&mut raw, 0, 0, 0, ir_off);

        let dir_toc = FxHashMap::from_iter([
            (Arc::from("goodExt"), (good_pos, 2)),
            (Arc::from("badExt"), (bad_pos, 1)),
        ]);
        let ir_toc = FxHashMap::from_iter([(Arc::from("irExt"), (ir_pos, 1))]);
        images.set_lazy_entry_directory(Arc::from(raw), dir_toc, ir_toc);

        // Querying metadata and valid extensions must succeed without decoding `badExt`.
        assert!(images.has_ir_extension("irExt").unwrap());
        assert!(!images.has_ir_extension("missingExt").unwrap());
        let mut names: Vec<String> = images.extension_names().unwrap().into_iter().map(|s| s.to_string()).collect();
        names.sort();
        assert_eq!(names, vec!["badExt", "goodExt"]);
        let rows: Vec<_> = images.extension_entries("goodExt").unwrap().collect();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].0, 0);
        assert_eq!(rows[0].1[0].unwrap().get().addr(), good_arr.addr());
        assert_eq!(rows[0].1[1].unwrap().get().addr(), good_arr.addr());
        assert_eq!(images.ir_extension_entry("irExt", 0).unwrap().unwrap().get().addr(), ir_arr.addr());
        assert!(images.ir_extension_entry("missingExt", 0).unwrap().is_none());
        let ir_priv = images.ir_extension_entries("goodExt").unwrap();
        assert_eq!(ir_priv.len(), 1);
        assert_eq!(ir_priv[0].1.addr(), good_arr.addr());

        // Querying the corrupted extension fails cleanly on lazy decode.
        assert!(images.extension_entries("badExt").is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn imported_by_name_deduplicates_diamond_imports_across_shared_and_distinct_names() {
        let dir = std::env::temp_dir().join(format!("leap-diamond-imports-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let empty = || Obj::array(std::iter::empty());
        let mk_import = |n: Ref<'static, crate::views::Name>| Obj::ctor(0, [n.to_owned().erase()], 3);
        let mk_region = |name: &str, base: usize, imps: &[Ref<'static, crate::views::Name>]| {
            let imports = Obj::array(imps.iter().map(|&n| mk_import(n)));
            let root = Obj::ctor(0, [imports, empty(), empty(), empty(), empty()], 1);
            let region = region::compact(root.borrow(), base, &mut |_| unreachable!()).unwrap();
            let path = dir.join(name);
            std::fs::write(&path, region.bytes).unwrap();
            region::read(&path, &[]).unwrap()
        };
        let a = Obj::<crate::views::Name>::of_str("A").persist();
        let b = Obj::<crate::views::Name>::of_str("B").persist();
        let c = Obj::<crate::views::Name>::of_str("C").persist();
        let d_shared = Obj::<crate::views::Name>::of_str("D").persist();
        let d_other = Obj::<crate::views::Name>::of_str("D").persist();
        assert_ne!(d_shared.addr(), d_other.addr());

        // C imports D via a distinct `Name` object, while B imports `d_shared` twice (covering both `seen_addrs` and `seen`).
        let reg_d = mk_region("D", 0x5a79_0000_0000, &[]);
        let reg_b = mk_region("B", 0x5a79_0001_0000, &[d_shared, d_shared]);
        let reg_c = mk_region("C", 0x5a79_0002_0000, &[d_other]);
        let reg_a = mk_region("A", 0x5a79_0003_0000, &[b, c]);

        let by_name = |name: &str| {
            let reg = match name {
                "A" => reg_a,
                "B" => reg_b,
                "C" => reg_c,
                "D" => reg_d,
                other => panic!("unexpected module {other}"),
            };
            Some(Provided { ir: Some(reg), olean: [reg; 3], cold_olean: None, path: dir.join(name) })
        };
        let im_str = Images::imported(vec![dir.clone()], &[a, a], &mut |s| by_name(s)).unwrap();
        let im_name = Images::imported_by_name(vec![dir.clone()], &[a, a], &mut |n| by_name(&crate::name::to_string(n))).unwrap();
        let order = |im: &Images| im.modules().iter().map(|m| crate::name::to_string(m.name)).collect::<Vec<_>>();
        assert_eq!(order(&im_str), vec!["D", "B", "C", "A"]);
        assert_eq!(order(&im_name), order(&im_str));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
