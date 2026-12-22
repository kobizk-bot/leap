//! The environment as Lean code sees it: a Lean `Environment` whose header, diagnostics and flags are Lean
//! values and whose constant map and extension states are the engine's. Constants are looked up through the
//! engine (so the hidden target stays hidden from meta code) and become Lean `ConstantInfo`s; extension states
//! live in [`Exts`], versioned so that an environment Lean modifies keeps its own.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::handles::expr;
use super::syntax::native_name_ref;
use crate::core::Core;
use crate::meta::Resolved;
use crate::env::{Const, Hints, Kind};
use crate::modules::Exported;
use crate::name::Name;
use crate::record::RecordLayer;
use lean_rt::images::Images;
use lean_rt::interp::{Own, Prim, R, Rt, Trap, trap};
use lean_rt::typed::{Erased, Typed};
use lean_rt::name::{NameKey, NameMap, NameRef};
use lean_rt::obj::*;
use lean_rt::views as lean;
use crate::shared::Shared;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

/// One extension's image entries, in module order. Most modules contribute nothing. A block
/// stores the mask of contributing modules and the number of rows before the block.
struct ImageEntryTable {
    blocks: Vec<(u64, usize)>,
    present: Vec<usize>,
    rows: Vec<ImageEntryRow>,
    /// The images and the extension, which a deferred row reads its module's cold parts of.
    deferred: Option<(Images, String)>,
}

/// A module's exported and private entries of an extension: from the images' directory, or of the module's deferred
/// cold parts, read on first use (`lean_rt::images::Images::cold_entries`).
enum ImageEntryRow {
    Ready([Option<Persistent>; 2]),
    Deferred(std::sync::OnceLock<[Option<Persistent>; 2]>),
}

impl ImageEntryTable {
    fn new(entries: impl ExactSizeIterator<Item = (usize, [Option<Persistent>; 2])>) -> Self {
        Self::with_deferred(entries, Vec::new(), None)
    }

    /// The table of `entries` and of the modules `deferred`, whose cold parts in `images` may hold extension `ext`'s
    /// entries.
    fn with_deferred(entries: impl ExactSizeIterator<Item = (usize, [Option<Persistent>; 2])>, deferred: Vec<usize>, source: Option<(Images, String)>) -> Self {
        let mut rows: Vec<(usize, ImageEntryRow)> = entries.map(|(m, arrays)| (m, ImageEntryRow::Ready(arrays))).collect();
        if !deferred.is_empty() {
            rows.extend(deferred.into_iter().map(|m| (m, ImageEntryRow::Deferred(std::sync::OnceLock::new()))));
            rows.sort_by_key(|&(m, _)| m);
            assert!(rows.windows(2).all(|w| w[0].0 < w[1].0), "a module's extension entries both hot and cold");
        }
        let (present, rows): (Vec<_>, Vec<_>) = rows.into_iter().unzip();
        let mut blocks = vec![(0, 0); present.last().map_or(0, |m| m / 64 + 1)];
        for (i, &module) in present.iter().enumerate() {
            debug_assert!(i == 0 || present[i - 1] < module);
            let (mask, base) = &mut blocks[module / 64];
            if *mask == 0 { *base = i; }
            *mask |= 1u64 << (module % 64);
        }
        Self { blocks, present, rows, deferred: source }
    }

    #[inline]
    fn get(&self, module: usize, private: bool) -> Option<Persistent> {
        let &(mask, base) = self.blocks.get(module / 64)?;
        let bit = 1u64 << (module % 64);
        if mask & bit == 0 { return None; }
        let row = base + (mask & (bit - 1)).count_ones() as usize;
        let arrays = match &self.rows[row] {
            ImageEntryRow::Ready(arrays) => arrays,
            ImageEntryRow::Deferred(cell) => cell.get_or_init(|| {
                let (images, ext) = self.deferred.as_ref().expect("a deferred row's images");
                images.cold_entries(module, ext)
            }),
        };
        arrays[usize::from(private)]
    }

    /// Whether the module's part has a nonempty entry array.
    fn has_entries(&self, module: usize, private: bool) -> bool {
        self.get(module, private).is_some_and(|a| a.get().array_size() > 0)
    }

    /// The modules that have entries.
    fn present(&self) -> &[usize] {
        &self.present
    }
}

#[path = "env/realize.rs"]
pub(in crate::elab::lean_meta) mod realize;
pub(super) use realize::reader;
pub(super) use realize::{freeze_current, with_command_context, with_reader_context};

#[derive(Clone)]
pub(super) struct Checkpoint(realize::View);

pub(super) fn checkpoint(exts: &mut Exts) -> Checkpoint {
    Checkpoint(realize::View::capture(exts))
}

/// A branch whose delayed work needs both the native declarations and the
/// extension states of the original environment, even after a rollback.
#[derive(Clone)]
pub(super) struct FrozenEnvironment(Obj);

impl FrozenEnvironment {
    pub(super) fn capture<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Self> {
        let saved = retain_value(rt, env)?;
        Ok(Self(realize::freeze(rt, Env::of(saved.borrow())?, false)?))
    }

    pub(super) fn with<C: Core, T>(&self, rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Rt<H<C>>, Obj) -> R<T>) -> R<T> {
        realize::with_environment(rt, Env::of(self.0.borrow())?, |rt| f(rt, self.0.clone()))
    }
}

/// Whether the current extension view is the one `saved` captured, unchanged since.
pub(super) fn checkpoint_is_current(exts: &Exts, saved: &Checkpoint) -> bool {
    saved.0.is_current(exts)
}

pub(super) fn restore_checkpoint(exts: &mut Exts, saved: Option<&Checkpoint>) {
    let mut view = saved.map_or_else(realize::View::default, |s| s.0.clone());
    view.swap(exts);
}

/// Make `saved`'s extension states the current ones and keep the current ones in `saved`, the constants view staying
/// (`View::swap_extensions`): swapping again goes back.
pub(super) fn swap_checkpoint_extensions(exts: &mut Exts, saved: &mut Checkpoint) {
    saved.0.swap_extensions(exts);
}

/// Whether the current extension states are those `saved` captured, unchanged since.
pub(super) fn checkpoint_extensions_current(exts: &Exts, saved: &Checkpoint) -> bool {
    saved.0.extensions_current(exts)
}
mod async_consts;
pub(super) mod compiler;
mod epochs;
pub(super) mod lifetimes;
mod maps;
pub(super) use realize::{BOOTSTRAP_CONTEXT, K_MODULES, cell_context, check_global_constant, enter_cell_invocation, leave_cell_invocation, owned as retain_value, published as publish_value, retain_cell_value};

pub(super) use async_consts::{K_ASYNC_CONSTS, view_field as async_consts_field};

/// External objects standing for the parts of an environment the engine keeps.
pub const K_CONSTS: usize = 10;
pub const K_EXTS: usize = 11;
pub const K_OPAQUE: usize = 12;
/// The extension states of the imported modules' IR (`irBaseExts`).
pub const K_IR_EXTS: usize = 14;
/// The imported entries available to tooling through `Environment.serverBaseExts`.
const K_SERVER_EXTS: usize = 16;
/// External objects standing for `ConstMap.map₁ : ImportedConsts ConstantInfo`.
pub const K_IMPORTED_CONSTS: usize = 22;
/// External objects standing for `Lean.LookupCache`.
pub const K_LOOKUP_CACHE: usize = 23;

/// The immutable input to Lean's imported constant tree. A declaration-keyed map can retain
/// this projection after the environment it came from and its realization context have gone.
struct ImportedConstsHandle {
    module_data: State,
    materialized: std::cell::OnceCell<Obj<lean::ImportedConsts<lean::ConstantInfo>>>,
}

impl lean_rt::containers::ExternalKind for ImportedConstsHandle {
    const KIND: usize = K_IMPORTED_CONSTS;
}

struct LookupCacheTable {
    entries: std::cell::RefCell<FxHashMap<(usize, NameKey), Obj>>,
}

fn lookup_cache() -> Obj {
    Obj::<lean_rt::containers::External<LookupCacheTable>>::new(LookupCacheTable {
        entries: std::cell::RefCell::new(FxHashMap::default()),
    }).erase()
}

impl lean_rt::containers::ExternalKind for LookupCacheTable {
    const KIND: usize = K_LOOKUP_CACHE;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum OLeanLevel { Exported, Server, Private }

impl OLeanLevel {
    fn declaration(import_all: bool) -> Self {
        if import_all { Self::Private } else { Self::Exported }
    }
}

/// An interned module name shared by import views and layer edges.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct ModuleId(u32);

#[derive(Clone, Default)]
pub(super) struct ModuleNames {
    pub(super) ids: FxHashMap<std::sync::Arc<str>, ModuleId>,
    names: Vec<std::sync::Arc<str>>,
    images: Vec<Option<usize>>,
}

/// Interned persistent extension names for compact per-module entry tables (`Exts::module_entries`).
#[derive(Clone, Default)]
pub(super) struct ExtNames {
    ids: FxHashMap<Box<str>, u16>,
    names: Vec<Box<str>>,
}

impl ExtNames {
    fn intern(&mut self, name: &str) -> u16 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let id = u16::try_from(self.names.len()).expect("extension name id fits in u16");
        let owned: Box<str> = name.into();
        self.ids.insert(owned.clone(), id);
        self.names.push(owned);
        id
    }

    #[inline]
    pub(super) fn get(&self, name: &str) -> Option<u16> {
        self.ids.get(name).copied()
    }

    #[inline]
    pub(super) fn name(&self, id: u16) -> &str {
        &self.names[id as usize]
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.names.len()
    }
}

/// Sorted `(ext_id, entries_array)` slice for one olean level of a build module.
pub(super) type ModuleEntryPart = Box<[(u16, Persistent)]>;

const IR_OWNER_MULTI_TAG: u32 = 1 << 31;

// Keep the full name fingerprint even for owners whose IR stays unmapped. Byte alignment
// lets the owner index follow the key without padding the pair to a multiple of 16 bytes.
type IrNameKey = [u8; 16];

#[inline]
fn ir_name_key(name: &[u8]) -> IrNameKey {
    let hash = blake3::hash(name);
    hash.as_bytes()[..16].try_into().expect("blake3 16-byte prefix")
}

fn ir_name_key_ref(orig_n: Ref<'_>) -> IrNameKey {
    let mut n = orig_n;
    let mut parts: smallvec::SmallVec<[Ref<'_>; 16]> = smallvec::SmallVec::new();
    while !n.is_scalar() {
        parts.push(n);
        n = n.field(0);
    }
    if parts.is_empty() {
        return ir_name_key(b"[anonymous]");
    }
    // Hash the whole dotted spelling at once. Feeding the hasher two short slices
    // per component dominates lookup of the compiler's deeply nested names.
    let mut text = smallvec::SmallVec::<[u8; 256]>::new();
    let mut num_buf = [0u8; 24];
    for (idx, part) in parts.into_iter().rev().enumerate() {
        if idx > 0 {
            text.push(b'.');
        }
        match part.obj_tag() {
            1 => {
                text.extend_from_slice(part.field(1).bytes());
            }
            2 => {
                let k = part.field(1);
                if let Some(v) = k.downcast::<lean_rt::view::Nat>().ok().and_then(|v| v.to_machine()) {
                    let mut x: usize = v;
                    let mut pos = num_buf.len();
                    if x == 0 {
                        pos -= 1;
                        num_buf[pos] = b'0';
                    } else {
                        while x > 0 {
                            pos -= 1;
                            num_buf[pos] = b'0' + (x % 10) as u8;
                            x /= 10;
                        }
                    }
                    text.extend_from_slice(&num_buf[pos..]);
                } else {
                    return ir_name_key(name_text(orig_n).as_bytes());
                }
            }
            _ => {}
        }
    }
    ir_name_key(&text)
}

enum IrOwnerSlice<'a> {
    One([ModuleId; 1]),
    Many(&'a [ModuleId]),
}

impl IrOwnerSlice<'_> {
    #[inline]
    fn as_slice(&self) -> &[ModuleId] {
        match self {
            IrOwnerSlice::One(arr) => arr,
            IrOwnerSlice::Many(s) => s,
        }
    }
}

/// Compact map from 128-bit BLAKE3 hash of dotted IR declaration name to owning build module(s).
/// Frozen read-only in forked lanes so lanes neither CoW inherited zygote pages nor duplicate IR names.
#[derive(Clone, Default)]
struct IrOwners {
    zygote: Shared<FxHashMap<IrNameKey, u32>>,
    own: Shared<FxHashMap<IrNameKey, u32>>,
    zygote_multi: Shared<Vec<Vec<ModuleId>>>,
    multi: Shared<Vec<Vec<ModuleId>>>,
}

impl IrOwners {
    fn len(&self) -> usize { self.zygote.len() + self.own.len() }

    fn is_empty(&self) -> bool { self.zygote.is_empty() && self.own.is_empty() }

    fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty() && self.zygote_multi.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
        self.zygote_multi = std::mem::take(&mut self.multi);
    }

    #[inline]
    fn decode(&self, v: u32) -> IrOwnerSlice<'_> {
        if v < IR_OWNER_MULTI_TAG {
            IrOwnerSlice::One([ModuleId(v)])
        } else {
            let idx = (v & !IR_OWNER_MULTI_TAG) as usize;
            let zlen = self.zygote_multi.len();
            if idx < zlen {
                IrOwnerSlice::Many(&self.zygote_multi[idx])
            } else {
                IrOwnerSlice::Many(&self.multi[idx - zlen])
            }
        }
    }

    #[inline]
    fn get(&self, key: IrNameKey) -> Option<IrOwnerSlice<'_>> {
        self.own.get(&key).or_else(|| self.zygote.get(&key)).map(|&v| self.decode(v))
    }

    fn insert(&mut self, name: &str, id: ModuleId) {
        let key = ir_name_key(name.as_bytes());
        let existing = self.own.get(&key).or_else(|| self.zygote.get(&key)).copied();
        match existing {
            None => {
                self.own.insert(key, id.0);
            }
            Some(v) if v == id.0 => {}
            Some(v) if v < IR_OWNER_MULTI_TAG => {
                let idx = self.zygote_multi.len() + self.multi.len();
                self.multi.push(vec![ModuleId(v), id]);
                self.own.insert(key, IR_OWNER_MULTI_TAG | u32::try_from(idx).expect("ir_owner multi index"));
            }
            Some(v) => {
                let idx = (v & !IR_OWNER_MULTI_TAG) as usize;
                let zlen = self.zygote_multi.len();
                if idx < zlen {
                    if !self.zygote_multi[idx].contains(&id) {
                        let mut cloned = self.zygote_multi[idx].clone();
                        cloned.push(id);
                        let new_idx = zlen + self.multi.len();
                        self.multi.push(cloned);
                        self.own.insert(key, IR_OWNER_MULTI_TAG | u32::try_from(new_idx).expect("ir_owner multi index"));
                    }
                } else {
                    let list = &mut self.multi[idx - zlen];
                    if !list.contains(&id) {
                        list.push(id);
                    }
                }
            }
        }
    }

    /// Remove `id` from all entries in the mutable (zygote/pre-fork) layer when a stand-in replaces a module.
    fn remove_module(&mut self, id: ModuleId) {
        assert!(self.zygote.is_empty(), "removing module IR owners in a forked lane");
        let multi = &mut self.multi;
        self.own.retain(|_, v| {
            if *v < IR_OWNER_MULTI_TAG {
                *v != id.0
            } else {
                let list = &mut multi[(*v & !IR_OWNER_MULTI_TAG) as usize];
                list.retain(|&m| m != id);
                !list.is_empty()
            }
        });
    }
}

/// Compact stored descriptor for an unmapped `Section::Entries` of a build module.
#[derive(Clone)]
pub struct PendingModuleEntries {
    pub path: std::path::PathBuf,
    pub offset: usize,
    pub len: usize,
    pub hash: [u8; 32],
    pub immutable: Option<bool>,
}

/// Unmapped `Section::ColdEntries` descriptor for a build module, mapped lazily on first cold extension access.
#[derive(Clone)]
pub struct PendingModuleColdEntries {
    pub path: std::path::PathBuf,
    pub offset: usize,
    pub len: usize,
    pub hash: [u8; 32],
    pub immutable: Option<bool>,
    pub exts: Option<Vec<String>>,
}

/// Extensions separated into `Section::ColdEntries` so hot meta/tactic reads do not fault
/// compiler LCNF or LSP/documentation pages.
///
/// This classification is part of the artifact format (`build::format_fixtures::entries` pins one
/// extension per branch; add a name here and to the fixture together so changes move `FORMAT_DIGEST`).
///
/// `SPEC_CACHE_EXT` is intentionally excluded: its entries are small `(Expr, Name)` pairs folded
/// across all private imports by `specCacheExt.getState`, so storing it in `Section::ColdEntries`
/// forces every lane that compiles a definition to map hundreds of cold LCNF/docstring sections.
pub(crate) fn is_cold_entry_ext(name: &str) -> bool {
    name != SPEC_CACHE_EXT
        && (name.starts_with("Lean.Compiler.LCNF.")
            || name.contains(".Lean.Compiler.LCNF.")
            || matches!(
                name,
                "Lean.Compiler.inlineAttrs"
                    | "Lean.declRangeExt"
                    | "Lean.docStringExt"
                    | "_private.Lean.DocString.Extension.0.Lean.moduleDocExt"
                    | "Lean.versoDocStringExt"
                    | "Lean.Meta.completionBlackListExt"
            ))
}

pub(crate) const SPEC_CACHE_EXT: &str = "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt";

/// Verified Lean core extensions whose `addImportedFn` ignores `importedEntries` (returning an empty local state)
/// and whose imported entries are only ever read through `getModuleEntries` / `getModuleIREntries` /
/// `declaration_entry` / `compiler::lookup` (all overridden natively in O(1)), so `build_state` in file builds can
/// skip `collect_project_entries` (avoiding cold-entries / IR mmaps across all imports) and `lean_entries`.
fn ignores_imported_entries(name: &str) -> bool {
    matches!(
        name,
        "_private.Lean.DocString.Extension.0.Lean.moduleDocExt"
            | "_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt"
            | "_private.Lean.ExtraModUses.0.Lean.extraModUses"
            | "_private.Lean.ExtraModUses.0.Lean.isExtraRevModUseExt"
            | "Lean.declRangeExt"
            | "Lean.docStringExt"
            | "Lean.versoDocStringExt"
            | "Lean.Doc.deferredCheckExt"
            | "Lean.Linter.deprecatedAttr"
            | "envLinterSnapshotExt"
            | "Lean.Linter.lintLogExt"
            | "Lean.Linter.codeQualityLogExt"
            | "Lean.IR.declMapExt"
            | "Lean.Compiler.LCNF.baseExt"
            | "Lean.Compiler.LCNF.monoExt"
            | "Lean.Compiler.LCNF.impureSigExt"
            | "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"
            | "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt"
            | "Lean.Compiler.LCNF.monoTypeExt"
            | "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt"
            | "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt"
            | "Lean.Compiler.LCNF.specExtension"
            | "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt"
            | "Lean.Compiler.LCNF.ctorLayoutExt"
            | "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt"
            | "Lean.Compiler.LCNF.postponedCompileDeclsExt"
            | "Lean.Compiler.inlineAttrs"
            | "Lean.Compiler.specializeAttr"
            | "Lean.externAttr"
            | "Lean.Compiler.implementedByAttr"
            | "Lean.exportAttr"
            | "Lean.regularInitAttr"
            | "Lean.builtinInitAttr"
            | "Lean.Server.userRpcProcedures"
            | "Lean.Meta.completionBlackListExt"
            | "Lean.Meta.congrKindsExt"
            | "Lean.Meta.funIndInfoExt"
            | "Lean.Meta.eqnOptionsExt"
            | "Lean.Meta.structuralRecArgPosExt"
            | "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr"
            | "recExt"
            | "Lean.Meta.recursorAttribute"
            | "reducibilityCore"
            | "Lean.projectionFnInfoExt"
            | "Lean.auxParentProjInfoExt"
            | "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt"
            | "Lean.protectedExt"
            | "_private.Lean.Structure.0.Lean.structureExt"
            | "Lean.auxRecExt"
            | "Lean.noConfusionExt"
            | "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"
            | "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"
            | "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt"
            | "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt"
            | "Lean.noncomputableExt"
            | "Lean.Meta.matcherLikeExt"
            | "Lean.Elab.Structural.eqnInfoExt"
            | "Lean.Elab.WF.eqnInfoExt"
            | "Lean.Elab.PartialFixpoint.eqnInfoExt"
    )
}


/// Compact stored descriptor for an unmapped `Section::Ir` (without holding `decls` strings).
#[derive(Clone)]
struct StoredPendingIr {
    path: std::path::PathBuf,
    offset: usize,
    len: usize,
    hash: [u8; 32],
    immutable: Option<bool>,
    exts: Option<Box<[u16]>>,
}

#[inline]
pub(super) fn lookup_entry_part(part: &[(u16, Persistent)], id: u16) -> Option<Ref<'static>> {
    part.binary_search_by_key(&id, |&(k, _)| k).ok().map(|i| part[i].1.get())
}

fn compact_entries(ext_names: &mut ExtNames, raw: Ref<'static>) -> ModuleEntryPart {
    let n = raw.array_size();
    if n == 0 {
        return Box::new([]);
    }
    let mut entries: Vec<(u16, Persistent)> = Vec::with_capacity(n);
    for j in 0..n {
        let pair = raw.array_get(j);
        let name = name_text(pair.field(0));
        let ext_id = ext_names.intern(&name);
        entries.push((ext_id, Persistent::of(pair.field(1)).expect("mapped module entry")));
    }
    // Stable sort + dedup keeps the first entry per extension name, matching `Images::index_entries`.
    entries.sort_by_key(|&(ext_id, _)| ext_id);
    entries.dedup_by_key(|&mut (ext_id, _)| ext_id);
    entries.retain(|&(_, arr)| non_empty_array(arr.get()));
    entries.into_boxed_slice()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ImportSource {
    Image(usize, bool),
    /// A build module's exported entries (`Exts::module_entries`).
    Entries(ModuleId, bool),
}

/// A one-based layer names the edge from its parent to the next imported module.
/// The parent word also records whether the chain includes a project module.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ImportNode {
    parent: u32,
    source: u32,
}

impl ImportNode {
    const PROJECT: u32 = 1 << 31;
    const ENTRIES: u32 = 1 << 30;
    const PRIVATE: u32 = 1 << 31;

    fn new(parent: usize, source: ImportSource, project: bool) -> Self {
        let (index, private, kind) = match source {
            ImportSource::Image(i, private) => (i, private, 0),
            ImportSource::Entries(module, private) => (module.0 as usize, private, Self::ENTRIES),
        };
        assert!(parent < Self::PROJECT as usize && index < Self::ENTRIES as usize, "import layer too large");
        Self {
            parent: parent as u32 | if project { Self::PROJECT } else { 0 },
            source: index as u32 | kind | if private { Self::PRIVATE } else { 0 },
        }
    }

    fn parent(self) -> usize { (self.parent & !Self::PROJECT) as usize }
    fn project(self) -> bool { self.parent & Self::PROJECT != 0 }
    fn source(self) -> ImportSource {
        let index = self.source & (Self::ENTRIES - 1);
        let private = self.source & Self::PRIVATE != 0;
        if self.source & Self::ENTRIES == 0 { ImportSource::Image(index as usize, private) }
        else { ImportSource::Entries(ModuleId(index), private) }
    }
}

#[derive(Default)]
struct ImportEdges {
    nodes: Vec<ImportNode>,
    /// A chain grows in order, so its next layer is usually the parent's successor.
    /// Only edges elsewhere in the vector need an index.
    branches: FxHashMap<ImportNode, usize>,
}

impl ImportEdges {
    fn find(&self, base: usize, edge: ImportNode) -> Option<usize> {
        let parent = edge.parent();
        if parent >= base && self.nodes.get(parent - base) == Some(&edge) { return Some(parent + 1); }
        self.branches.get(&edge).copied()
    }

    fn intern(&mut self, base: usize, edge: ImportNode) -> usize {
        if let Some(layer) = self.find(base, edge) { return layer; }
        let next = base + self.nodes.len() + 1;
        if next != edge.parent() + 1 { self.branches.insert(edge, next); }
        self.nodes.push(edge);
        next
    }
}

#[derive(Default)]
struct ImportLayers {
    /// Import edges planned before the lanes fork; they remain shared and read-only in each lane.
    planned: ImportEdges,
    frozen: bool,
    /// Import views created by one lane after the fork.
    lane: ImportEdges,
}

impl ImportLayers {
    fn freeze(&mut self) {
        assert!(self.lane.nodes.is_empty());
        self.frozen = true;
    }

    fn extend(&mut self, parent: usize, source: ImportSource) -> usize {
        let project = matches!(source, ImportSource::Entries(..)) || self.is_project(parent);
        let edge = ImportNode::new(parent, source, project);
        if !self.frozen || !crate::build::recovery::in_lane() {
            return self.planned.intern(0, edge);
        }
        if let Some(layer) = self.planned.find(0, edge) { return layer; }
        self.lane.intern(self.planned.nodes.len(), edge)
    }

    fn node(&self, layer: usize) -> ImportNode {
        let n = self.planned.nodes.len();
        if layer <= n { self.planned.nodes[layer - 1] } else { self.lane.nodes[layer - n - 1] }
    }

    fn is_project(&self, layer: usize) -> bool {
        layer != 0 && self.node(layer).project()
    }
}

pub(super) fn freeze_import_layers<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.exts.imports.freeze();
}

/// Only identity decodes and cached `KeyedDeclsAttribute` decodes are independent of the global
/// accumulator. Keep that initial stretch as a map and the remaining entries in reverse import
/// order. A longer import chain can give the same deferred entries different meanings.
struct ScopedPrefix {
    global: State,
    scoped: State,
    deferred: State,
}

impl ScopedPrefix {
    fn roots(&self) -> [State; 3] {
        [self.global.clone(), self.scoped.clone(), self.deferred.clone()]
    }
}

/// The accumulator of `ScopedEnvExtension.addImportedFn`, before `finalizeImport` runs. Keeping the raw
/// accumulator makes sharing valid even for extensions whose finalization changes the state.
struct ScopedImports {
    global_decode: State,
    global_add: State,
    template: State,
    insert: u32,
    pure_closures: bool,
    /// Whether `global_decode` is a pure 4-argument `ImportM` identity `(s, a, ctx, w) -> EStateM.Result.ok a`
    /// (computed lazily on first global entry so unused extensions fault no IR pages).
    identity_global_decode: Option<bool>,
    /// Whether `descr.ofOLeanEntry` is a pure 4-argument `ImportM` identity `(s, a, ctx, w) -> EStateM.Result.ok a`
    /// (computed lazily on first scoped entry unless already matched by `simple_scoped_decode`).
    identity_scoped_decode: Option<bool>,
    /// Direct 2-object-argument `global_add` signature, avoiding per-entry `Vec` allocation and signature checks.
    direct_add_fn: Option<lean_rt::typed::Obj2Fn>,
    states: FxHashMap<usize, ScopedPrefix>,
    /// Pure environment-independent prefixes for `Lean.Parser.parserExtension` (zero thunks/env),
    /// warmed in the zygote and materialized per module with its real `(ImportM.Context.env, opts, aliases)`.
    parser_prefixes: FxHashMap<usize, super::parser_ext::ParserPrefix>,
    finalized: FxHashMap<usize, State>,
    published_layer: Option<usize>,
    lifetime: lifetimes::ScopedPlan,
}

#[derive(Clone)]
struct CheckedEnvironment {
    object: State,
    kernel: State,
    scope: usize,
    exporting: bool,
    no_lean_async: bool,
    no_extra: bool,
}

struct RegistryArray {
    source: u32,
    input: State,
    output: State,
}

struct PersistentRegistry {
    input: State,
    /// The index in `input` of each extension's descriptor.
    extensions: FxHashMap<usize, usize>,
}

/// An owned extension-state root. Persistent map branches retain the versions they share.
pub(in crate::elab) use lean_rt::obj::Root as State;

/// Extension roots owned by the module environment. A realization retains the same
/// persistent map. Replacing one entry leaves the other roots and all older views shared.
pub(super) type ExtensionStates = im::HashMap<usize, State, rustc_hash::FxBuildHasher>;

/// Identity of the lazily built extension states visible in an environment: changes whenever any
/// extension state is lazily materialized, updated by records or scopes, mutated in its version
/// overlay, or swapped by realization.
pub(super) struct BuiltStateStamp {
    base: ExtensionStates,
    version: ExtensionStates,
    scope_log: crate::shared::Identity<Vec<ScopeOp>>,
    applied: crate::shared::Identity<realize::Applied>,
    record_revision: usize,
    import_states_len: usize,
    active_realization: usize,
}

/// The record-log revisions an extension version's states hold the module's records through: `all` for each state
/// but those of `behind`, which hold them through an earlier revision of their own (a diagnostic's pinned module
/// states, which had not taken the records logged since they last caught up).
/// Every read of a version checks `earliest` (`sync_version`): it is kept, and a version without `behind` allocates
/// nothing.
#[derive(Clone)]
struct Marks {
    all: usize,
    /// The earliest revision any of the states holds the module's records through.
    earliest: usize,
    behind: Option<std::sync::Arc<FxHashMap<usize, usize>>>,
}

impl Marks {
    fn through(all: usize) -> Self { Self { all, earliest: all, behind: None } }
    /// `all`, but for the states of `behind`, each through its own revision before `all`.
    fn pinned(all: usize, behind: FxHashMap<usize, usize>) -> Self {
        let earliest = behind.values().copied().fold(all, usize::min);
        Self { all, earliest, behind: (!behind.is_empty()).then(|| std::sync::Arc::new(behind)) }
    }
    /// The revision extension `i`'s state holds the module's records through.
    fn of(&self, i: usize) -> usize { self.behind.as_ref().and_then(|b| b.get(&i).copied()).unwrap_or(self.all) }
    fn is_behind(&self, i: usize) -> bool { self.behind.as_ref().is_some_and(|b| b.contains_key(&i)) }
}

/// A version's marks, and the states it replaced, before it took the module's records through revision `through`.
struct VersionUndo {
    version: usize,
    marks: Marks,
    states: Vec<(usize, State)>,
    through: usize,
}

struct Version {
    index: usize,
    dead: std::rc::Rc<std::cell::RefCell<Vec<usize>>>,
    _scope: Option<realize::Root>,
}

impl lean_rt::containers::ExternalKind for Version {
    const KIND: usize = K_EXTS;
}

impl Drop for Version {
    fn drop(&mut self) {
        if self.index > 0 && self.index & (1 << 63) == 0 {
            self.dead.borrow_mut().push(self.index);
        }
    }
}

/// The two Lean visibility forms of a retired constant. A staged declaration has no index
/// position yet, so restoring its branch also needs the pending declaration and its queue slot.
struct RetiredConstant {
    forms: [Option<State>; 2],
    staged: Option<Box<(usize, crate::elab::decl::AuxDecl)>>,
}

/// Native versions share installation identities and records. Their Lean
/// values can contain handles that belong to a single runtime. A weak key
/// keeps its address unique until the value is collected.
struct RuntimeValues<K, V> {
    values: FxHashMap<usize, (std::sync::Weak<K>, V)>,
    live: usize,
}

impl<K, V> Default for RuntimeValues<K, V> {
    fn default() -> Self { Self { values: Default::default(), live: 0 } }
}

impl<K, V> RuntimeValues<K, V> {
    fn get(&self, key: &K) -> Option<&V> {
        self.values.get(&std::ptr::from_ref(key).addr()).map(|(_, v)| v)
    }

    fn keep(&mut self, key: &std::sync::Arc<K>, value: V) {
        let address = std::sync::Arc::as_ptr(key).addr();
        let old = self.values.insert(address, (std::sync::Arc::downgrade(key), value));
        assert!(old.is_none(), "a runtime value is installed once");
    }

    fn sweep(&mut self) {
        if self.values.len() <= self.live + self.live / 2 { return; }
        self.collect();
    }

    fn collect(&mut self) {
        self.values.retain(|_, (key, _)| key.strong_count() != 0);
        self.live = self.values.len();
    }
}

/// Rollback removes the live binding. Environments that contained it retain both
/// visibility forms until the last snapshot of the binding is released.
#[derive(Clone)]
struct Binding {
    module: Name,
    epoch: usize,
    /// A new branch can reuse an installation that already belongs to another branch.
    previous: Option<std::sync::Arc<Binding>>,
    /// Whether discarding the installation's last binding retracts the declaration.
    owns_installation: bool,
    /// All the branches of one installation share an identity. Its Lean
    /// representations, if needed after rollback, live in the reading runtime.
    identity: std::sync::Arc<()>,
    /// The installation's position in the native constant index, when it has one: a branch that adds a constant of a
    /// name another branch's binding has makes an installation of its own, chained to that binding (`previous`).
    installation: Option<u32>,
}

type Bindings = im::HashMap<u32, Binding, rustc_hash::FxBuildHasher>;

impl Binding {
    fn new(module: Name, epoch: usize, installation: Option<u32>) -> Self {
        Self { module, epoch, previous: None, owns_installation: true, identity: Default::default(), installation }
    }

    /// A binding at `epoch` of `installation`, which replaces this binding's in the environments that see it.
    fn superseded(&self, epoch: usize, owns_installation: bool, installation: Option<u32>) -> Self {
        Self { epoch, previous: Some(std::sync::Arc::new(self.clone())), owns_installation, identity: Default::default(), installation, ..self.clone() }
    }

    /// The newest of this binding and those it supersedes that environments at `seen` see.
    fn seen_by<'a>(&'a self, epochs: &epochs::EpochTree, seen: usize) -> Option<&'a Self> {
        let mut binding = self;
        while !epochs.sees(seen, binding.epoch) {
            binding = binding.previous.as_deref()?;
        }
        Some(binding)
    }

    fn on_branch(&self, epoch: usize) -> Self {
        Self { epoch, previous: Some(std::sync::Arc::new(self.clone())), ..self.clone() }
    }

    fn before(&self, epoch: usize) -> Option<&Self> {
        let mut binding = self;
        while binding.epoch > epoch {
            binding = binding.previous.as_deref()?;
        }
        Some(binding)
    }
}

/// The current module's bindings, and the order Lean code made them in, so that finding the bindings an environment
/// does not see costs what was bound since an environment last saw all of them.
#[derive(Clone, Default)]
struct BoundConstants {
    map: Bindings,
    /// Each binding made, with the newest constants epoch at the time: nondecreasing, as bindings at an epoch are made
    /// once it exists.
    log: im::Vector<(usize, u32)>,
    /// An epoch whose environments see every binding of the map made before the log's length here.
    seen_by: (usize, usize),
    /// Recent answers of `Exts::hidden_from`: an epoch, the log's length then, and the bound names its environments do
    /// not see.
    hidden: Vec<(usize, usize, crate::meta::BranchView)>,
    /// The answer that hides nothing, shared.
    none_hidden: crate::meta::BranchView,
    /// The last answer, with its epoch and the log's length then.
    last_hidden: Option<(usize, usize, crate::meta::BranchView)>,
}

impl std::ops::Deref for BoundConstants {
    type Target = Bindings;
    fn deref(&self) -> &Bindings { &self.map }
}

impl BoundConstants {
    fn insert(&mut self, n: u32, binding: Binding, newest: usize) {
        self.log.push_back((newest, n));
        self.map.insert(n, binding);
    }

    fn remove(&mut self, n: u32) -> Option<Binding> {
        self.hidden.clear();
        self.last_hidden = None;
        self.map.remove(&n)
    }

    /// Drop the bindings of the modules `keep` refuses.
    fn retain_modules(&mut self, keep: impl Fn(Name) -> bool) {
        let gone: Vec<u32> = self.map.iter().filter(|(_, b)| !keep(b.module)).map(|(&n, _)| n).collect();
        for n in gone {
            self.remove(n);
        }
    }

    /// The bindings after epoch `epoch0` that environments at `seen` do not see, and whether every other binding is
    /// one they see.
    fn unseen(&self, epochs: &epochs::EpochTree, epoch0: usize, seen: usize) -> (Vec<u32>, bool) {
        // Bindings after `epoch0` were made after the log's entries at `epoch0` and before.
        let after = self.log.binary_search_by(|&(e, _)| if e <= epoch0 { std::cmp::Ordering::Less } else { std::cmp::Ordering::Greater })
            .unwrap_or_else(|i| i);
        let (by, made) = self.seen_by;
        let known = if epochs.sees(seen, by) { made } else { 0 };
        let mut from = after.max(known);
        if self.log.len() - from >= self.map.len() {
            from = 0;
        }
        // Bindings made between `known` and `from` are not checked: they are from `epoch0` or before.
        let mut all_seen = from == 0 || from == known;
        let mut unseen = Vec::new();
        let mut check = |n: u32, binding: &Binding| {
            if epochs.sees(seen, binding.epoch) { return; }
            if binding.epoch > epoch0 { unseen.push(n); } else { all_seen = false; }
        };
        if from == 0 {
            for (&n, binding) in self.map.iter() { check(n, binding); }
        } else {
            let mut checked = rustc_hash::FxHashSet::default();
            for &(_, n) in self.log.skip(from).iter() {
                if !checked.insert(n) { continue; }
                if let Some(binding) = self.map.get(&n) { check(n, binding); }
            }
        }
        (unseen, all_seen)
    }
}

/// `lookup_constant`'s answers for constants of imported modules (`Core::finds_imported`), by Lean name object,
/// the constants map's bindings and export level: Lean code looks the same constants up in the same environments again
/// and again in a declaration (the compiler's passes above all). Such an answer reads of the constants map only that
/// its bindings lack the name, and besides the engine's lookup state that `Core::find_revision` stamps and `added_at`
/// (whose bindings, outside the map's, hide a name from it); an entry made under another stamp is stale. An entry
/// retains its name, so that its address names it, the bindings and its answer.
/// Hash for `FindMemo`'s table: mixes Lean's cached 64-bit `Name.hash` with `public`.
#[inline(always)]
fn find_memo_hash(name_hash: u64, public: bool) -> u64 {
    (name_hash ^ (u64::from(public) * 0x9e37_79b9_7f4a_7c15)).wrapping_mul(0x517c_c1b7_2722_0a95)
}

struct FindMemo {
    /// Indices into `entries`, keyed by `(entries[i].name, public)`.
    index: hashbrown::HashTable<usize>,
    entries: Vec<FindEntry>,
    /// Direct-mapped cache of `(name_addr, entry_index)` keyed by `((addr >> 4) ^ public) & 255`.
    /// Valid because `entries[i].name` retains its `Obj<lean::Name>` until overwritten or cleared.
    recent: Box<[std::cell::Cell<(usize, usize)>; 256]>,
    stamp: Option<FindStamp>,
    /// The number of stamps so far: the entries made under the current one have it.
    generation: u64,
}

struct FindStamp {
    found: crate::meta::Found,
    added_at: Bindings,
    revision: crate::meta::FindRevision,
}

struct FindEntry {
    name: Obj<lean::Name>,
    bindings: Bindings,
    gen_and_public: u64,
    value: State,
    /// The objects Lean's lookups made of `value` (`Form`), until made none.
    forms: [Option<State>; 3],
}

const _: () = assert!(std::mem::size_of::<Option<FindEntry>>() <= 72);

/// The objects Lean's lookups give of a constant: `find?`'s `some info`, `findConstVal?`'s `some val` and
/// `findAsync?`'s `some async`. Lean objects are values, so one made for a memo entry serves its later lookups.
#[derive(Clone, Copy)]
enum Form { Info, Val, Async }

impl Default for FindMemo {
    fn default() -> Self {
        Self {
            index: hashbrown::HashTable::new(),
            entries: Vec::new(),
            recent: Box::new(std::array::from_fn(|_| std::cell::Cell::new((0, 0)))),
            stamp: None,
            generation: 0,
        }
    }
}

impl FindMemo {
    #[inline(always)]
    fn recent_slot(&self, addr: usize, public: bool) -> &std::cell::Cell<(usize, usize)> {
        &self.recent[((addr >> 4) ^ usize::from(public)) & 255]
    }

    /// Whether the current stamp is the engine's lookup state, with bindings `added_at`.
    fn stamped(&self, found: &crate::meta::Found, revision: crate::meta::FindRevision, added_at: &Bindings) -> bool {
        self.stamp.as_ref().is_some_and(|s| std::rc::Rc::ptr_eq(&s.found, found) && s.revision == revision && s.added_at.ptr_eq(added_at))
    }

    /// The generation of the entries made under the stamp of another lookup state.
    fn restamp(&mut self, found: crate::meta::Found, revision: crate::meta::FindRevision, added_at: Bindings) -> u64 {
        self.generation += 1;
        self.stamp = Some(FindStamp { found, added_at, revision });
        self.generation
    }

    /// The slot of the entry of `name`, `bindings` and `public` made under `generation`.
    #[inline]
    fn get(&self, name: Ref<'_>, bindings: &Bindings, public: bool, generation: u64) -> Option<usize> {
        let addr = name.addr();
        let key = (generation << 1) | u64::from(public);
        let slot = self.recent_slot(addr, public);
        let (cached_addr, cached_i) = slot.get();
        if cached_addr == addr {
            let e = &self.entries[cached_i];
            return (e.gen_and_public == key && e.bindings.ptr_eq(bindings)).then_some(cached_i);
        }
        let typed = name.downcast::<lean::Name>().expect("a Lean.Name");
        let pub_bit = u64::from(public);
        let h = find_memo_hash(lean_rt::name::hash(typed), public);
        let &i = self.index.find(h, |&i| {
            let e = &self.entries[i];
            (e.gen_and_public & 1) == pub_bit && lean_rt::name::eq(e.name.borrow(), typed)
        })?;
        let e = &self.entries[i];
        if e.name.borrow().same(typed) {
            slot.set((addr, i));
        }
        (e.gen_and_public == key && e.bindings.ptr_eq(bindings)).then_some(i)
    }

    /// Enter `value`: the slot of its entry.
    fn insert(&mut self, name: Ref<'_>, bindings: &Bindings, public: bool, generation: u64, value: State) -> usize {
        let typed = name.downcast::<lean::Name>().expect("a Lean.Name");
        let addr = typed.addr();
        let pub_bit = u64::from(public);
        let h = find_memo_hash(lean_rt::name::hash(typed), public);
        let gen_and_public = (generation << 1) | pub_bit;
        let entry = FindEntry { name: typed.to_owned(), bindings: bindings.clone(), gen_and_public, value, forms: [None, None, None] };
        let idx = if let Some(&i) = self.index.find(h, |&i| {
            let e = &self.entries[i];
            (e.gen_and_public & 1) == pub_bit && lean_rt::name::eq(e.name.borrow(), typed)
        }) {
            let old_addr = self.entries[i].name.borrow().addr();
            if old_addr != addr {
                let old_slot = self.recent_slot(old_addr, public);
                if old_slot.get().0 == old_addr {
                    old_slot.set((0, 0));
                }
            }
            self.entries[i] = entry;
            i
        } else {
            let i = self.entries.len();
            self.entries.push(entry);
            let entries = &self.entries;
            self.index.insert_unique(h, i, |&j| {
                let e = &entries[j];
                find_memo_hash(lean_rt::name::hash(e.name.borrow()), (e.gen_and_public & 1) != 0)
            });
            i
        };
        self.recent_slot(addr, public).set((addr, idx));
        idx
    }

    fn clear(&mut self) {
        for c in self.recent.iter() {
            c.set((0, 0));
        }
        self.index.clear();
        self.entries.clear();
        if self.entries.capacity() > 4096 {
            self.entries.shrink_to(0);
            self.index.shrink_to(0, |_| 0);
        }
        self.stamp = None;
    }
}

struct ExtraConst(Option<Obj>, std::rc::Rc<std::cell::RefCell<Vec<State>>>);

impl Drop for ExtraConst {
    fn drop(&mut self) {
        if let Some(o) = self.0.take() {
            self.1.borrow_mut().push(State::from(o));
        }
    }
}

type ExtraConsts = im::HashMap<u32, std::rc::Rc<ExtraConst>, rustc_hash::FxBuildHasher>;

type LiveEpochs = std::rc::Rc<std::cell::RefCell<FxHashMap<usize, usize>>>;

struct Constants {
    bindings: Bindings,
    epoch_scope: usize,
    /// Unchecked `ConstantInfo`s inserted directly into this `SMap` (`SMap.insert` / `Kernel.Environment.add`,
    /// e.g. `lakeAdd` loading a cached `lakefile.olean`), kept lazily without materializing `map₁`.
    extra: Option<ExtraConsts>,
    /// `SMap.map₂`, once materialized (in `cache`), with the revision of the native constant index it was made at: the
    /// native elaborator adds constants an environment sees without a new epoch.
    materialized: std::cell::Cell<(usize, usize)>,
    /// `ConstMap.map₁`, shared across the module's epochs and realization contexts.
    imported: State,
    /// The private and public collections of `Environment.asyncConstsMap` these constants make, once materialized (in
    /// `cache`), with the revision of the native constant index each was made at.
    async_consts: [std::cell::Cell<(usize, usize)>; 2],
    /// Materialized maps kept alive for the lifetime of this `Constants` so Lean code can borrow them without `unsafe`.
    cache: lean_rt::obj::Holder,
    retired: std::rc::Rc<std::cell::RefCell<Vec<State>>>,
    /// The registry of the constants epochs of live constants objects (`Exts::live_epochs`), which counts this one.
    live: LiveEpochs,
    _scope: Option<realize::Root>,
}

impl lean_rt::containers::ExternalKind for Constants {
    const KIND: usize = K_CONSTS;
}

/// The engine's constants object `o` (borrowed).
#[inline]
fn constants_ref(o: Ref<'_>) -> &Constants {
    o.external::<Constants>().expect("the engine's constants").get()
}

#[inline]
fn extra_constant(consts: Ref<'_>, n: Name) -> Option<State> {
    constants_ref(consts).extra.as_ref()?.get(&n.0).and_then(|e| e.0.as_ref()).map(|o| State::of(o.borrow()))
}

impl Drop for Constants {
    fn drop(&mut self) {
        {
            let mut live = self.live.borrow_mut();
            let epoch = realize::epoch(self.epoch_scope);
            let count = live.get_mut(&epoch).expect("a live constants epoch");
            *count -= 1;
            if *count == 0 { live.remove(&epoch); }
        }
        self.retired.borrow_mut().extend(self.cache.drain_objects().map(State::from));
    }
}

fn constants_object(exts: &Exts, epoch_scope: usize, bindings: &Bindings, header: Ref<'_>) -> Obj {
    constants_object_with_extra(exts, epoch_scope, bindings, imported_consts_handle(exts, header.field(7)), None)
}

fn constants_object_with_extra(exts: &Exts, epoch_scope: usize, bindings: &Bindings, imported: State, extra: Option<ExtraConsts>) -> Obj {
    let scope = epoch_scope >> 32;
    let live = exts.reader_live_epochs.as_ref().unwrap_or(&exts.live_epochs);
    let constants = Constants {
        bindings: bindings.clone(),
        epoch_scope,
        extra,
        materialized: std::cell::Cell::new((0, 0)),
        imported,
        async_consts: std::array::from_fn(|_| std::cell::Cell::new((0, 0))),
        cache: lean_rt::obj::Holder::default(),
        retired: exts.retired_objects.clone(),
        live: live.clone(),
        _scope: (scope != 0).then(|| exts.realizations.root(scope)),
    };
    *live.borrow_mut().entry(realize::epoch(epoch_scope)).or_insert(0) += 1;
    Obj::<lean_rt::containers::External<Constants>>::new(constants).erase()
}

fn constants_insert<C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'_>, key: Ref<'_>, value: Ref<'_>) -> Obj {
    let n = super::syntax::native_name_ref(&mut rt.host, key);
    let prev = constants_ref(consts);
    let mut extra = prev.extra.clone().unwrap_or_default();
    extra.insert(n.0, std::rc::Rc::new(ExtraConst(Some(value.to_owned()), prev.retired.clone())));
    constants_object_with_extra(&rt.host.exts, prev.epoch_scope, &prev.bindings, prev.imported.clone(), Some(extra))
}

#[inline(always)]
fn constants_data(o: Ref<'_>) -> usize {
    // A kernel environment Lean code made (`mkEmptyEnvironment`'s) holds Lean's own constant map, of no epoch or
    // realization scope: the first declaration the meta layer adds to it gives it its constants.
    o.external::<Constants>().map_or(0, |c| c.get().epoch_scope)
}

/// Artifact-backed import tables. Readers share both the original layer
/// and the module's additions. Mapping a deferred section only changes the
/// layer of the runtime that requested it.
#[derive(Clone, Default)]
pub(super) struct BuildImports {
    /// Interned extension names used as keys in `module_entries`.
    pub(super) ext_names: Shared<ExtNames>,
    pub(super) module_names: Shared<ModuleNames>,
    /// The build modules whose IR (`declMapExt` entries) declares each name, indexed by 128-bit hash of dotted name.
    ir_owners: IrOwners,
    /// The entries a build module exports at each olean level, or the entries of a stand-in's olean parts.
    pub(super) module_entries: crate::shared::LaneMap<ModuleId, [ModuleEntryPart; 3]>,
    /// Cold compiler/LSP entries a build module exports at each olean level (`Section::ColdEntries`).
    pub(super) module_cold_entries: crate::shared::LaneMap<ModuleId, [ModuleEntryPart; 3]>,
    /// The entries each build module's `.ir` holds, compacted by interned extension id; frozen read-only in forked lanes.
    pub(super) module_ir_entries: crate::shared::LaneMap<ModuleId, ModuleEntryPart>,
    /// Unmapped `Section::Entries` descriptors for installed build modules, read-only in forked lanes.
    pending_module_entries: crate::shared::LaneMap<ModuleId, PendingModuleEntries>,
    /// Unmapped `Section::Ir` descriptors for installed build modules, read-only in forked lanes.
    pending_module_ir: crate::shared::LaneMap<ModuleId, StoredPendingIr>,
    /// Unmapped `Section::ColdEntries` descriptors for installed build modules, read-only in forked lanes.
    pending_module_cold_entries: crate::shared::LaneMap<ModuleId, StoredPendingIr>,
    /// Unmapped build modules whose artifact did not record `ir_decls` (legacy fallback scan set).
    pending_module_ir_unknown: Shared<FxHashSet<ModuleId>>,
    /// Legacy unknown modules already mapped in this lane (avoids mutating `pending_module_ir_unknown` after fork).
    resolved_ir_unknown: Shared<FxHashSet<ModuleId>>,
    /// The content hash of each build module's entries (its artifact's section), which its precompiled library is kept
    /// by.
    module_entries_content: crate::shared::LaneMap<ModuleId, [u8; 32]>,
    /// Whether an installed build module may carry `Lean.regularInitAttr` entries in its entries or IR sections.
    build_has_regular_init: crate::shared::LaneMap<ModuleId, bool>,
    /// Build modules whose `Lean.regularInitAttr` initializers already ran in this process.
    ran_build_inits: Shared<FxHashSet<ModuleId>>,
    /// Incremented whenever `module_entries` / `pending_module_entries` changes, to invalidate `project_ext_index`.
    entries_revision: usize,
    /// Changes of `ir_owners` and of the modules' headers, which `lean_module_idx` answers from.
    owners_revision: usize,
}

/// Keep the full hash beside the declaration so probing an unrelated bucket or growing
/// the table never reads a mapped name. The declaration itself holds the exact key.
#[derive(Clone, Copy)]
struct CachedIrDecl {
    hash: u64,
    decl: Ref<'static>,
}

impl CachedIrDecl {
    #[inline]
    fn hash(name: Ref<'_>) -> u64 {
        use std::hash::BuildHasher as _;
        rustc_hash::FxBuildHasher.hash_one(lean_rt::name::AnyNameRef(name))
    }

    #[inline]
    fn matches(self, hash: u64, name: Ref<'_>) -> bool {
        self.hash == hash && lean_rt::name::eq_any(self.decl.field(0), name)
    }
}

impl Exts {
    fn cache_ir_decl(&mut self, decl: Ref<'static>) {
        let name = decl.field(0);
        let hash = CachedIrDecl::hash(name);
        self.build_ir_cache.entry(hash, |e| e.matches(hash, name), |e| e.hash)
            .or_insert(CachedIrDecl { hash, decl });
    }

    fn cached_ir_decl(&self, name: Ref<'_>) -> Option<Ref<'static>> {
        let hash = CachedIrDecl::hash(name);
        self.build_ir_cache.find(hash, |e| e.matches(hash, name)).map(|e| e.decl)
    }
}

/// Extension states: those of the environment (built once, shared), and the versions Lean code made by
/// modifying them in this declaration (persistent maps from extension index to state).
#[derive(Default)]
pub struct Exts {
    pub(super) artifacts: BuildImports,
    is_build_image: Vec<bool>,
    ir_decl_map_cache: Option<(State, lean_rt::name::NameSet)>,
    compiler_entries: compiler::Entries,
    persistent_registry: Option<PersistentRegistry>,
    pub(super) builtin_attributes: reader::Attributes,
    published_extensions: reader::ExtensionCache,
    published_declarations: reader::DeclarationCache,
    pub base: ExtensionStates,
    realizations: realize::Scopes,
    /// The import roots running programs' `importModules` made (`import_modules`), which number the next one's name.
    import_roots: usize,
    /// The evaluations that installed declarations of an environment of their own (`load_reachable`), which number the
    /// next one's scope.
    eval_scopes: usize,
    /// The name each such evaluation ran under, by its function and its environment's own declarations (persistent, so
    /// their addresses are theirs): another evaluation of them reuses the scope its functions were installed under.
    eval_scoped: rustc_hash::FxHashMap<(u32, Vec<usize>), Ref<'static, lean::Name>>,
    /// The persistent IR declaration pointer last installed into `rt.fns[f]` by `Host::resolve` from an environment's
    /// `find_ir_decl` (not from an imported module image). When an LSP edit rolls back and recompiles an in-file
    /// declaration, its new IR pointer differs, so `load_reachable` scopes the updated IR instead of running stale IR.
    pub(super) resolved_ir: rustc_hash::FxHashMap<u32, usize>,
    /// Extension versions created by `lsp_snapshot_environment`: frozen per-command snapshots whose absent
    /// non-record-taking extensions read `import_state` instead of leaking later commands' live `base` states.
    frozen_lsp_versions: FxHashSet<usize>,
    version_scopes: Vec<usize>,
    /// The record-log revisions each version's states hold the module's records through (`sync_version`).
    version_records: Vec<Marks>,
    /// Each extension's `PersistentEnvExtension` and name when its states take the module's records (`decoded`), by
    /// extension index.
    record_takers: FxHashMap<usize, Option<(State, std::rc::Rc<str>)>>,
    dead_versions: std::rc::Rc<std::cell::RefCell<Vec<usize>>>,
    retired_objects: std::rc::Rc<std::cell::RefCell<Vec<State>>>,
    /// The imports of each module's environment, with its header.
    headers: FxHashMap<u32, Imported>,
    /// Immutable imported-module descriptors shared by headers with the same effective import flags.
    imported_modules: crate::shared::LaneMap<(Name, u8), Ref<'static>>,
    /// The main `ModuleData` of build modules, by declaration level or IR only.
    build_data: crate::shared::LaneMap<(u32, Option<OLeanLevel>), State>,
    /// The images found so far to declare an auxiliary declaration of the compiler (`extra_owner`), by the image's name.
    extra_owners: NameMap<usize>,
    /// The images' IR regions by address (begin, end, image), for the image that holds a declaration (`extra_owner`).
    ir_regions: Vec<(usize, usize, usize)>,
    /// On-demand cache of IR declarations requested by `build_ir_decl` (only decls actually queried by the interpreter).
    build_ir_cache: hashbrown::HashTable<CachedIrDecl>,
    /// `lean_module_idx`'s answers by native name, with the module, view and owners revision they hold for.
    module_idx_memo: Option<ModuleIdxMemo>,
    /// Realization queries alternate between the caller and a saved view. Keep the last view's
    /// answers too, under exactly the same identity and revision checks.
    previous_idx_memo: Option<ModuleIdxMemo>,
    /// The current view's IR extension states (`irBaseExts`), by module and extension index.
    ir_states: FxHashMap<(u32, usize), State>,
    /// The current module's sources of its IR extension states (`ir_sources`), with the owners revision they hold for.
    ir_sources: Option<std::rc::Rc<IrSources>>,
    server_states: FxHashMap<(Name, usize, OLeanLevel), State>,
    /// Immutable image entries by physical `ModuleData` root, shared between module views.
    server_images: FxHashMap<usize, FxHashMap<String, Ref<'static>>>,
    /// Each extension's immutable imported-entry table, in the importing module's header order.
    ordered_entries: FxHashMap<(u32, usize, EntrySource), OrderedEntries>,
    /// The header-sized table shared by extensions with no entries in any import.
    empty_import_entries: Option<LastingArray>,
    versions: Vec<ExtensionStates>,
    /// Slots whose last environment reference has been released.
    free_versions: Vec<usize>,
    /// Retired version slots share one empty trie.
    empty_version: ExtensionStates,
    checked_extensions: rustc_hash::FxHashSet<usize>,
    /// The versions that are views of the checked environment (`checked_environment`), each with the version it
    /// views.
    checked_views: FxHashMap<usize, usize>,
    /// The module's extension states at import, for checked views: extensions other than the checked ones keep them
    /// there.
    import_states: FxHashMap<usize, State>,
    /// Persistent extensions' imported states ([`import_built`]), shared by the current module's realization contexts
    /// that have the import view they were built in (bounded MRU per module so active and imported realization views
    /// do not evict each other).
    import_built: Vec<ImportBuilt>,
    /// Environment objects by module, of the current constants epoch.
    pub envs: FxHashMap<u32, State>,
    /// Dedicated environment cache for `Host::resolve` (`Lean.IR.findInterpDecl`), kept separate from
    /// `envs` so `import_work` cannot warm the module's command environment on cold lanes.
    resolve_env: Option<(u32, State)>,
    /// The latest owned diagnostic base in this module and its declaration-local identity.
    diagnostic_env: Option<DiagnosticEnvironment>,
    /// The current module's scope changes in order (`section`, `namespace`, `end`, `open`, `in`), and how many of
    /// them each scoped extension's state has had applied: a state takes them when it is read.
    scope_log: Shared<Vec<ScopeOp>>,
    scope_seen: Shared<FxHashMap<usize, usize>>,
    /// Each extension's state with the scope changes it lacked, as the last deferred diagnostic that pinned the
    /// extension took it (`caught_up_pins`), with what it was made from. A native backtracking point restores the
    /// module's states (`restore_checkpoint`), dropping the scope changes they took; the next diagnostic it pins from
    /// the same states takes the state from here.
    pinned_catch_ups: FxHashMap<usize, PinnedCatchUp>,
    /// What each version's states were before they took the module's records in place (`sync_version`), in the order
    /// they took them, for the records a native backtrack removes (`rewind_versions`), until the command settles them.
    version_undo: Vec<VersionUndo>,
    /// The constants epochs and their ancestry: an epoch for each time Lean code added constants. An environment
    /// object carries the epoch it was made at, and sees the constants added at that epoch and its ancestors (Lean's
    /// environments are values).
    epochs: epochs::EpochTree,
    /// The epoch of the environment in force in the native elaborator.
    current_epoch: usize,
    /// Published native declarations already visible to frames of the current forwarded command.
    forwarded_prefix: Option<usize>,
    /// The explicit extension states of the current forwarded command's Lean environment.
    forwarded_exts: Option<State>,
    /// The epoch at which Lean code, or a command it elaborated natively, added each constant.
    added_at: BoundConstants,
    retired_bindings: RuntimeValues<(), RetiredConstant>,
    journal_payloads: RuntimeValues<super::Logged, State>,
    /// The highest constants epoch the environments of the Lean frames that finished during the running native call
    /// ended at (`Out.env`): what Lean code the native elaborator ran for its Lean caller added and kept. Each
    /// native callback and each Lean command counts afresh, and restoring an extension view brings back the view's.
    pub frames_epoch: usize,
    /// `ConstantInfo`s by constant name, each with the version of the constant it encodes: a later declaration of
    /// the name (a recursive function's definition after its provisional axiom) is encoded anew.
    pub consts: FxHashMap<u32, (ConstVersion, State)>,
    /// The last view `hidden_constants` gave: of which hidden constants, with how many realizations then.
    realized_view: Option<(crate::meta::BranchView, (usize, usize, usize, u64, usize), crate::meta::BranchView)>,
    /// `lookup_constant`'s answers for constants of imported modules in the current declaration.
    find_memo: FindMemo,
    /// Constant versions in the native environment, separately for original and axiom export forms.
    imported_consts: FxHashMap<(usize, bool), State>,
    /// A rejected declaration's preliminary elaboration info, keyed by its installation.
    preliminary_consts: FxHashMap<usize, (State, Exported)>,
    /// The axiom forms the public environment has of constants without an exposed value, by constant name.
    public_axioms: FxHashMap<u32, State>,
    module_indices: FxHashMap<String, usize>,
    imports: ImportLayers,
    import_plan: lifetimes::ImportPlan,
    pub(super) imported_paths: Option<super::simp::trie::ImportedPaths>,
    dependency_layer: usize,
    layers_ready: bool,
    /// A saved imported environment retains its main module's identity after removing its local data.
    main_module: Option<ModuleId>,
    /// The visible modules in the order of the current module's imports (Lean's `header.moduleNames`), with whether
    /// each one's private part is visible.
    order: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    /// Cached filtered `order` (current module removed) for `freeze_context(imported = true)`, keyed by
    /// `(current_id, source_order)` so repeated realizations share the `Shared` allocation and hit `ImportView::same`.
    imported_order: Option<(ModuleId, crate::shared::Shared<Vec<(ModuleId, bool)>>, crate::shared::Shared<Vec<(ModuleId, bool)>>)>,
    /// Cached image-index -> effective import position map for the current `order`, validated by `Shared::ptr_eq`.
    visible_rank_cache: Option<(crate::shared::Shared<Vec<(ModuleId, bool)>>, FxHashMap<usize, usize>)>,
    /// The layers of the scoped extensions, which fold every module's entries in that order (the build's modules
    /// among the dependencies): of the dependencies' entries alone, and with the build's modules' exported entries.
    scoped_dependency_layer: usize,
    scoped_entries_layer: usize,
    scoped_imports: FxHashMap<usize, ScopedImports>,
    scoped_descrs: Option<FxHashMap<usize, (State, State)>>,
    dependency_states: FxHashMap<(usize, usize), State>,
    /// Entry-key-collapsed base dependency-image folds for `source_map` extensions (`classExtension`, `Match.Extension`).
    source_map_states: FxHashMap<(usize, usize), State>,
    lane_source_map_states: FxHashMap<(usize, usize), State>,
    /// Persistent-image prefix snapshots for `_private.Lean.Namespace.0.Lean.namespacesExt` (`SMap Name Visibility`).
    namespaces_cache: Vec<NamespacesPrefix>,
    lane_namespaces_cache: Vec<NamespacesPrefix>,
    /// Per-lane overlays for import caches after `fork()` so lanes never CoW zygote tables.
    lane_mode: bool,
    /// Single-module in-process build: no sibling modules will reuse intermediate import checkpoints.
    single_module_mode: bool,
    lane_ignore_zygote_deps: bool,
    lane_invalidated_deps: rustc_hash::FxHashSet<usize>,
    lane_dependency_states: FxHashMap<(usize, usize), State>,
    lane_scoped_finalized: FxHashMap<(usize, usize), State>,
    lane_published_layer: FxHashMap<usize, usize>,
    lane_entry_keys: FxHashMap<usize, lifetimes::LayerKeys>,
    lane_entry_key_ids: FxHashMap<(usize, usize, usize), usize>,
    lane_entry_sources: Vec<(usize, Ref<'static>, usize)>,
    lane_project_entry_keys: rustc_hash::FxHashSet<usize>,
    /// Arbitrary import folds can depend on module indices and the importing environment.
    imported_states: FxHashMap<(u32, usize), State>,
    /// The current module's constants at an epoch as a `PersistentHashMap` (`SMap.map₂`), for the last epoch and native
    /// index revision asked.
    module_constant_map: Option<(u32, usize, usize, State)>,
    /// The last `ConstMap.map₁` built, keyed by its header's `moduleData` array.
    imported_constant_map: std::cell::RefCell<Option<State>>,
    /// `Environment.const2ModIdx` of a module's imports, materialized (`imported_const2modidx`).
    imported_const2modidx: Option<(u32, State)>,
    /// Process-global cache for non-engine `ImportedConsts` lookups (pinning the root so freed addresses cannot collide).
    imported_consts_cache: FxHashMap<(usize, NameKey), (Obj, Obj)>,
    /// The views of `Environment.asyncConstsMap`'s collections Lean code can reach (`async_consts`).
    async_views: Vec<State>,
    /// The private and public collection of `asyncConstsMap` materialized last.
    async_cache: [Option<async_consts::Cached>; 2],
    /// The entry key of each extension's state after an import layer (`scoped_state`), and the entry keys by
    /// extension, parent key and entry array. The arrays are retained by the image or entry caches.
    entry_keys: FxHashMap<usize, lifetimes::LayerKeys>,
    entry_key_ids: FxHashMap<(usize, usize, usize), usize>,
    /// Each entry key's parent, immutable entry array and non-empty source depth.
    entry_sources: Vec<(usize, Ref<'static>, usize)>,
    /// Entry chains containing build-module entries; dependency chains stay shared across module views.
    project_entry_keys: rustc_hash::FxHashSet<usize>,
    class_extension: Option<Ref<'static>>,
    pub(super) symm_ext: Option<Ref<'static>>,
    pub(super) symm_trie_cache: Option<(State, super::simp::SymmLookup)>,
    pub(super) fun_ind_info_ext: Option<Ref<'static>>,
    congr_kinds_ext: Option<Ref<'static>>,
    extra_mod_uses_ext: Option<Ref<'static>>,
    env_exts_ref_fn: Option<u32>,
    persistent_ext_names: FxHashMap<usize, std::rc::Rc<str>>,
    image_entry_tables: FxHashMap<String, std::rc::Rc<ImageEntryTable>>,
    /// Per-extension entry lookup cache keyed by persistent extension index `i`.
    ext_entry_meta: FxHashMap<usize, ExtEntryMeta>,
    /// The `ModuleData` objects Lean code gets for artifact images ([`artifact_module_data`]): each view's image, level
    /// and fields made so far, and the object of each image and level.
    module_data_views: Vec<ModuleDataView>,
    module_data_objects: FxHashMap<(usize, bool), Ref<'static>>,
    /// Lazy value roots made and read ([`super::lazy_value`]).
    pub(super) lazy_values: super::lazy_value::LazyValues,
    /// This runtime’s lasting `K_EXPR` handle for each lazy constant-type root it resolved.
    pub(super) lazy_type_handles: FxHashMap<usize, lean_rt::obj::Ref<'static>>,
    /// The simp theorem tries' lazy root subtrees (`K_LAZY_TRIE`).
    pub(in crate::elab::lean_meta) lazy_tries: super::simp::trie::lazy::LazyTries,
    /// Two-level lazy-bucket cache for `Lean.Meta.LibrarySearch`.
    pub(super) library_search: Option<super::library_search::LibrarySearchCache>,
    /// The extensions in `base` that are not persistent (their state is their initial state).
    pub initial: Shared<rustc_hash::FxHashSet<usize>>,
    /// Extension states adjusted for the replay declaration's visibility, rebuilt between declarations.
    replay_local: Shared<rustc_hash::FxHashSet<usize>>,
    /// Instructions spent building extension states in this declaration (excluded from its count).
    pub excluded: u64,
    record_module: Option<(Name, String)>,
    /// The modules (image indices) whose entries Lean code sees, each with whether it sees the private ones (its
    /// `.olean.private` part) rather than the exported ones (its `.olean`); all when the declarations do not see their
    /// modules' environments.
    pub visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    /// Why the current module's view is incomplete (a module outside the meta layer's imports, in a run that is no
    /// file build): Lean code does not run in it.
    pub module_error: Option<String>,
    /// The view's imported build modules in import order, each with whether the view sees its private part.
    /// Unlike `order`, this excludes the current module, so its imported realization context can share the index.
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    /// The extensions without records whose states commands of the current module changed: the state in `base` is
    /// the module's, whose entries the module exports at its end.
    carried: Shared<rustc_hash::FxHashSet<usize>>,
    /// The commands Lean code elaborated natively in the running Lean commands, innermost last: the constants epoch
    /// each made and the module's extension states before it, which Lean code that goes back to an earlier
    /// environment goes back to.
    forwarded: Vec<Forwarded>,
    /// Cached names of persistent extensions registered in `persistentEnvExtensionsRef`, keyed by its length.
    registered_ext_names_cache: (usize, FxHashSet<String>),
    /// Per-view inverted index `ext_id -> [(ModuleId, non-empty array)]` for non-cold `module_entries`,
    /// built lazily once per module view so `build_state` / `lean_entries` avoid O(modules × extensions) scans.
    project_ext_index: Option<ProjectExtIndex>,
    /// Cached initial payload states for `ignores_imported_entries` extensions (and `specCacheExt` when
    /// all visible imports are empty) in file builds.
    empty_import_states: crate::shared::LaneMap<usize, State>,
    /// Cached extension index of `Lean.Parser.parserExtension` once seen.
    parser_ext_idx: Option<usize>,
    /// Verified closure function IDs for Lean 4.37's `mkLazyImportedParser`, once `parserExtension` is initialized.
    parser_lazy_fns: Option<super::parser_ext::LazyParserFns>,
    /// Verified function IDs for `registerSimpleScopedEnvExtensionWithSummaries` (`Simp` / `Instance`).
    summary_merge_fns: Option<super::simp::trie::summary::SummaryMergeFns>,
    /// Persistent-array-keyed caches for `SimpModuleSummary` / `InstanceModuleSummary` imports.
    pub(in crate::elab::lean_meta) summary_cache: super::simp::trie::summary::SummaryImportCache,
    ir_decl_map_ext_idx: Option<usize>,
    regular_init_ext_idx: Option<usize>,
    not_regular_init_key: Option<Option<State>>,
    not_regular_init: rustc_hash::FxHashSet<u32>,
    /// Cached record-target bucket (`records::ext_record_bucket`) per persistent extension index.
    ext_record_buckets: FxHashMap<usize, u8>,
    /// Per-module cache of `(ext_idx, module_idx) -> entries array` for `declaration_entry`, avoiding
    /// repeated string/table lookups on hot active-environment queries during compilation.
    decl_entries_mod: Option<Name>,
    decl_entries_cache: FxHashMap<(usize, usize), Option<State>>,
    /// Bounded direct-mapped per-module memo of imported `declaration_entry` results keyed by `(name, ext_idx, keys)`,
    /// avoiding repeated `lean_module_idx`, `decl_entries_cache`, and binary/linear entry searches on hot attribute queries.
    decl_entries_memo_key: Option<(Name, usize, crate::shared::Identity<Vec<(ModuleId, bool)>>)>,
    decl_entries_memo: DeclEntryMemo,
    /// Per-module cache of `(ext_idx, module_idx) -> (ir_arr, exp_arr)` for `single_module_imported_entries`,
    /// avoiding repeated string/table lookups and `project` scans in `LCNF.getDeclCore?`.
    compiler_entries_mod: Option<Name>,
    compiler_entries_cache: FxHashMap<(usize, usize), (Option<Ref<'static>>, Option<Ref<'static>>)>,
    /// The shared static closure `ofOLeanEntry := fun _ a => return a` of `registerSimpleScopedEnvExtension`,
    /// self-verified at registration time so `scoped_state` skips identity `rt.apply` round-trips.
    simple_scoped_decode: Option<usize>,
    /// Function ids of `Lean.KeyedDeclsAttribute`'s `ofOLeanEntry` and `addEntry` closures,
    /// self-verified at registration time from `macroAttribute` and `tacticElabAttribute`.
    keyed_decls_decode_fn: Option<u32>,
    keyed_decls_add_fn: Option<u32>,
    /// Decoded `KeyedDeclsAttribute.AttributeEntry` results pre-computed once in the zygote,
    /// keyed by `(ext_idx, alpha_addr)` so forked lanes reuse them without re-running `evalConstCheck`.
    cached_keyed_decodes: FxHashMap<(usize, usize), State>,
    /// Dependency `(image, private)` slices whose `KeyedDeclsAttribute` entries have already been pre-decoded in the zygote.
    warmed_keyed_images: rustc_hash::FxHashSet<(usize, bool)>,
    /// Dependency images where at least one `KeyedDeclsAttribute` entry failed pre-decoding before pending initializers ran.
    unwarmable_keyed_images: rustc_hash::FxHashSet<usize>,
    /// Persistent extension indices verified to export empty arrays when the module has not modified them.
    unmodified_export_empty: rustc_hash::FxHashSet<usize>,
    warmed_unmodified_pexts: usize,
    /// Precomputed `super::artifact_module(&name)` flag per dependency image index.
    is_artifact_module: Vec<bool>,
    /// Native `Name` -> image index / `ModuleId` caches for zero-allocation `enter_module_names`,
    /// validated against the active `Names` table via `(anchor_name, anchor_text)` and monotonic length.
    name_cache_anchor: Option<(Name, String)>,
    name_cache_len: usize,
    image_by_name: crate::shared::LaneMap<Name, Option<usize>>,
    module_id_by_name: crate::shared::LaneMap<Name, ModuleId>,
    /// Un-displaced, immutable mapped regions of build modules (`Section::Entries`, `Section::ColdEntries`, `Section::Ir`)
    /// whose clean file-backed pages can be released with `MADV_DONTNEED` from the zygote's page tables.
    mapped_build_regions: Vec<lean_rt::region::Region>,
    /// The import layer of the dependencies and the current module's imports among the build's modules, for
    /// extensions without records.
    entries_layer: usize,
    /// The extensions whose module states take the current module's records (`LeapMeta.decodedExtensions`), on first
    /// use.
    decoded: Option<rustc_hash::FxHashSet<String>>,
    /// The `RecordEntry`s (`LeapMeta`'s) of the logged records, by record id (`Logged::id`), until their module ends.
    record_entries: FxHashMap<u64, State>,
    /// Sorted attribute registries, retained until their source reference changes.
    registries: FxHashMap<u32, RegistryArray>,
    /// The cached states of those extensions (by index), with their `PersistentEnvExtension` and the revision of the
    /// current module's latest record they hold (they hold every record of its log logged by then): a record Lean code
    /// drops before it leaves the position of those after it to them.
    pub applied: Shared<realize::Applied>,
    /// The Lean names `contains` found in this declaration and module (a constant found stays found until either
    /// changes).
    pub found: Found,
    /// Imported constants of the current module found by `contains` (private/non-exporting view): immutable across
    /// all branches, `async_realized` entries, and `asyncConstsMap` additions within the module.
    pub found_imported: Found,
    /// Publicly imported constants of the current module found by `contains` (exporting view): immutable across
    /// all branches, `async_realized` entries, and `asyncConstsMap` additions within the module.
    pub found_imported_public: Found,
    /// The last environment whose shape was checked, owned until the declaration ends.
    checked_env: Option<CheckedEnvironment>,
    /// The environment layers of native work Lean code entered that took records Lean code can still drop, each
    /// with the constants epoch of the Lean environment it is in (`bind_record_layer`).
    pub(super) record_layers: Shared<RecordLayers>,
    /// The last layer made, and the last one whose records are the module's (`settle_record_layers`).
    last_record_layer: RecordLayer,
    /// While a logged message's live environment is current (`LiveEnvironment::with`): its reads see the record
    /// layers selected when it was logged, and select none (`layers::select_for_read`).
    pub(super) live_reads: bool,
    settled_record_layer: RecordLayer,
    /// For each extension taking the module's records (`applied`), its state before it took up the first record of
    /// a layer not yet settled, with the revision of the latest of the module's records and how many scope changes it
    /// had taken up then (`catch_up`): what it goes back to when Lean code drops such a layer.
    layered_bases: Shared<FxHashMap<usize, (State, usize, usize)>>,
    /// The records that left the module's log (Lean code going back to an earlier environment, a native rollback)
    /// while an environment that saw them can live on (`retire_records`), in the order they left.
    retired: Vec<Retired>,
    /// Changes of `retired`, which the views made from it follow.
    retired_revision: usize,
    /// Extension states with the retired records an epoch sees (`retired_view`), by extension index and epoch: the
    /// module state they were made from (held, so that it is the same state while the entry lasts), the `retired`
    /// revision, and the state.
    retired_views: FxHashMap<(usize, usize), (State, usize, State)>,
    /// The constants of discarded native branches (an `example`'s) by name, each with the branch's constants epoch and
    /// its private and public forms: the environments that saw the branch keep them (`retire_discarded`).
    discarded: FxHashMap<u32, Vec<(usize, [Option<State>; 2])>>,
    /// How many live constants objects are at each epoch: the environments that can still read retired records and
    /// discarded constants.
    live_epochs: LiveEpochs,
    /// Published constants count against the owner's immutable epoch
    /// prefix. Private descendants belong to one invocation on a reader,
    /// where the same numeric epoch can mean something else in the next job.
    reader_live_epochs: Option<LiveEpochs>,
}

impl Exts {
    /// Whether no record layer of native work is bound to a Lean environment.
    pub(super) fn record_layers_empty(&self) -> bool {
        self.record_layers.bound.is_empty()
    }

    fn intern_module(&mut self, name: &str) -> ModuleId {
        if let Some(&id) = self.artifacts.module_names.ids.get(name) { return id; }
        let id = ModuleId(u32::try_from(self.artifacts.module_names.names.len()).expect("module name index"));
        let name: std::sync::Arc<str> = name.into();
        self.artifacts.module_names.names.push(name.clone());
        self.artifacts.module_names.images.push(self.module_indices.get(name.as_ref()).copied());
        self.artifacts.module_names.ids.insert(name, id);
        id
    }

    fn module_name(&self, id: ModuleId) -> std::sync::Arc<str> { self.artifacts.module_names.names[id.0 as usize].clone() }

    #[inline]
    pub(super) fn in_lane_mode(&self) -> bool { self.lane_mode }

    pub(super) fn set_single_module_mode(&mut self) { self.single_module_mode = true; }

    pub(super) fn mapped_build_regions(&self) -> &[lean_rt::region::Region] {
        &self.mapped_build_regions
    }

    pub fn layer_for_lane(&mut self) {
        self.lane_mode = true;
        std::mem::forget(self.project_ext_index.take());
        self.artifacts.ir_owners.layer_for_lane();
        self.imported_modules.layer_for_lane();
        self.build_data.layer_for_lane();
        self.image_by_name.layer_for_lane();
        self.module_id_by_name.layer_for_lane();
        self.empty_import_states.layer_for_lane();
        self.artifacts.module_entries.layer_for_lane();
        self.artifacts.pending_module_entries.layer_for_lane();
        self.artifacts.build_has_regular_init.layer_for_lane();
        self.artifacts.module_cold_entries.layer_for_lane();
        self.artifacts.pending_module_cold_entries.layer_for_lane();
        self.artifacts.module_entries_content.layer_for_lane();
        self.artifacts.module_ir_entries.layer_for_lane();
        self.artifacts.pending_module_ir.layer_for_lane();
        self.realizations.objects_mut().layer_for_lane();
        self.ir_decl_map_cache = None;
        self.resolve_env = None;
        self.decl_entries_memo_key = None;
        std::mem::forget(std::mem::take(&mut self.decl_entries_memo));
        std::mem::forget(self.library_search.take());
    }

    fn clear_decl_entries_cache(&mut self) {
        self.decl_entries_mod = None;
        self.decl_entries_cache.clear();
        self.decl_entries_memo_key = None;
        self.decl_entries_memo.clear();
        self.compiler_entries.clear_module_cache();
    }

    #[inline(always)]
    fn decl_entry_memo_valid(&self, module: Name) -> bool {
        self.decl_entries_memo_key.as_ref().is_some_and(|(m, rev, proj)| {
            *m == module && *rev == self.artifacts.owners_revision && proj.is(&self.project)
        })
    }

    #[inline]
    fn reset_decl_entry_memo(&mut self, module: Name) {
        self.decl_entries_memo.clear();
        self.decl_entries_memo_key = Some((module, self.artifacts.owners_revision, Shared::identity(&self.project)));
    }

    #[inline]
    fn insert_decl_entry_memo(&mut self, module: Name, name: Ref<'_>, memo_key: usize, entry: Option<Constant>) {
        if !self.decl_entry_memo_valid(module) {
            self.reset_decl_entry_memo(module);
        }
        self.decl_entries_memo.insert(name, memo_key, entry);
    }

    #[inline(always)]
    fn needs_scope_catch_up(&self, i: usize) -> bool {
        let n = self.scope_log.len();
        if n == 0 || self.scope_seen.get(&i).copied().unwrap_or(0) == n {
            return false;
        }
        self.scoped_descrs.as_ref().is_none_or(|m| m.contains_key(&i))
    }

    #[inline(always)]
    fn has_unresolved_ir_unknown(&self) -> bool {
        self.artifacts.resolved_ir_unknown.len() < self.artifacts.pending_module_ir_unknown.len()
    }

    pub(super) fn memory_counts(&self) -> serde_json::Value {
        serde_json::json!({"baseStates": self.base.len(), "versions": self.versions.len(), "freeVersions": self.free_versions.len(),
            "environments": self.envs.len(), "constants": self.consts.len(), "importedConstants": self.imported_consts.len(),
            "realizationContexts": self.realizations.retained_contexts(),
            "dependencyStates": self.dependency_states.len(), "importedStates": self.imported_states.len(),
            "scopedStates": self.scoped_imports.values().map(|i| i.states.len()).sum::<usize>(),
            "scopedFinalized": self.scoped_imports.values().map(|i| i.finalized.len()).sum::<usize>(),
            "orderedEntries": self.ordered_entries.len(), "irStates": self.ir_states.len(),
            "entrySources": self.entry_sources.len(),
            "buildIRModules": self.artifacts.module_ir_entries.len(), "buildIRDecls": self.build_ir_cache.len(),
            "irOwners": self.artifacts.ir_owners.len(), "buildData": self.build_data.len(),
            "lazySimpTries": self.lazy_tries.counts().0, "lazySimpTriesBuilt": self.lazy_tries.counts().1})
    }
    /// Retain the immutable dependency folds, and the project folds the build plans a later reader for
    /// (`advance_import_plan` releases them). Live environments own any other project states they still need;
    /// another import view can replay its project entries over the dependency prefix.
    fn dependency_state_get(&self, key: (usize, usize)) -> Option<State> {
        if self.lane_mode {
            if let Some(v) = self.lane_dependency_states.get(&key) {
                return Some(v.clone());
            }
            if self.lane_ignore_zygote_deps || self.lane_invalidated_deps.contains(&key.1) {
                return None;
            }
        }
        self.dependency_states.get(&key).cloned()
    }

    fn dependency_state_insert(&mut self, key: (usize, usize), value: State) {
        if self.lane_mode {
            self.lane_dependency_states.insert(key, value);
        } else {
            self.dependency_states.insert(key, value);
        }
    }

    pub(super) fn entry_source(&self, key: usize) -> (usize, Ref<'static>, usize) {
        let base = self.entry_sources.len();
        if key <= base {
            self.entry_sources[key - 1]
        } else {
            self.lane_entry_sources[key - base - 1]
        }
    }

    pub(super) fn is_project_entry_key(&self, key: usize) -> bool {
        self.project_entry_keys.contains(&key)
            || (!self.lane_project_entry_keys.is_empty() && self.lane_project_entry_keys.contains(&key))
    }

    fn forget_project_imports(&mut self) {
        if self.lane_mode {
            let imports = &self.imports;
            let import_plan = &self.import_plan;
            self.lane_dependency_states.retain(|&(layer, _), _| {
                !imports.is_project(layer) || import_plan.last_reader(layer).is_some()
            });
            let project_keys = &self.project_entry_keys;
            let lane_project_keys = &self.lane_project_entry_keys;
            self.lane_scoped_finalized.retain(|&(_, key), _| {
                !project_keys.contains(&key) && !lane_project_keys.contains(&key)
            });
            return;
        }
        self.dependency_states.retain(|&(layer, _), _| !self.imports.is_project(layer) || self.import_plan.last_reader(layer).is_some());
        for imports in self.scoped_imports.values_mut() {
            let lifetime = &imports.lifetime;
            imports.states.retain(|key, _| !self.project_entry_keys.contains(key) || lifetime.planned_key(*key));
            imports.parser_prefixes.retain(|key, _| !self.project_entry_keys.contains(key) || lifetime.planned_key(*key));
            imports.finalized.retain(|key, _| !self.project_entry_keys.contains(key) || lifetime.planned_view(*key));
        }
    }

    fn cached_entry_key(&self, extension: usize, layer: usize) -> Option<usize> {
        if self.lane_mode
            && let Some(key) = self.lane_entry_keys.get(&extension).and_then(|keys| keys.get(layer))
        {
            return Some(key);
        }
        self.entry_keys.get(&extension)?.get(layer)
    }

    fn cache_entry_key(&mut self, extension: usize, layer: usize, key: usize) {
        if self.lane_mode {
            self.lane_entry_keys.entry(extension).or_default().insert(layer, key);
        } else {
            self.entry_keys.entry(extension).or_default().insert(layer, key);
        }
    }

    fn persistent_descriptor(&mut self, input: Ref<'_>, index: usize) -> Option<State> {
        if self.persistent_registry.as_ref().is_none_or(|r| !r.input.ref_handle().same(input)) {
            let mut extensions = FxHashMap::default();
            for k in 0..input.array_size() {
                extensions.entry(ext_idx(input.array_get(k).field(0))).or_insert(k);
            }
            // Retaining the source makes any registry mutation copy its array before changing entries.
            self.persistent_registry = Some(PersistentRegistry { input: State::of(input), extensions });
        }
        let registry = self.persistent_registry.as_ref().expect("persistent extension registry");
        registry.extensions.get(&index).map(|&k| State::of(registry.input.ref_handle().array_get(k)))
    }

    fn version_object(&self, index: usize) -> Obj {
        lean_rt::obj::mark_impure();
        let scope = if index & (1 << 63) != 0 { index & !(1 << 63) }
            else if index != 0 { self.version_scopes[index - 1] } else { 0 };
        Obj::<lean_rt::containers::External<Version>>::new(Version { index, dead: self.dead_versions.clone(),
            _scope: (scope != 0).then(|| self.realizations.root(scope)) }).erase()
    }

    fn push_version(&mut self, states: ExtensionStates, scope: usize) -> Obj {
        // The states come from versions read (`sync_version`) or from the module's: they hold its records so far.
        self.push_marked_version(states, scope, Marks::through(super::record_revision()))
    }

    /// A version of `states`, which hold the module's records through `records`.
    fn push_marked_version(&mut self, states: ExtensionStates, scope: usize, records: Marks) -> Obj {
        let collect = self.dead_versions.borrow().len() >= 64;
        if collect { self.collect_versions(); }
        let index = if let Some(index) = self.free_versions.pop() {
            self.versions[index - 1] = states;
            self.version_scopes[index - 1] = scope;
            self.version_records[index - 1] = records;
            index
        } else {
            self.versions.push(states);
            self.version_scopes.push(scope);
            self.version_records.push(records);
            self.versions.len()
        };
        self.version_object(index)
    }

    /// Release state maps after the last environment referencing them dies, including nested environments.
    fn collect_versions(&mut self) {
        loop {
            let dead = std::mem::take(&mut *self.dead_versions.borrow_mut());
            if dead.is_empty() { break; }
            for version in dead {
                self.versions[version - 1] = self.empty_version.clone();
                self.checked_views.remove(&version);
                self.frozen_lsp_versions.remove(&version);
                self.version_undo.retain(|u| u.version != version);
                self.free_versions.push(version);
            }
        }
    }

    pub(super) fn clear_envs(&mut self) {
        self.envs.clear();
        self.resolve_env = None;
    }

    pub fn forget_terms(&mut self) {
        self.ir_decl_map_cache = None;
        self.resolve_env = None;
        self.retired_views.clear();
        if let Some(env) = &mut self.diagnostic_env {
            env.input = None;
            env.extensions = None;
        }
        self.pinned_catch_ups.clear();
        self.checked_env = None;
        self.find_memo.clear();
        crate::shared::clear_map(&mut self.consts);
        // A view only the table holds is out of Lean code's reach.
        self.async_views.retain(|v| v.ref_handle().is_shared() && !v.ref_handle().is_persistent());
        self.collect_realizations();
    }

    fn finish_module(&mut self) {
        self.published_declarations = Default::default();
        self.published_extensions = Default::default();
        self.realizations.end_module();
        self.retired_bindings.collect();
        self.journal_payloads.collect();
    }

    /// Reclaim expired/retired realization contexts, extension versions and retired objects immediately.
    pub(super) fn collect_realizations(&mut self) {
        loop {
            self.collect_versions();
            self.retired_bindings.sweep();
            self.journal_payloads.sweep();
            let collected = self.realizations.collect();
            let retired = std::mem::take(&mut *self.retired_objects.borrow_mut());
            if retired.is_empty() && !collected { break; }
            drop(retired);
        }
    }

    pub(super) fn forget_tactics(&mut self, contexts: &mut super::info::FrozenContexts) {
        contexts.forget_tactics(self.realizations.objects_mut());
    }

    /// File commands keep their extension states and release their term-conversion roots.
    pub fn forget_file_terms(&mut self) {
        self.realizations.end_declaration();
        self.forget_terms();
    }

    pub fn end_declaration(&mut self) {
        self.forget_terms();
        self.realizations.end_declaration();
        self.collect_versions();
        for i in self.replay_local.drain() {
            self.base.remove(&i);
        }
        // A non-persistent extension's state (often a cache updated in place) starts afresh in each environment
        // stock Lean elaborates in, so each declaration gets its initial state again, unless a command of the
        // module made it (the module's environment keeps it).
        for i in self.initial.drain() {
            if self.carried.contains(&i) {
                continue;
            }
            self.base.remove(&i);
        }
    }
}

/// A constructor of tag `tag` with the fields `fields` (owned) and `scalars` bytes of scalars.
pub(super) fn mk(tag: u8, fields: &[O], scalars: usize) -> O {
    Obj::ctor_of(tag, fields.iter().map(|&f| State::adopt(f).into_obj()), scalars).into_raw()
}fn opaque(what: usize) -> Ref<'static> {
    Obj::external_word(K_OPAQUE, what).persist()
}

/// Freeze the current module's `Environment` for an LSP command snapshot so later commands'
/// mutations to `PersistentEnvExtension`s (`userRpcProcedures`, `moduleRegistry`, `panelWidgetsExt`,
/// etc.) never leak backwards into earlier snapshots.
pub fn lsp_snapshot_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    let base = environment(rt, module)?;
    let pinned = PinnedStates {
        states: rt.host.exts.base.clone(),
        applied: rt.host.exts.applied.clone(),
        scope_log: rt.host.exts.scope_log.len(),
        scope_seen: rt.host.exts.scope_seen.clone(),
    };
    let (caught_up, marks) = caught_up_pins(rt, &pinned)?;
    let extensions = rt.host.exts.push_marked_version(caught_up, 0, marks);
    let v = exts_version(extensions.borrow())?;
    sync_version(rt, v)?;
    rt.host.exts.version_records[v - 1] = Marks::through(usize::MAX);
    rt.host.exts.frozen_lsp_versions.insert(v);
    let frozen = with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), base.ref_handle(), |kernel| {
        replace_field(kernel, 3, extensions)
    });
    Ok(State::from(frozen))
}

/// Build the uncached environment for `module` from either the active realization environment or a fresh
/// kernel environment at import level. `with_async_consts` controls whether `async_consts_map` is populated.
/// Returns `(env, fresh)` where `fresh` is true when a new kernel environment was built (and not already
/// initialized via `realize::active_environment`).
fn build_module_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name, with_async_consts: bool) -> R<(State, bool)> {
    if let Some(mut env) = realize::active_environment(rt, module) {
        if let Some(states) = rt.host.exts.forwarded_exts.clone()
            && !Env::of(env.ref_handle()).map(|e| e.exts())?.same(states.ref_handle())
        {
            env = State::from(with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env.ref_handle(), |kernel| replace_field(kernel, 3, states.into_obj())));
        }
        return Ok((env, false));
    }
    // A frame entered for the Lean code the native elaborator runs for shares that code's constants.
    let own = rt.host.core_state().map(|state| {
        state.borrow().with_value(rt, |st| Env::lean(st.env()).constants().to_owned())
    });
    let header = header(rt, module)?.into_obj();
    let consts = match own {
        Some(own) if constants_data(own.borrow()) == rt.host.exts.current_epoch => own,
        _ => constants_object(&rt.host.exts, rt.host.exts.current_epoch, &rt.host.exts.added_at, header.borrow()),
    };
    let exts = rt.host.exts.forwarded_exts.as_ref().map_or_else(
        || rt.host.exts.version_object(0), |states| states.clone().into_obj());
    let is_module = header.borrow().scalar_field::<u8>(8, 4) != 0;
    let env = State::from(new_environment_core(rt, consts, exts, header, with_async_consts)?);
    Ok((at_import_level(rt, module, is_module, env)?, true))
}

/// The environment of module `module`, retained independently of the current epoch's lookup cache.
pub fn environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    lean_rt::obj::mark_impure();
    sync_forwarded_declarations(rt);
    let env = if let Some(env) = rt.host.exts.envs.get(&module.0) {
        env.clone()
    } else {
        let (initial, fresh) = build_module_environment(rt, module, true)?;
        if fresh {
            rt.host.exts.envs.insert(module.0, initial.clone());
            State::from(realize::initialize(rt, module, initial.ref_handle())?)
        } else {
            initial
        }
    };
    let env = sync_command_roots(rt, module, env);
    rt.host.exts.envs.insert(module.0, env.clone());
    rt.host.exts.resolve_env = None;
    Ok(env)
}

/// Environment for `Host::resolve` (`Lean.IR.findInterpDecl`), isolated from `exts.envs` so
/// `import_work` cannot warm the module's command environment on cold lanes. Caches in
/// `exts.resolve_env` so repeated resolves in one uncached window construct at most once and
/// skips `async_consts_map` and `realize::initialize` so no state is left behind in `exts`.
pub fn resolve_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    lean_rt::obj::mark_impure();
    sync_forwarded_declarations(rt);
    if let Some(env) = rt.host.exts.envs.get(&module.0) {
        return Ok(env.clone());
    }
    if let Some((m, env)) = &rt.host.exts.resolve_env && *m == module.0 {
        return Ok(env.clone());
    }
    let (env, _) = build_module_environment(rt, module, false)?;
    rt.host.exts.resolve_env = Some((module.0, env.clone()));
    Ok(env)
}

/// Reconstruct both the command's realization map and `constGen` for native declarations.
fn sync_command_roots<C: Core>(rt: &mut Rt<H<C>>, module: Name, env: State) -> State {
    if !rt.host.has_elab() || env.ref_handle().num_objs() != 13 || rt.elab().module != module {
        return env;
    }
    let env = realize::with_declarations(&rt.host.exts.realizations, env);
    let local_len = rt.elab().m.local_const_len();
    let cur = env.ref_handle().field(12).downcast::<lean_rt::view::Nat>().ok()
        .and_then(|n| n.to_machine::<usize>()).unwrap_or(0);
    if local_len <= cur {
        return env;
    }
    State::from(replace_field(env.ref_handle(), 12, Obj::<lean_rt::view::Nat>::small(local_len).erase()))
}

/// The module's changed extension roots and the two version overlays visible at a proof signature.
/// Records and scope operations are installed before this packet, so a carried state replaces their replayed value.
pub(super) struct BranchExtensionStates {
    local_decls: lean_rt::interp::LocalDecls,
    graph: super::proof_graph::BranchLeanGraph,
    base: Vec<(usize, usize)>,
    current: Vec<(usize, usize)>,
    checked: Vec<(usize, usize)>,
    checked_is_current: bool,
    checked_constants: usize,
    scope_len: usize,
}

/// Number of module bindings visible to a checked kernel environment. Imported constants are shared by both runtimes.
fn checked_constants_count(exts: &Exts, kernel: Ref<'_>) -> Result<usize, String> {
    let Some(consts) = kernel.field(0).external::<Constants>() else {
        return Err("a proof's checked constants are not an engine environment".into());
    };
    let data = consts.get();
    let seen = realize::epoch(data.epoch_scope);
    Ok(data.bindings.values().filter(|binding| binding.seen_by(&exts.epochs, seen).is_some()).count())
}

pub(super) fn with_proof_objects<C: Core, T>(rt: &mut Rt<H<C>>,
    f: impl FnOnce(&mut Rt<H<C>>, &mut super::handles::Objects) -> T) -> T {
    let mut objects = std::mem::take(rt.host.exts.realizations.objects_mut());
    let result = f(rt, &mut objects);
    *rt.host.exts.realizations.objects_mut() = objects;
    result
}

impl BranchExtensionStates {
    pub(super) fn capture<C: Core>(rt: &mut Rt<H<C>>) -> Result<Self, String> {
        let tr = |Trap(message)| message;
        let module = rt.elab().module;
        let env = environment(rt, module).map_err(tr)?;
        let current = exts_version(Env::of(env.ref_handle()).map(|e| e.exts()).map_err(tr)?).map_err(tr)?;
        if current & realize::FROZEN != 0 || rt.host.exts.realizations.active() != 0 {
            return Err("a proof signature is in a realization context".into());
        }
        let Some(checked_kernel) = env.ref_handle().field(2).task_result() else {
            return Err("a proof signature has a pending checked environment".into());
        };
        let checked_constants = checked_constants_count(&rt.host.exts, checked_kernel)?;
        let checked_version = exts_version(checked_kernel.field(3)).map_err(tr)?;
        if checked_version & realize::FROZEN != 0 {
            return Err("a proof's checked environment is in a realization context".into());
        }
        if rt.host.exts.checked_views.contains_key(&checked_version) {
            return Err("a proof's checked environment is a diagnostic view".into());
        }
        sync_version(rt, current).map_err(tr)?;
        sync_version(rt, checked_version).map_err(tr)?;
        let carried: Vec<usize> = rt.host.exts.carried.iter().copied().collect();
        for &i in &carried {
            let Some(s) = rt.host.exts.base.get(&i).cloned() else { continue };
            let s = if pending_records(rt, i) { catch_up(rt, i, s).map_err(tr)? } else { s };
            scope_catch_up(rt, i, s).map_err(tr)?;
        }
        let mut roots: Vec<State> = Vec::new();
        let mut indices = FxHashMap::default();
        let mut add = |s: State| *indices.entry(s.addr()).or_insert_with(|| {
            let index = roots.len();
            roots.push(s);
            index
        });
        let mut base = Vec::new();
        for i in carried {
            if let Some(s) = rt.host.exts.base.get(&i) { base.push((i, add(s.clone()))); }
        }
        let mut current_states = Vec::new();
        for (i, s) in realize::version_states(rt, current) { current_states.push((i, add(s))); }
        let checked_is_current = checked_version == current;
        let mut checked_states = Vec::new();
        if !checked_is_current {
            for (i, s) in realize::version_states(rt, checked_version) { checked_states.push((i, add(s))); }
        }
        let local_decls = rt.local_decls();
        let refused = local_decls.refused().iter().map(|&(id, _)| id).collect();
        let root_refs: Vec<_> = roots.iter().map(|s| s.ref_handle()).collect();
        let graph = super::proof_graph::BranchLeanGraph::capture(rt, &root_refs, &refused)?;
        Ok(Self { local_decls, graph, base, current: current_states, checked: checked_states,
            checked_is_current, checked_constants,
            scope_len: rt.host.exts.scope_log.len() })
    }

    /// Install after the record and scope packets, including the checked environment the proof sees.
    pub(super) fn install<C: Core>(self, rt: &mut Rt<H<C>>) -> Result<(), String> {
        if !rt.host.exts.carried.is_empty() || rt.host.exts.forwarded_exts.is_some() {
            return Err("proof runtime has a preceding module extension view".into());
        }
        if rt.host.exts.scope_log.len() != self.scope_len {
            return Err("proof scope operations differ at extension install".into());
        }
        let function_ids = rt.install_local_decls(&self.local_decls);
        let values = self.graph.replay(rt, &function_ids);
        let state = |index: usize| State::of(values[index].borrow());
        let revision = super::record_revision();
        for (i, index) in self.base {
            rt.host.exts.base.insert(i, state(index));
            rt.host.exts.carried.insert(i);
            rt.host.exts.scope_seen.insert(i, self.scope_len);
            if let Some((p, _)) = record_taker(rt, i).map_err(|Trap(message)| message)? {
                rt.host.exts.applied.insert(i, (p, revision));
            }
        }
        rt.host.exts.forwarded_exts = None;
        if !self.current.is_empty() {
            let states = self.current.into_iter().map(|(i, index)| (i, state(index))).collect();
            rt.host.exts.forwarded_exts = Some(State::from(rt.host.exts.push_version(states, 0)));
        }
        let checked = if self.checked_is_current { None } else {
            let states = self.checked.into_iter().map(|(i, index)| (i, state(index))).collect();
            Some(State::from(rt.host.exts.push_version(states, 0)))
        };
        rt.host.exts.clear_envs();
        let module = rt.elab().module;
        let env = environment(rt, module).map_err(|Trap(message)| message)?;
        let Some(kernel) = env.ref_handle().field(2).task_result() else {
            return Err("proof runtime has a pending checked environment".into());
        };
        let count = checked_constants_count(&rt.host.exts, kernel)?;
        if count != self.checked_constants {
            return Err(format!("proof checked constants differ: source {}, worker {count}", self.checked_constants));
        }
        if let Some(checked) = checked {
            let checked_kernel = replace_field(kernel, 3, checked.into_obj());
            let checked_task = Obj::completed_task(checked_kernel, rt.tasks.owner_id());
            let bound = State::from(replace_field(env.ref_handle(), 2, checked_task));
            rt.host.exts.envs.insert(module.0, bound);
        }
        Ok(())
    }
}

/// Environment `env` of module `module` with the header extension states (`Environment.serverBaseExts`) of the
/// module's import level (`ImportedModule.serverData?`), when that level reads other parts of its imports than their
/// exported ones.
fn at_import_level<C: Core>(rt: &mut Rt<H<C>>, module: Name, is_module: bool, env: State) -> R<State> {
    let level = import_level(rt, module, is_module);
    let differs = level != OLeanLevel::Exported && imported(rt, module)?.srcs.iter().any(|(_, main)| *main == Some(OLeanLevel::Exported));
    if !differs { return Ok(env); }
    let data = ((module.0 as usize) << 1) | usize::from(level == OLeanLevel::Private);
    Ok(State::from(replace_field(env.ref_handle(), 1, Obj::external_word(K_SERVER_EXTS, data))))
}

/// A fresh `Environment` (`Environment.ofKernelEnv`) of the constants `consts`, extension states `exts` and header
/// `header` (all consumed), its `asyncConstsMap` the constants' collections.
fn new_environment<C: Core>(rt: &mut Rt<H<C>>, consts: Obj, exts: Obj, header: Obj) -> R<Obj> {
    new_environment_core(rt, consts, exts, header, true)
}

fn new_environment_core<C: Core>(rt: &mut Rt<H<C>>, consts: Obj, exts: Obj, header: Obj, with_async_consts: bool) -> R<Obj> {
    let empty_phm = lean_rt::calls::phm_empty(rt, Erased, Erased, Ref::scalar(0), Ref::scalar(0))?;
    let diag = Obj::ctor(0, [empty_phm.erase()], 1);
    // `Kernel.Environment`: constants, diagnostics, const2ModIdx, extensions, irBaseExts, extGens, trackedGen, header; quotInit.
    let ir_exts = Obj::external_word(K_IR_EXTS, 0);
    let modules = Obj::<lean_rt::containers::External<realize::Root>>::new(realize::Root::current(rt.host.exts.retired_objects.clone())).erase();
    let num_tracked = if let Some(f) = rt.find_str("_private.Lean.Environment.0.Lean.EnvExtension.numTrackedExtsRef") {
        let r = rt.call_objs(f, Vec::new())?;
        let r = r.borrow().as_st_ref::<lean_rt::view::Nat>().map_err(Trap)?;
        r.get_owned().borrow().to_machine::<usize>().unwrap_or(0)
    } else {
        0
    };
    let ext_gens = Obj::array((0..num_tracked).map(|_| Obj::scalar(0)));
    let mut kenv = Obj::ctor(0, [consts.clone(), diag, modules, exts, ir_exts, ext_gens, Obj::scalar(0), header], 1);
    kenv.set_scalar_field::<u8>(8, 0, 1);
    let kenv = kenv.borrow().downcast::<lean::KernelEnvironment>().map_err(Trap)?.to_owned();
    let mut env = lean_rt::calls::environment_of_kernel_env(rt, kenv)?;
    if with_async_consts {
        // `ofKernelEnv` leaves `asyncConstsMap` empty; this environment's collections are the module's constants.
        env.set(3, async_consts::async_consts_map(&mut rt.host.exts, consts.borrow(), Ref::scalar(0)));
    }
    Ok(env)
}

#[derive(Clone)]
pub(super) struct DiagnosticEnvironmentInput {
    env: State,
    base: Option<PinnedStates>,
}

/// The module's states a deferred diagnostic pins, with the length of the scope log then and how much of it each
/// state had applied: the scope changes a state had not had applied are its too.
#[derive(Clone)]
struct PinnedStates {
    states: ExtensionStates,
    /// The records the states had taken (`Exts::applied` then).
    applied: Shared<realize::Applied>,
    scope_log: usize,
    scope_seen: Shared<FxHashMap<usize, usize>>,
}

struct DiagnosticEnvironment {
    // Only a live input environment can serve as the identity key.
    input: Option<State>,
    owned: State,
    extensions: Option<(ExtensionStates, State)>,
}

pub(super) fn capture_diagnostic_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<DiagnosticEnvironmentInput> {
    let env = environment(rt, module)?;
    let exts = &rt.host.exts;
    let base = (exts_version(Env::of(env.ref_handle()).map(|e| e.exts())?)? == 0 && !exts.base.is_empty())
        .then(|| PinnedStates { states: exts.base.clone(), applied: exts.applied.clone(), scope_log: exts.scope_log.len(),
            scope_seen: exts.scope_seen.clone() });
    Ok(DiagnosticEnvironmentInput { env, base })
}

/// A module state with the scope changes it lacked (`Exts::pinned_catch_ups`), and what it was made from: the module
/// state, the module's records it had taken and those of the module then, how much of the scope log it had applied
/// and the log (kept, so that its contents stay those it had).
struct PinnedCatchUp {
    from: State,
    applied: Option<usize>,
    records: super::RecordKey,
    seen: usize,
    scope_log: Shared<Vec<ScopeOp>>,
    caught_up: State,
    /// `caught_up` with the module's records it lacked, through a revision, as the last version that held it took
    /// them (`sync_version`): the diagnostics that pin it take them once.
    with_records: Option<(State, usize)>,
}

/// The states `pinned` with the scope changes each had not had applied when it was pinned, as Lean's environment has
/// them at once: a scoped extension of the pinned environment reads as the scopes were. A diagnostic materializes in
/// the declaration it was thrown in, before the module's scopes change again; the module's states take them too.
/// With the revisions through which the states hold the module's records: those of the states they came from.
fn caught_up_pins<C: Core>(rt: &mut Rt<H<C>>, pinned: &PinnedStates) -> R<(ExtensionStates, Marks)> {
    let behind: Vec<usize> = pinned.states.keys().copied()
        .filter(|i| {
            pinned.scope_seen.get(i).copied().unwrap_or(0) < pinned.scope_log
                && rt.host.exts.scoped_descrs.as_ref().is_none_or(|m| m.contains_key(i))
        }).collect();
    let mut states = pinned.states.clone();
    let module = { let e = rt.elab(); e.m.st_ref().names.display(e.module).to_string() };
    let records = record_key(&module);
    // The states that had not taken the module's latest records, through the last they had.
    let last = super::last_record(&module);
    let mut marks: FxHashMap<usize, usize> = pinned.applied.iter()
        .filter(|&(i, &(_, taken))| taken < last && pinned.states.contains_key(i)).map(|(&i, &(_, taken))| (i, taken)).collect();
    for i in behind {
        let Some(from) = rt.host.exts.base.get(&i).cloned() else { continue };
        let exts = &rt.host.exts;
        let applied = exts.applied.get(&i).map(|&(_, n)| n);
        let seen = exts.scope_seen.get(&i).copied().unwrap_or(0);
        let made = exts.pinned_catch_ups.get(&i).filter(|c| c.from == from && c.applied == applied && c.records == records
            && c.seen == seen && Shared::ptr_eq(&c.scope_log, &exts.scope_log));
        let caught_up = match made {
            Some(c) => c.caught_up.clone(),
            None => {
                let caught_up = scope_catch_up(rt, i, from.clone())?;
                let scope_log = rt.host.exts.scope_log.clone();
                rt.host.exts.pinned_catch_ups.insert(i, PinnedCatchUp { from, applied, records, seen, scope_log, caught_up: caught_up.clone(),
                    with_records: None });
                caught_up
            }
        };
        states.insert(i, caught_up);
        match applied {
            Some(taken) if taken < last => marks.insert(i, taken),
            _ => marks.remove(&i),
        };
    }
    Ok((states, Marks::pinned(super::record_revision(), marks)))
}

/// Own the saved environment and its declaration-local terms. A live extension view
/// receives an explicit version so later queries see the roots from the throw.
pub(super) fn own_diagnostic_environment<C: Core>(
    rt: &mut Rt<H<C>>, current: DiagnosticEnvironmentInput, module: Name,
    auxiliary: &[crate::meta::projection::DiagnosticAuxiliary],
) -> R<State> {
    let base = if let Some(base) = &rt.host.exts.diagnostic_env
        && base.input.as_ref() == Some(&current.env)
    {
        base.owned.clone()
    } else {
        let previous = rt.host.exts.diagnostic_env.as_ref().map(|base| base.owned.clone());
        let owned = State::from(match previous {
            Some(previous) => realize::updated_state(rt, current.env.ref_handle(), previous.ref_handle())?.0,
            None => retain_value(rt, current.env.ref_handle())?,
        });
        // Each message can embed the entire declaration history, both in
        // its saved reader and again in the resulting MessageData.
        rt.host.exts.realizations.objects_mut().track_declarations(owned.ref_handle().field(6));
        rt.host.exts.diagnostic_env = Some(DiagnosticEnvironment { input: Some(current.env), owned: owned.clone(), extensions: None });
        owned
    };
    let owned = match current.base {
        None => base,
        Some(pinned) => {
            let cached = rt.host.exts.diagnostic_env.as_ref().and_then(|saved| saved.extensions.as_ref());
            if let Some((previous, environment)) = cached && pinned.states.ptr_eq(previous) {
                environment.clone()
            } else {
                let states = pinned.states.clone();
                // Replacing the extension version changes only the wrapper. Start
                // from the owned base so unchanged fields witness the delta.
                // The pinned states hold the module's records they had taken: those since join them when read.
                let (caught_up, marks) = caught_up_pins(rt, &pinned)?;
                let extensions = rt.host.exts.push_marked_version(caught_up, 0, marks);
                let environment = State::from(with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), base.ref_handle(), |kernel| replace_field(kernel, 3, extensions)));
                let environment = State::from(realize::updated_state(rt, environment.ref_handle(), base.ref_handle())?.0);
                rt.host.exts.diagnostic_env.as_mut().expect("owned diagnostic base").extensions = Some((states, environment.clone()));
                environment
            }
        }
    };
    if auxiliary.is_empty() {
        Ok(owned)
    } else {
        diagnostic_auxiliary_environment(rt, &owned, module, auxiliary)
    }
}

/// Preserve the temporary declarations and match metadata a delayed diagnostic can still query.
fn diagnostic_auxiliary_environment<C: Core>(
    rt: &mut Rt<H<C>>, base: &State, module: Name, auxiliary: &[crate::meta::projection::DiagnosticAuxiliary],
) -> R<State> {
    use crate::modules::Exported;
    let constants = constants_ref(Env::of(base.ref_handle())?.constants());
    let epoch = realize::epoch(constants.epoch_scope);
    let mut bindings = constants.bindings.clone();
    for aux in auxiliary {
        let c = &aux.constant;
        let raw = State::from(encode_constant_info(&mut rt.host, c).ok_or_else(missing_proof)?);
        let private = State::from(retain_value(rt, raw.ref_handle())?);
        let public = match aux.export {
            Exported::Absent => None,
            Exported::AsIs => Some(private.clone()),
            Exported::Axiom => {
                let raw = State::from(encode_constant_info(&mut rt.host, &c.exported_axiom()).ok_or_else(missing_proof)?);
                Some(State::from(retain_value(rt, raw.ref_handle())?))
            }
        };
        let binding = Binding::new(module, epoch, None);
        rt.host.exts.retired_bindings.keep(&binding.identity, RetiredConstant { forms: [Some(private), public], staged: None });
        bindings.insert(c.name.0, binding);
    }
    let consts = constants_object_with_extra(&rt.host.exts, constants.epoch_scope, &bindings, constants.imported.clone(), constants.extra.clone());
    let mut env = State::from(with_env_constants(&mut rt.host.exts, rt.tasks.owner_id(), base.ref_handle(), consts));
    for aux in auxiliary {
        if let Some(info) = &aux.matcher {
            let name = super::syntax::lean_name_owned(&mut rt.host, aux.constant.name);
            let info = super::records::matcher_info(rt, info)?;
            env = State::from(lean_rt::calls::add_diagnostic_matcher(rt, env.into_obj(), name, info)?);
        }
    }
    // The new wrapper shares the already-owned environment fields and extension roots.
    Ok(State::from(realize::updated_state(rt, env.ref_handle(), base.ref_handle())?.0))
}

/// Lean's `Import`.
pub(super) fn import_obj(module: Obj, all: bool, exported: bool, meta: bool) -> Obj {
    let mut o = Obj::ctor(0, [module], 3);
    o.set_scalar_field::<u8>(1, 0, all as u8);
    o.set_scalar_field::<u8>(1, 1, exported as u8);
    o.set_scalar_field::<u8>(1, 2, meta as u8);
    o
}

/// The image index of each dependency module, by name (excluding modules being built from source
/// and images outside the target's active scope).
fn module_indices<C: Core>(rt: &mut Rt<H<C>>) -> &FxHashMap<String, usize> {
    if rt.host.exts.module_indices.is_empty() {
        rt.host.exts.module_indices = rt.host.im.modules().iter().enumerate()
            .filter(|&(i, _)| rt.host.active_image_scope.as_ref().is_none_or(|s| s.get(i).copied().unwrap_or(false)))
            .map(|(i, m)| (lean_rt::name::to_string(m.name), i))
            .filter(|(n, _)| !super::is_build_module(n))
            .collect();
    }
    &rt.host.exts.module_indices
}

/// Per-view inverted index of non-empty non-cold build-module entries, keyed by interned extension id.
struct ProjectExtIndex {
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    main_module: Option<ModuleId>,
    entries_revision: usize,
    by_ext: Vec<Vec<(ModuleId, Ref<'static>)>>,
}

/// Where an imported module's data comes from: a dependency's image, or a module of the build.
#[derive(Clone, Copy)]
enum Src {
    Image(u32),
    Build(Name, ModuleId),
}

/// The modules module `module`'s environment imports, as Lean's `importModules` gives them (`header.modules`): their
/// positions are the `ModuleIdx`s Lean code sees. Extension states are shared across a build underneath; what an
/// index reaches is translated here.
pub(super) struct Imported {
    header: State,
    /// Only a header built from the native module directory can use it for constant lookup.
    /// A header enumerating the runtime's images can include modules absent from the directory.
    from_modules: bool,
    /// Each module and its main olean level, or `None` when only its IR is imported.
    srcs: Vec<(Src, Option<OLeanLevel>)>,
    /// Whether each imported module has its `.ir` part loaded (so its `extraConstNames` includes all IR decls).
    ir_loaded: Vec<bool>,
    /// The position of each image among `srcs`.
    image_pos: FxHashMap<usize, usize>,
    /// The position of each build module among `srcs`.
    build_pos: FxHashMap<ModuleId, usize>,
    /// Positions in `srcs` of images imported without data.
    images_without_data: Vec<usize>,
    /// Positions in `srcs` of build modules imported without data.
    builds_without_data: Vec<(usize, ModuleId)>,
    by_native_module: FxHashMap<Name, usize>,
    ir_unknown_checked_len: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EntrySource { Declarations, Ir }

/// The imports of module `module`'s environment (built once, as import work).
fn imported<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<&Imported> {
    if !rt.host.exts.headers.contains_key(&module.0) {
        let h = import_work(rt, |rt| build_imported(rt, module))?;
        rt.host.exts.headers.insert(module.0, h);
    }
    Ok(&rt.host.exts.headers[&module.0])
}

/// The owned `EnvironmentHeader` of module `module`'s environment: its imports, and as `modules` and
/// `moduleData` the modules Lean's import loads for it (`importModulesCore`), the main data of each. Without modules,
/// every image is loaded entirely.
fn header<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<State> {
    Ok(imported(rt, module)?.header.clone())
}

#[inline(always)]
fn imported_module_flags(import_all: bool, exported: bool, meta: bool, phases: crate::modules::IrPhases, has_data: bool) -> u8 {
    import_all as u8 | (exported as u8) << 1 | (meta as u8) << 2 | (phases as u8) << 3 | (has_data as u8) << 5
}

fn imported_module_cached<C: Core>(
    rt: &mut Rt<H<C>>,
    src: Src,
    native: Name,
    import_all: bool,
    exported: bool,
    meta: bool,
    phases: crate::modules::IrPhases,
    has_data: bool,
) -> Ref<'static> {
    let flags = imported_module_flags(import_all, exported, meta, phases, has_data);
    if let Some(&e) = rt.host.exts.imported_modules.get(&(native, flags)) {
        return e;
    }
    let name = match src {
        Src::Image(i) => rt.host.im.module_name(i as usize).to_owned().erase(),
        Src::Build(n, _) => super::syntax::lean_name_owned(&mut rt.host, n).erase(),
    };
    let import = import_obj(name, import_all, exported, meta);
    let mut e = Obj::ctor(0, [import], 2);
    e.set_scalar_field::<u8>(1, 0, phases as u8);
    e.set_scalar_field::<u8>(1, 1, has_data as u8);
    let e = e.persist();
    rt.host.exts.imported_modules.insert((native, flags), e);
    e
}

/// Whether an imported module's `.ir` part is loaded and selected by Lean's `ImportedModule.irData?`
/// (so its `extraConstNames` includes all IR declarations via `mkIRData`, `includeDecls := true`).
/// Matches Lean 4.37 `importModulesCore` (`needsIR := needsIRTrans || importAll || globalLevel > .exported`)
/// and `ImportedModule.irData?` (which falls back to `mainModule?` when `irParts.isEmpty` or `!isModule`).
fn ir_part_loaded(
    e: &crate::modules::EffectiveImport,
    above_exported: bool,
    target_is_module: bool,
    has_ir_part: bool,
) -> bool {
    target_is_module && has_ir_part && (e.import_all || e.needs_ir_trans || above_exported || !e.has_data)
}

fn build_imported<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<Imported> {
    use crate::modules::IrPhases;
    module_indices(rt);
    ensure_is_artifact_module(rt);
    let known = rt.elab().m.module_header(module);
    let cap = match &known {
        Some(h) => h.modules.len(),
        None => rt.host.im.modules().len(),
    };
    let (mut modules, mut module_names, mut all, mut data) = (Vec::with_capacity(cap), Vec::with_capacity(cap), Vec::new(), Vec::with_capacity(cap));
    let mut srcs: Vec<(Src, Option<OLeanLevel>)> = Vec::with_capacity(cap);
    let mut ir_loaded: Vec<bool> = Vec::with_capacity(cap);
    let resolved_imgs: Vec<Option<usize>> = match &known {
        Some(h) => h.modules.iter().map(|(name, _)| {
            match rt.host.exts.image_by_name.get(name) {
                Some(&i) => i,
                None => {
                    let text = rt.elab().m.st_ref().names.display(*name);
                    let i = rt.host.exts.module_indices.get(&text).copied();
                    let id = rt.host.exts.intern_module(&text);
                    rt.host.exts.module_id_by_name.insert(*name, id);
                    rt.host.exts.image_by_name.insert(*name, i);
                    i
                }
            }
        }).collect(),
        None => Vec::new(),
    };
    let n_img = if known.is_some() {
        resolved_imgs.iter().filter(|i| i.is_some()).count()
    } else {
        cap
    };
    let mut image_pos = FxHashMap::with_capacity_and_hasher(n_img, Default::default());
    let mut build_pos = FxHashMap::with_capacity_and_hasher(cap - n_img, Default::default());
    let mut by_native_module = FxHashMap::with_capacity_and_hasher(cap, Default::default());
    let mut images_without_data = Vec::new();
    let mut builds_without_data = Vec::new();
    let (is_module, imports) = match &known {
        Some(h) => {
            let above_exported = import_level(rt, module, h.is_module) != OLeanLevel::Exported;
            for (k, ((name, e), &img)) in h.modules.iter().zip(resolved_imgs.iter()).enumerate() {
                let src = match img {
                    Some(i) => Src::Image(u32::try_from(i).expect("image module index")),
                    None => {
                        let id = match rt.host.exts.module_id_by_name.get(name) {
                            Some(&id) => id,
                            None => {
                                let text = rt.elab().m.st_ref().names.display(*name);
                                let id = rt.host.exts.intern_module(&text);
                                rt.host.exts.module_id_by_name.insert(*name, id);
                                id
                            }
                        };
                        Src::Build(*name, id)
                    }
                };
                by_native_module.insert(*name, k);
                let imp = imported_module_cached(rt, src, *name, e.import_all, e.is_exported, e.is_meta, e.ir_phases, e.has_data);
                if e.import_all {
                    all.push(imp.to_owned());
                }
                module_names.push(imp.field(0).field(0).to_owned());
                modules.push(imp.to_owned());
                srcs.push((src, e.has_data.then(|| OLeanLevel::declaration(e.import_all))));
                if !e.has_data {
                    match src {
                        Src::Image(_) => images_without_data.push(k),
                        Src::Build(_, id) => builds_without_data.push((k, id)),
                    }
                }
                let (mod_data, target_is_module, has_ir_part) = match src {
                    Src::Image(i) => {
                        let i = i as usize;
                        image_pos.insert(i, k);
                        let has_ir_part = rt.host.im.modules()[i].has_ir_part;
                        if e.has_data {
                            let parts = rt.host.im.olean(i).map_err(|err| lean_rt::interp::Trap(format!("{err}")))?;
                            let root = parts[if e.import_all { 2 } else { 0 }].root();
                            let target_is_module = root.scalar_field::<u8>(7, 0) != 0;
                            let d = if rt.host.exts.is_artifact_module[i] { artifact_module_data(rt, i, e.import_all, root).to_owned() } else { root.to_owned() };
                            (d, target_is_module, has_ir_part)
                        } else {
                            let root = rt.host.im.modules()[i].ir.root();
                            (root.to_owned(), root.scalar_field::<u8>(7, 0) != 0, has_ir_part)
                        }
                    }
                    Src::Build(n, id) => {
                        build_pos.insert(id, k);
                        let target_is_module = rt.elab().m.module_is_module(n).unwrap_or(false);
                        (build_module_data(rt, n, id, srcs[k].1)?.into_obj(), target_is_module, true)
                    }
                };
                ir_loaded.push(ir_part_loaded(e, above_exported, target_is_module, has_ir_part));
                data.push(mod_data);
            }
            let imports: Vec<Obj> = h.imports.iter().map(|&(m, public, all, meta)| {
                import_obj(super::syntax::lean_name_owned(&mut rt.host, m).erase(), all, public, meta)
            }).collect();
            (h.is_module, imports)
        }
        None => {
            for i in 0..cap {
                let src = Src::Image(u32::try_from(i).expect("image module index"));
                let im_name = rt.host.im.module_name(i);
                let native = super::syntax::native_name_ref(&mut rt.host, im_name);
                by_native_module.insert(native, i);
                let imp = imported_module_cached(rt, src, native, true, true, false, IrPhases::All, true);
                all.push(imp.to_owned());
                module_names.push(imp.field(0).field(0).to_owned());
                modules.push(imp.to_owned());
                srcs.push((src, Some(OLeanLevel::declaration(true))));
                image_pos.insert(i, i);
                let parts = rt.host.im.olean(i).map_err(|err| lean_rt::interp::Trap(format!("{err}")))?;
                let root = parts[2].root();
                ir_loaded.push(rt.host.im.modules()[i].has_ir_part && root.scalar_field::<u8>(7, 0) != 0);
                data.push(if rt.host.exts.is_artifact_module[i] { artifact_module_data(rt, i, true, root).to_owned() } else { root.to_owned() });
            }
            (true, Vec::new())
        }
    };
    let main = super::syntax::lean_name_owned(&mut rt.host, module).erase();
    // `EnvironmentHeader`: mainModule, imports, regions, modules, moduleNames, moduleName2Idx, importAllModules, moduleData;
    // trustLevel and isModule.
    let array = |items: Vec<Obj>| Obj::array(items.into_iter());
    let mut h = Obj::ctor(0, [main, array(imports), array(Vec::new()), array(modules), array(module_names), opaque(1).to_owned(), array(all), array(data)], 5);
    h.set_scalar_field::<u32>(8, 0, 1);
    h.set_scalar_field::<u8>(8, 4, is_module as u8);
    // `EnvironmentHeader` holds only pure names, imports, persistent `ImportedModule`s, and external
    // `ModuleData` handles; certifying it here keeps `copy_graph` over `Environment` O(1).
    realize::certify_pure_root(rt, h.borrow());
    for field_idx in [3, 4, 6, 7] {
        realize::certify_pure_root(rt, h.borrow().field(field_idx));
    }
    Ok(Imported { header: State::from(h), from_modules: known.is_some(), srcs, ir_loaded, image_pos, build_pos, images_without_data, builds_without_data, by_native_module, ir_unknown_checked_len: 0 })
}

/// The `ModuleData` of build module `m` at the level imported (private, exported or IR only): its imports, constants and the
/// entries it exports to extensions without records, owned by the cache and its importing headers. Like an artifact
/// image's ([`artifact_module_data`]), an external object whose fields are materialized lazily on first projection
/// ([`module_data_field`]), avoiding eager constant decoding and IR loading when building `EnvironmentHeader`.
fn build_module_data<C: Core>(rt: &mut Rt<H<C>>, m: Name, id: ModuleId, level: Option<OLeanLevel>) -> R<State> {
    if let Some(d) = rt.host.exts.build_data.get(&(m.0, level)) {
        return Ok(d.clone());
    }
    let is_module = rt.elab().m.module_is_module(m).expect("a build module's isModule flag");
    let empty = || empty_array().to_owned();
    // `ModuleData`: imports, constNames, constants, extraConstNames, entries, constTrie?, extraConstTrie? (materialized lazily); isModule.
    let mut root = Obj::ctor(0, [empty(), empty(), empty(), empty(), empty(), Obj::scalar(0), Obj::scalar(0)], 1);
    root.set_scalar_field::<u8>(7, 0, is_module as u8);
    let source = if level.is_some() { ModuleDataSource::Build(m) } else { ModuleDataSource::Ir(m, id) };
    let d = State::of(module_data_external(rt, source, level == Some(OLeanLevel::Private), root.persist()));
    rt.host.exts.build_data.insert((m.0, level), d.clone());
    // A module Lake precompiles runs from its native code in its importers; skip loading Section::Ir otherwise.
    let text = rt.elab().m.st_ref().names.display(m);
    if super::precompiled::is_precompiled(&text)
        && let Some(decls) = module_ir_entries(rt, &text, "Lean.IR.declMapExt")
        && let Some(&content) = rt.host.exts.artifacts.module_names.ids.get(text.as_str()).and_then(|id| rt.host.exts.artifacts.module_entries_content.get(id))
    {
        let n = super::syntax::lean_name_owned(&mut rt.host, m);
        let exports = super::precompiled::exports(module_private_entries(rt, &text, "Lean.exportAttr"));
        let decls = decls.downcast::<lean_rt::view::Array<Any>>().map_err(Trap)?;
        super::precompiled::load(rt, &text, n.borrow(), decls, &exports, content);
    }
    Ok(d)
}

/// A Lean array in import order. Its image fields are already persistent. The cache's own reference
/// keeps Lean updates copy-on-write until the view is released.
struct OrderedEntries {
    array: LastingArray,
    /// All fields are literals or come from image regions safe to retain without a walk.
    immutable: bool,
}

/// Certification level of an imported extension payload produced by [`build_state`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ImportPurity {
    /// Needs full publication traversal via `realize::imported_state_checked_escaped`.
    Unknown,
    /// Strictly immutable pure graph (certified into `Objects::published` in O(1)).
    Pure,
    /// Escaped-thunk-only graph whose non-pure descendants are already-escaped `Thunk`s, completed
    /// converted `Task`s, and immutable (`0`/`FROZEN`) extension versions — no `ST.Ref`s
    /// (certified into `Objects::escaped` in O(1)).
    Escaped,
    /// Like [`Self::Escaped`], for graphs that also reach escaped `ST.Ref` cells (such as
    /// `parserExtension`'s lazy thunks capturing `env_root -> RealizationContext.ref_`), certified
    /// into `Objects::escaped_with_refs` so `ST.Ref` mutations do not invalidate thunk-only `escaped`.
    EscapedWithRefs,
}

/// An import fold can return declaration-local values. Its entry array, assembled
/// from compacted module exports, already outlives the declaration.
struct ImportState {
    entries: Option<State>,
    payload: State,
    scoped_layer: Option<usize>,
    is_scoped: bool,
    previous: Option<State>,
    purity: ImportPurity,
}

impl ImportState {
    fn publish<C: Core>(self, rt: &mut Rt<H<C>>, index: usize) -> R<State> {
        use super::handles::EscapedKind;
        let Self { entries, payload, scoped_layer, is_scoped, previous, purity } = self;
        let (published, stable, escaped_kind) = if purity == ImportPurity::Pure && !lean_rt::obj::global_has_impure() {
            realize::certify_pure_root(rt, payload.ref_handle());
            (payload.into_obj(), true, EscapedKind::ThunksOnly)
        } else if purity == ImportPurity::Escaped && !lean_rt::obj::global_has_impure() {
            realize::certify_escaped(rt, payload.ref_handle());
            (payload.into_obj(), false, EscapedKind::ThunksOnly)
        } else if purity == ImportPurity::EscapedWithRefs && !lean_rt::obj::global_has_impure() {
            realize::certify_escaped_with_refs(rt, payload.ref_handle());
            (payload.into_obj(), false, EscapedKind::WithRefs)
        } else {
            // Borrow a prior fold from the import cache. Do not keep an otherwise
            // dead module view alive for a later publication.
            let previous = previous.or_else(|| {
                scoped_layer
                    .and_then(|_| {
                        if rt.host.exts.lane_mode {
                            rt.host.exts.lane_published_layer.get(&index).copied()
                                .or_else(|| rt.host.exts.scoped_imports[&index].published_layer)
                        } else {
                            rt.host.exts.scoped_imports[&index].published_layer
                        }
                    })
                    .and_then(|layer| rt.host.exts.dependency_state_get((layer, index)))
            });
            realize::imported_state_checked_escaped(rt, payload.ref_handle(), previous.as_ref().map_or(Ref::scalar(0), |s| s.ref_handle()))?
        };
        if let Some(layer) = scoped_layer {
            if rt.host.exts.lane_mode {
                rt.host.exts.lane_published_layer.insert(index, layer);
            } else {
                rt.host.exts.scoped_imports.get_mut(&index).expect("scoped imports").published_layer = Some(layer);
            }
        }
        let certify_esc = |rt: &mut Rt<H<C>>, o: Ref<'_>| match escaped_kind {
            EscapedKind::ThunksOnly => realize::certify_escaped(rt, o),
            EscapedKind::WithRefs => realize::certify_escaped_with_refs(rt, o),
            EscapedKind::None => {}
        };
        if is_scoped && (stable || escaped_kind.is_escaped()) {
            // Certify the `ScopedEnvExtension.State` spine (`stateStack`, top `StateLayer`, finalized `state`,
            // and `scopedEntries`) so subsequent `ScopeOp::Push`/`Activate` `copy_delta` walks stop in O(1)
            // instead of re-traversing the entire finalized trie/table when `oldList` becomes a cons tail.
            let p = published.borrow();
            if !p.is_scalar() {
                let stack = p.field(0);
                if stable {
                    let objects = rt.host.exts.realizations.objects_mut();
                    objects.certify_published(stack);
                    if !stack.is_scalar() && stack.obj_tag() == 1 {
                        let layer = stack.field(0);
                        objects.certify_published(layer);
                        if !layer.is_scalar() {
                            objects.certify_published(layer.field(0));
                        }
                    }
                    objects.certify_published(p.field(1));
                } else {
                    certify_esc(rt, stack);
                    if !stack.is_scalar() && stack.obj_tag() == 1 {
                        let layer = stack.field(0);
                        certify_esc(rt, layer);
                        if !layer.is_scalar() {
                            certify_esc(rt, layer.field(0));
                        }
                    }
                    certify_esc(rt, p.field(1));
                }
            }
        }
        Ok(match entries {
            Some(entries) => {
                rt.host.exts.realizations.objects_mut().certify_published(entries.ref_handle());
                let state = Obj::ctor(0, [entries.into_obj(), published], 0);
                if stable {
                    rt.host.exts.realizations.objects_mut().certify_published(state.borrow());
                } else if escaped_kind.is_escaped() {
                    certify_esc(rt, state.borrow());
                }
                State::from(state)
            }
            None => State::from(published),
        })
    }
}

impl OrderedEntries {
    fn empty_in_view(len: usize, empty: &mut Option<LastingArray>) -> Self {
        if let Some(table) = empty && table.len() == len {
            return Self { array: table.clone(), immutable: true };
        }
        let entries = Self { array: LastingArray::repeated(Persistent::empty_array(), len), immutable: true };
        *empty = Some(entries.array.clone());
        entries
    }

    fn in_view(fields: Vec<LastingField<'_>>, immutable: bool, empty: &mut Option<LastingArray>) -> Self {
        let literal = Persistent::empty_array().get();
        if !fields.iter().all(|field| field.get().same(literal)) {
            return Self::new(fields, immutable);
        }
        debug_assert!(immutable);
        Self::empty_in_view(fields.len(), empty)
    }

    fn new(fields: Vec<LastingField<'_>>, immutable: bool) -> Self {
        Self { array: LastingArray::new(fields.into_iter()), immutable }
    }
}

/// `importedEntries` of extension `name` in Lean's order for module `module`: per imported module, an image's
/// entries at the level imported (from `per_image`, by image; images outside `present` have none) or, imported without
/// data, its IR's; a build module's from `build`'s map (by name), or, imported without data, its IR's for the
/// declarations' entries (stock's `ImportedModule.mainModule?`), else none.
fn lean_entries<C: Core>(rt: &mut Rt<H<C>>, module: Name, extension: usize, source: EntrySource, name: &str, present: &[usize],
    mut per_image: impl FnMut(&mut Rt<H<C>>, usize) -> R<Option<Persistent>>, build: impl FnOnce(&mut Rt<H<C>>) -> Vec<(ModuleId, Ref<'static>)>) -> R<Obj> {
    let key = (module.0, extension, source);
    if let Some(entries) = rt.host.exts.ordered_entries.get(&key) {
        return Ok(entries.array.to_obj());
    }
    let build_entries = build(rt);
    // The positions that can have entries: images in `present` imported with data, images imported without data
    // (when the images' IR has `name`), build modules imported without data (for `EntrySource::Declarations`), and
    // the sparse non-empty `build_entries`.
    let has_ir_ext = rt.host.im.has_ir_extension(name).unwrap_or(false);
    let view = imported(rt, module)?;
    let n_srcs = view.srcs.len();
    let mut img_at: Vec<(usize, usize, bool)> = Vec::new();
    if has_ir_ext {
        for &k in &view.images_without_data {
            if let Src::Image(i) = view.srcs[k].0 {
                img_at.push((k, i as usize, false));
            }
        }
    }
    for &i in present {
        if let Some(&k) = view.image_pos.get(&i) && view.srcs[k].1.is_some() {
            img_at.push((k, i, true));
        }
    }
    let build_no_data: Vec<(usize, ModuleId)> = if source == EntrySource::Declarations && !view.builds_without_data.is_empty() {
        view.builds_without_data.clone()
    } else {
        Vec::new()
    };
    let build_at: Vec<(usize, Ref<'static>)> = build_entries.into_iter().filter_map(|(id, field)| {
        let &k = view.build_pos.get(&id)?;
        if view.srcs[k].1.is_some() || source != EntrySource::Declarations {
            Some((k, field))
        } else {
            None
        }
    }).collect();
    let empty = Persistent::empty_array();
    let mut out: Option<Vec<LastingField<'static>>> = None;
    let mut immutable = true;
    for (k, i, has_data) in img_at {
        let es = if has_data { per_image(rt, i)? } else { ir_entries(rt, i, name) };
        if let Some(field) = es && !field.get().same(empty.get()) {
            out.get_or_insert_with(|| vec![LastingField::Persistent(empty); n_srcs])[k] = LastingField::Persistent(field);
        }
    }
    let mut extra_build: Vec<(usize, Ref<'static>)> = build_at;
    for (k, id) in build_no_data {
        if let Some(field) = module_ir_entries_by_id(rt, id, name) && !field.same(empty.get()) {
            extra_build.push((k, field));
        }
    }
    for (k, field) in extra_build {
        if !field.same(empty.get()) {
            if !field.is_scalar() {
                immutable &= rt.host.hs.immutable_image_contains(&rt.host.im, field.addr());
            }
            out.get_or_insert_with(|| vec![LastingField::Persistent(empty); n_srcs])[k] = LastingField::Lasting(field);
        }
    }
    let entries = match out {
        Some(fields) => OrderedEntries::in_view(fields, immutable, &mut rt.host.exts.empty_import_entries),
        None => OrderedEntries::empty_in_view(n_srcs, &mut rt.host.exts.empty_import_entries),
    };
    let returned = entries.array.to_obj();
    rt.host.exts.ordered_entries.insert(key, entries);
    Ok(returned)
}

lean_rt::prim! {
    /// `Environment.getModuleIdx? (env) (moduleName)`: its position among the environment's imports.
    fn module_idx_of_name[C: Core](rt: H<C>, env: Ref, module_name: Ref) -> Obj {
        let checked = Env::of(env)?;
        if !checked.engine() {
            return rt.fallback_fn((env, module_name));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        realize::with_environment(rt, checked, |rt| {
            let _meter = super::meters::enter(super::meters::Kind::Environment);
            let module = rt.elab().module;
            let name = super::syntax::native_name_ref(&mut rt.host, module_name);
            Ok(match imported(rt, module)?.by_native_module.get(&name) {
                Some(&k) => some_obj(Obj::scalar(k)),
                None => Obj::scalar(0),
            })
        })
    }
}

fn nat(k: u32) -> Obj {
    Obj::scalar(k as usize)
}
fn names<C: Core>(h: &mut H<C>, ns: &[Name]) -> Obj {
    let ns: Vec<Obj> = ns.iter().map(|&n| super::syntax::lean_name_owned(h, n).erase()).collect();
    Obj::list(ns.into_iter())
}

/// A Lean `DefinitionVal` of the `ConstantVal` `cv`, with the mutual block `all` and the `DefinitionSafety` `safety`
/// (unsafe 0, safe 1, partial 2).
fn definition_val(cv: Obj, value: Obj, hints: Hints, all: Obj, safety: u8) -> Obj {
    let hints = match hints {
        Hints::Opaque => Obj::scalar(0),
        Hints::Abbrev => Obj::scalar(1),
        Hints::Regular(k) => {
            let mut o = Obj::ctor(2, [], 4);
            o.set_scalar_field::<u32>(0, 0, k);
            o
        }
    };
    let mut v = Obj::ctor(0, [cv, value, hints, all], 1);
    v.set_scalar_field::<u8>(4, 0, safety);
    v
}

/// The `DefinitionSafety` of the definition `c` as [`definition_val`] takes it.
fn definition_safety(c: &crate::env::Const) -> u8 {
    match c.kind {
        _ if c.unsafe_ => 0,
        Kind::Def { partial: true, .. } => 2,
        _ => 1,
    }
}

/// The Lean `ConstantInfo` of an engine constant, borrowed from the cache, which holds a reference until the module changes.
/// The `ConstantInfo` of the module's constant `n` as the constant index has it. A Lean environment's view of the
/// module's constants is its own (its bindings), not the engine's for the native work running (`Meta::branch_view`).
fn constant_info<C: Core>(h: &mut H<C>, n: Name) -> Option<State> {
    constant_info_in::<C, false>(h, n)
}

fn constant_info_in<C: Core, const KERNEL: bool>(h: &mut H<C>, n: Name) -> Option<State> {
    let viewing = h.elab_held().m.suspend_branch_view();
    let o = indexed_constant_info::<C, KERNEL>(h, n);
    h.elab_held().m.resume_branch_view(viewing);
    o
}

fn indexed_constant_info<C: Core, const KERNEL: bool>(h: &mut H<C>, n: Name) -> Option<State> {
    // The engine's lookup decides visibility (the hidden target) on every access; the caches only keep objects. An
    // auxiliary declaration's version is its kind and terms.
    let resolve: fn(&C, Name) -> Option<Resolved<'_>> = if KERNEL { C::resolve_kernel } else { C::resolve };
    // The runtime stays held while the lookup reads the engine and the caches through shared borrows.
    h.elab_held();
    let aux = match resolve(&h.elab_ref().m, n)? {
        Resolved::Indexed { i, axiom } => {
            // The kernel never received an asynchronous theorem whose `commitConst` was never reached.
            if KERNEL && h.elab_ref().m.is_commit_abandoned(i) {
                return None;
            }
            if let Some((c, _)) = h.exts.preliminary_consts.get(&i) {
                return Some(c.clone());
            }
            return indexed_info(h, i, axiom);
        }
        Resolved::Aux(c) => {
            let version = ConstVersion::of(c);
            if let Some((_, o)) = h.exts.consts.get(&n.0).filter(|(v, _)| *v == version) {
                return Some(o.clone());
            }
            (version, c.clone())
        }
    };
    let (version, c) = aux;
    let o = State::from(encode_constant_info(h, &c)?);
    // Auxiliary constants may contain handles of the current declaration; their cache is released before those
    // handles are invalidated.
    h.exts.consts.insert(n.0, (version, o.clone()));
    Some(o)
}

/// The `ConstantInfo` of the `i`-th constant, or of its axiom form, from the cache that every reader of that version and
/// form shares (`find?`, `moduleData.constants`): an index and form identify an immutable version.
fn indexed_info<C: Core>(h: &mut H<C>, i: usize, axiom: bool) -> Option<State> {
    if let Some(o) = h.exts.imported_consts.get(&(i, axiom)) {
        return Some(o.clone());
    }
    let mark = h.elab_held().m.import_work_begin();
    let o = match h.elab_ref().m.env().unmaterialized_source(i) {
        // Not decoded yet: the record's header with both its type and any definition/opaque value as lazy roots
        // ([`super::lazy_value`]), so scans that reject a constant never decode its type expression.
        Some(source) => {
            let (c, ty_node, node) = { let e = &h.elab_ref().m; e.env().decode_lazy_shell(e.st_ref(), source) };
            let c = if axiom { c.exported_axiom() } else { c };
            let ty = super::lazy_value::make(h, (source.0, ty_node), super::lazy_value::TYPE);
            let value = match node {
                _ if axiom => None,
                Some(node) => {
                    let kind = if matches!(c.kind, Kind::Opaque { .. }) { super::lazy_value::OPAQUE } else { super::lazy_value::DEFINITION };
                    Some(super::lazy_value::make(h, (source.0, node), kind))
                }
                None => c.eager_value().map(|v| expr(h, v).erase()),
            };
            encode_constant_terms(h, &c, ty, value)
        }
        None => {
            let m = &h.elab_ref().m;
            let c = m.env().at(m.st_ref(), i);
            let c = if axiom { c.exported_axiom() } else { c.clone() };
            encode_constant_info(h, &c)
        }
    };
    h.elab_held().m.import_work_end(mark);
    let o = State::from(o?);
    if h.elab_ref().m.env().stable_slot(i) {
        h.exts.imported_consts.insert((i, axiom), o.clone());
    }
    Some(o)
}

/// The version of a constant a cached `ConstantInfo` encodes: its kind, type and value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstVersion {
    kind: usize,
    ty: crate::expr::Expr,
    value: Option<(u32, u32)>,
}

impl ConstVersion {
    fn of(c: &crate::env::Const) -> Self {
        ConstVersion { kind: constant_kind(&c.kind), ty: c.ty, value: c.value_identity() }
    }
}

fn missing_proof() -> Trap { Trap("proof requires its command owner".into()) }

fn encode_constant_info<C: Core>(h: &mut H<C>, c: &Const) -> Option<Obj> {
    let ty = expr(h, c.ty).erase();
    let value = match &c.kind {
        Kind::Thm { value: v @ crate::env::LazyExpr::Pending(_), .. } => h.elab_ref().m.thm_value(v),
        _ => c.eager_value(),
    };
    let value = value.map(|v| expr(h, v).erase());
    encode_constant_terms(h, c, ty, value)
}

pub(super) fn preliminary_constant<C: Core>(rt: &mut Rt<H<C>>, c: &Const) -> R<State> {
    super::proof_worker::Owners::demand(rt, c.name, false)?;
    let val = { let m = &rt.elab().m; m.env().value(m.st_ref(), c) };
    let (ty, value) = super::info::preliminary_terms(rt, c.ty, val)?;
    Ok(State::from(encode_constant_terms(&mut rt.host, c, ty.into_obj(), value.map(State::into_obj)).ok_or_else(missing_proof)?))
}

pub(super) fn retain_preliminary<C: Core>(rt: &mut Rt<H<C>>, n: Name, info: State, exported: Exported) {
    let i = rt.elab().m.env().index_of(n).expect("installed preliminary constant");
    rt.host.exts.preliminary_consts.insert(i, (info, exported));
}

/// An interrupted theorem supplies a signature but no ConstantInfo
/// until its owner resumes it. Only a mapped theorem has a lazy root.
fn encode_constant_terms<C: Core>(h: &mut H<C>, c: &Const, ty: Obj, value: Option<Obj>) -> Option<Obj> {
    let name = super::syntax::lean_name_owned(h, c.name).erase();
    let lps = names(h, &c.lparams);
    let cv = Obj::ctor(0, [name, lps, ty], 0);
    let all1 = |h: &mut H<C>| names(h, c.all());
    let (tag, val) = match &c.kind {
        Kind::Axiom => {
            let mut v = Obj::ctor(0, [cv], 1);
            v.set_scalar_field::<u8>(1, 0, c.unsafe_ as u8);
            (0, v)
        }
        Kind::Def { hints, .. } => {
            let all = all1(h);
            (1, definition_val(cv, value.expect("a definition's value"), *hints, all, definition_safety(c)))
        }
        Kind::Thm { value: thm_val, .. } => match value {
            Some(v) => (2, Obj::ctor(0, [cv, v, all1(h)], 0)),
            // A lazy proof: a lazy value root in the real `TheoremVal`.
            None => {
                let source = thm_val.source()?;
                let root = super::lazy_value::make(h, source, super::lazy_value::THEOREM);
                (2, Obj::ctor(0, [cv, root, all1(h)], 0))
            }
        },
        Kind::Opaque { .. } => {
            let mut v = Obj::ctor(0, [cv, value.expect("an opaque constant's value"), all1(h)], 1);
            v.set_scalar_field::<u8>(3, 0, c.unsafe_ as u8);
            (3, v)
        }
        Kind::Quot(k) => {
            let mut v = Obj::ctor(0, [cv], 1);
            v.set_scalar_field::<u8>(1, 0, *k);
            (4, v)
        }
        Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
            let (all, ctors) = (names(h, all), names(h, ctors));
            let mut v = Obj::ctor(0, [cv, nat(*nparams), nat(*nindices), all, ctors, nat(*nnested)], 3);
            v.set_scalar_field::<u8>(6, 0, *is_rec as u8);
            v.set_scalar_field::<u8>(6, 1, c.unsafe_ as u8);
            v.set_scalar_field::<u8>(6, 2, *reflexive as u8);
            (5, v)
        }
        Kind::Ctor { induct, cidx, nparams, nfields } => {
            let induct = super::syntax::lean_name_owned(h, *induct).erase();
            let mut v = Obj::ctor(0, [cv, induct, nat(*cidx), nat(*nparams), nat(*nfields)], 1);
            v.set_scalar_field::<u8>(5, 0, c.unsafe_ as u8);
            (6, v)
        }
        Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
            let rules: Vec<Obj> = rules.iter().map(|r| {
                let ctor = super::syntax::lean_name_owned(h, r.ctor).erase();
                Obj::ctor(0, [ctor, nat(r.nfields), expr(h, r.rhs).erase()], 0)
            }).collect();
            let all = names(h, all);
            let mut v = Obj::ctor(0, [cv, all, nat(*nparams), nat(*nindices), nat(*nmotives), nat(*nminors), Obj::list(rules.into_iter())], 2);
            v.set_scalar_field::<u8>(7, 0, *k as u8);
            v.set_scalar_field::<u8>(7, 1, c.unsafe_ as u8);
            (7, v)
        }
    };
    Some(Obj::ctor(tag, [val], 0))
}

/// An environment (borrowed), checked once ([`Env::of`]) to be an `Environment` (13 fields, a base of two kernel
/// environments) or a `Kernel.Environment` (8 fields): what it holds is read through its kernel environment's view.
#[derive(Clone, Copy)]
pub(super) struct Env<'a> {
    env: Ref<'a>,
    kernel: Ref<'a>,
}

const _: () = assert!(std::mem::size_of::<Env<'_>>() == 16);

impl<'a> Env<'a> {
    /// `env`, checked to be an environment: a primitive that hands Lean code something else where it expects one (a
    /// `BaseIO` result wrapped in `EST.Out`, say) traps at the next lookup instead of corrupting later ones.
    #[inline(always)]
    pub(super) fn of(env: Ref<'a>) -> R<Self> {
        let shaped = |o: Ref<'_>, n: usize| !o.is_scalar() && o.tag() == 0 && o.num_objs() == n;
        if shaped(env, 13) {
            let base = env.field(0);
            if shaped(base, 2) && shaped(base.field(1), 8) && shaped(base.field(0), 8) {
                return Ok(Env { env, kernel: base.field(0) });
            }
        } else if shaped(env, 8) {
            return Ok(Env { env, kernel: env });
        }
        trap("an environment that is not an Environment object")
    }
    /// `env`, an environment where Lean code's types say it holds one, for a reader that cannot trap (a `with_value`
    /// closure): a misuse (a panic) otherwise, as reading a field it does not have is. Code that can trap uses [`Env::of`].
    #[track_caller]
    #[inline(always)]
    pub(super) fn lean(env: Ref<'a>) -> Self {
        Env::of(env).unwrap_or_else(|_| panic!("an environment Lean code holds is not one"))
    }
    /// `env` when it is the environment `checked` holds, which [`Env::of`] checked: no check of its own.
    #[inline(always)]
    fn of_checked(env: Ref<'a>, checked: &CheckedEnvironment) -> Option<Self> {
        if !checked.object.ref_handle().same(env) { return None; }
        let kernel = if env.same(checked.kernel.ref_handle()) { env } else { env.field(0).field(0) };
        Some(Env { env, kernel })
    }
    /// `env`, reusing `rt.host.exts.checked_env` when it is the same object, else checking it with [`Env::of`].
    #[inline(always)]
    pub(super) fn resolve<C: Core>(rt: &Rt<H<C>>, env: Ref<'a>) -> R<Self> {
        if let Some(checked) = &rt.host.exts.checked_env
            && let Some(e) = Self::of_checked(env, checked)
        {
            return Ok(e);
        }
        Self::of(env)
    }
    /// The environment itself.
    #[inline(always)]
    pub(super) fn get(self) -> Ref<'a> { self.env }
    /// Its kernel environment: itself for a `Kernel.Environment`, else its base's first.
    #[inline(always)]
    pub(super) fn kernel(self) -> Ref<'a> { self.kernel }
    /// Whether it is an `Environment`, not a bare `Kernel.Environment`.
    #[inline(always)]
    pub(super) fn full(self) -> bool { !self.env.same(self.kernel) }
    /// Its constants: its kernel environment's.
    #[inline(always)]
    pub(super) fn constants(self) -> Ref<'a> { self.kernel.field(0) }
    /// Its extension states.
    #[inline(always)]
    pub(super) fn exts(self) -> Ref<'a> { self.kernel.field(3) }
    /// Whether its constants use the engine's map.
    #[inline(always)]
    pub(super) fn engine(self) -> bool { self.constants().external::<Constants>().is_some() }
    /// The epoch of its constants.
    #[inline]
    pub(super) fn epoch(self) -> usize { realize::epoch(constants_data(self.constants())) }
    /// The realization scope of its constants.
    #[inline]
    pub(super) fn scope(self) -> usize { realize::scope_of(constants_data(self.constants())) }
    /// Whether it elaborates for export (`Environment.isExporting`); a kernel environment does not.
    #[inline(always)]
    pub(super) fn exporting(self) -> bool { self.full() && self.env.scalar_field::<u8>(13, 0) != 0 }
    /// Whether it is recording dependencies (`Environment.isRecordingDeps`); a kernel environment does not.
    #[inline(always)]
    pub(super) fn is_recording_deps(self) -> bool { self.full() && self.env.scalar_field::<u8>(13, 1) != 0 }
    /// Whether this environment uses Lean's module system.
    pub(super) fn is_module(self) -> bool {
        self.kernel.downcast::<lean::KernelEnvironment>().expect("resolved kernel environment").header().is_module()
    }
}

/// The extension states of the checked kernel environment of `env` (borrowed), waiting for it.
fn checked_exts<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Obj> {
    let task = env.field(2);
    if let Some(kernel) = task.task_result() {
        return Ok(kernel.field(3).to_owned());
    }
    let kernel = lean_rt::calls::task_get(rt, Erased, task.to_owned())?;
    Ok(kernel.borrow().field(3).to_owned())
}

/// The extension version of the checked kernel environment of `env` (borrowed) without cloning the extensions object.
#[inline(always)]
fn checked_exts_version<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<usize> {
    let task = env.field(2);
    if let Some(kernel) = task.task_result() {
        return exts_version(kernel.field(3));
    }
    let kernel = lean_rt::calls::task_get(rt, Erased, task.to_owned())?;
    exts_version(kernel.borrow().field(3))
}

/// Carry completed synchronous and asynchronous extension changes across a native command boundary,
/// retaining the current branch's local extension states.
pub(super) fn completed_environment<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>) -> R<Obj> {
    let cv = checked_exts_version(rt, env.get())?;
    let v = exts_version(env.exts())?;
    if cv == v || cv == 0 { return Ok(env.get().to_owned()); }
    let cv0 = checked_exts_version(rt, env0)?;
    for version in [v, cv, cv0] { sync_version(rt, version)?; }
    let mut states = realize::version_states(rt, v);
    let mut changed = false;
    for (i, s) in realize::version_states(rt, cv) {
        if rt.host.exts.checked_extensions.contains(&i) && states.get(&i) != Some(&s)
            && realize::version_state(rt, cv0, i).as_ref() != Some(&s) {
            states.insert(i, s);
            changed = true;
        }
    }
    if !changed { return Ok(env.get().to_owned()); }
    let scope = realize::extension_scope(rt, v);
    let exts = rt.host.exts.push_version(states, scope);
    let base = env.get().field(0);
    let kernel = replace_field(base.field(0), 3, exts);
    Ok(replace_field(env.get(), 0, replace_field(base, 0, kernel)))
}


/// Whether Lean code's elaboration in `env` (borrowed) runs on the native elaborator: in an environment of the build's
/// own, not of an import root a running program's `importModules` made, which its own Lean frontend elaborates in.
pub(super) fn elaborates_natively<C: Core>(rt: &Rt<H<C>>, env: Env<'_>) -> bool {
    env.engine() && !realize::in_import_root(rt, env.scope())
}


impl Exts {
    /// The view that hides nothing, shared: for an environment whose constants are not the engine's map, or one that
    /// sees every binding.
    pub(super) fn none_hidden(&self) -> crate::meta::BranchView {
        self.added_at.none_hidden.clone()
    }

    /// The newest constants epoch, of any branch: whether work made epochs, never the parent of one. Native work
    /// extends the current epoch (`current_epoch`), the one the environment it works in sees.
    pub fn newest_epoch(&self) -> usize {
        self.epochs.last()
    }

    /// The constants of the module bound at epochs that environments at `seen` do not see. From the latest answer for
    /// an epoch `seen` sees (an ancestor's, whose hidden constants are the candidates), and the bindings made since:
    /// what a branch binds is checked once, not again for each of its descendants.
    fn hidden_from(&mut self, seen: usize) -> crate::meta::BranchView {
        let len = self.added_at.log.len();
        let (by, made) = self.added_at.seen_by;
        // Lean code going on in the environment that saw every binding last, or in the one of the previous call.
        if seen == by && made == len {
            return self.added_at.none_hidden.clone();
        }
        if let Some((last, last_len, h)) = &self.added_at.last_hidden && *last == seen && *last_len == len {
            return h.clone();
        }
        let h = self.hidden_after_lookups(seen, len, by, made);
        self.added_at.last_hidden = Some((seen, len, h.clone()));
        h
    }

    fn hidden_after_lookups(&mut self, seen: usize, len: usize, by: usize, made: usize) -> crate::meta::BranchView {
        const KEPT: usize = 8;
        let sees_all_by = self.epochs.sees(seen, by);
        // Environments that see every binding: most of them, Lean code going on from where it was.
        if sees_all_by && made == len {
            return self.added_at.none_hidden.clone();
        }
        if let Some(h) = self.added_at.hidden.iter().find(|h| h.0 == seen && h.1 == len) {
            return h.2.clone();
        }
        let mut base = sees_all_by.then(|| (made, self.added_at.none_hidden.clone()));
        for h in &self.added_at.hidden {
            if h.1 <= len && base.as_ref().is_none_or(|b| h.1 > b.0) && self.epochs.sees(seen, h.0) {
                base = Some((h.1, h.2.clone()));
            }
        }
        // A name whose binding environments at `seen` do not see: not found, or found as the earlier installation of the
        // binding it supersedes that they see.
        let mut hidden = rustc_hash::FxHashMap::default();
        let view = |n: u32, exts: &Self| -> Option<Option<u32>> {
            let head = exts.added_at.get(&n)?;
            if exts.epochs.sees(seen, head.epoch) { return None; }
            match head.seen_by(&exts.epochs, seen) {
                Some(earlier) if earlier.installation == head.installation => None,
                Some(earlier) => Some(earlier.installation),
                None => Some(None),
            }
        };
        let from = match base {
            Some((from, candidates)) => {
                hidden.extend(candidates.keys().filter_map(|&n| view(n.0, self).map(|v| (n, v))));
                from
            }
            None => {
                hidden.extend(self.added_at.map.keys().filter_map(|&n| view(n, self).map(|v| (Name(n), v))));
                len
            }
        };
        for i in from..len {
            let n = self.added_at.log[i].1;
            if let Some(v) = view(n, self) { hidden.insert(Name(n), v); }
        }
        if hidden.is_empty() {
            self.added_at.seen_by = (seen, len);
            return self.added_at.none_hidden.clone();
        }
        let hidden = crate::meta::BranchView::new(hidden);
        if self.added_at.hidden.len() == KEPT { self.added_at.hidden.remove(0); }
        self.added_at.hidden.push((seen, len, hidden.clone()));
        hidden
    }

    /// Whether an environment at constants epoch `seen` sees what was added at epoch `added`.
    fn sees_epoch(&self, seen: usize, added: usize) -> bool {
        self.epochs.sees(seen, added)
    }

    fn hidden_at(&self, consts: Ref<'_>, n: Name) -> bool {
        let map = constants_ref(consts);
        let binding = map.bindings.get(&n.0).or_else(|| self.added_at.get(&n.0));
        binding.is_some_and(|b| b.seen_by(&self.epochs, realize::epoch(map.epoch_scope)).is_none())
    }

    /// A new epoch, child of `parent`, binding `names` with their native installations.
    fn enter_constants_epoch(&mut self, module: Name, parent: usize, names: &[(Name, Option<u32>)]) -> usize {
        self.enter_constants_epoch_with_ownership(module, parent, names.iter().map(|&(name, at)| (name, true, at)))
    }

    fn enter_constants_epoch_with_ownership(&mut self, module: Name, parent: usize, names: impl IntoIterator<Item = (Name, bool, Option<u32>)>) -> usize {
        let epoch = self.epochs.enter(parent);
        for (n, owns_installation, installation) in names {
            let binding = match self.added_at.get(&n.0) {
                Some(b) if b.epoch == epoch || self.sees_epoch(parent, b.epoch) => continue,
                // A forwarded command can publish a declaration already installed by a nested frame. Both branches
                // refer to that installation until it is retracted.
                Some(b) if b.installation == installation && self.retired_bindings.get(&b.identity).is_none_or(|r| r.staged.is_none()) => b.on_branch(epoch),
                // A constant of a name another branch bound: its own installation, that branch's staying for it.
                Some(b) => b.superseded(epoch, owns_installation, installation),
                None => Binding { owns_installation, ..Binding::new(module, epoch, installation) },
            };
            self.added_at.insert(n.0, binding, epoch);
        }
        self.set_epoch(epoch);
        self.clear_envs();
        epoch
    }

    /// Make `epoch` the current constants epoch: native work runs and takes its records at it.
    fn set_epoch(&mut self, epoch: usize) {
        self.current_epoch = epoch;
        super::set_log_epoch(epoch);
    }

    /// Discard the bindings of module `module` after epoch `epoch0` that environments at `seen`, with constants
    /// `restored`, do not see, except those `keep` keeps: the installations that leave with them, by name, and the
    /// names kept. An earlier module's bindings stay: its constants are the module's imports, not its Lean code's.
    fn retract_unseen(&mut self, epoch0: usize, seen: usize, restored: &Constants, module: Name, keep: &dyn Fn(u32) -> bool) -> (Vec<(u32, Retracted)>, Vec<u32>) {
        let (changed, all_seen) = self.added_at.unseen(&self.epochs, epoch0, seen);
        if !changed.is_empty() {
            self.clear_envs();
        }
        let (kept, retract): (Vec<u32>, Vec<u32>) = changed.iter()
            .filter(|&&n| self.added_at.get(&n).is_none_or(|b| b.module == module))
            .partition(|&&n| keep(n));
        let retracted = retract.into_iter()
            .filter_map(|n| self.retract_binding(n, epoch0, restored).map(|b| (n, b))).collect();
        // A retracted binding gives way to the earlier one the environment has, or to one from `epoch0` or before.
        if all_seen && changed.iter().all(|n| self.added_at.get(n).is_none_or(|b| self.sees_epoch(seen, b.epoch))) {
            self.added_at.seen_by = (seen, self.added_at.log.len());
        }
        (retracted, kept)
    }

    /// Discard the binding introduced in this frame. Return the installation only when no
    /// earlier binding keeps it and the constants epoch machinery owns it.
    fn retract_binding(&mut self, n: u32, epoch0: usize, restored: &Constants) -> Option<Retracted> {
        let binding = self.added_at.remove(n).expect("a changed binding");
        let seen = realize::epoch(restored.epoch_scope);
        let kept = restored.bindings.get(&n).and_then(|b| b.seen_by(&self.epochs, seen))
            .or_else(|| binding.seen_by(&self.epochs, seen))
            .or_else(|| binding.before(epoch0)).cloned();
        if let Some(kept) = kept {
            self.added_at.insert(n, kept.clone(), self.newest_epoch());
            if !std::sync::Arc::ptr_eq(&kept.identity, &binding.identity)
                && let Some(pending) = self.retired_bindings.get(&kept.identity).and_then(|r| r.staged.clone())
            {
                return Some(Retracted::Staged(binding, pending));
            }
            // The environment has an earlier installation of the name: the module's constant is that one again.
            return (kept.installation != binding.installation).then_some(Retracted::Superseded(binding, kept.installation));
        }
        binding.owns_installation.then_some(Retracted::Gone(binding))
    }
}

/// `names` with the native index positions of their constants (`Binding::installation`).
fn installed<C: Core>(rt: &mut Rt<H<C>>, names: impl IntoIterator<Item = Name>) -> Vec<(Name, Option<u32>)> {
    let env = rt.elab().m.env();
    names.into_iter().map(|n| (n, env.index_of(n).map(|i| i as u32))).collect()
}

/// A binding `retract_binding` discarded: its installation leaves the module, or the earlier installation the
/// environment keeps (its native index position, when it has one) is the module's constant of the name again.
enum Retracted {
    Gone(Binding),
    Staged(Binding, Box<(usize, crate::elab::decl::AuxDecl)>),
    Superseded(Binding, Option<u32>),
}

/// Whether Lean code's environments have constant `n` of the module: an environment holds it when it sees its binding.
pub(super) fn bound<C: Core>(rt: &Rt<H<C>>, n: Name) -> bool {
    rt.host.exts.added_at.contains_key(&n.0)
}

/// Whether environment `env` does not see constant `n`: Lean code added it after `env` was made.
pub(super) fn hidden<C: Core>(rt: &Rt<H<C>>, env: Env<'_>, n: Name) -> bool {
    if rt.host.exts.hidden_at(env.constants(), n) { return true; }
    if !rt.host.has_elab() { return false; }
    let e = rt.host.elab_ref();
    let m = &e.m;
    (m.env().has_pending_theorems() && m.branch_installation(n).is_none()
        && m.proof_parent(n).is_some_and(|(p, _)| rt.host.exts.hidden_at(env.constants(), p)))
        || (env.scope() == 0 && e.hidden_by_realization(n))
}

/// Changing the local constants never changes the imported half of the map.
fn imported_projection(env: Env<'_>) -> State {
    if env.engine() { constants_ref(env.constants()).imported.clone() } else { State::of(env.constants().field(0)) }
}

/// `env` at constants epoch `epoch`: a copy whose kernel environment carries it.
fn with_epoch<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, epoch: usize) -> Obj {
    let imported = imported_projection(env);
    let extra = if env.engine() { constants_ref(env.constants()).extra.clone() } else { None };
    let consts = constants_object_with_extra(&rt.host.exts, realize::with_epoch_data(env, epoch), &rt.host.exts.added_at, imported, extra);
    with_env_constants(&mut rt.host.exts, rt.tasks.owner_id(), env.get(), consts)
}

fn with_env_constants(exts: &mut Exts, owner: usize, env: Ref<'_>, consts: Obj) -> Obj {
    with_env_kernel(exts, owner, env, |kernel| replace_field(kernel, 0, consts))
}

/// A copy of the constructor `o` (borrowed) with field `i` `value`, sharing its other fields.
fn replace_field(o: Ref<'_>, i: usize, value: Obj) -> Obj {
    let mut copy = o.copy_ctor();
    copy.set(i, value);
    copy
}

/// `env` with its kernel environment updated; new constants come with the collections of `asyncConstsMap` they make,
/// after those `env` had.
fn with_env_kernel(exts: &mut Exts, owner: usize, env: Ref<'_>, update: impl FnOnce(Ref<'_>) -> Obj) -> Obj {
    if env.num_objs() == 8 {
        return update(env);
    }
    let kenv0 = env.field(0).field(0);
    let kenv = update(kenv0);
    let base = Obj::ctor(0, [kenv.clone(), kenv.clone()], 0);
    let mut e = replace_field(env, 0, base);
    let consts = kenv.borrow().field(0);
    let map = (!consts.same(kenv0.field(0))).then(|| async_consts::async_consts_map(exts, consts, e.borrow().field(3)));
    e.set(2, Obj::completed_task(kenv, owner));
    if let Some(map) = map {
        e.set(3, map);
    }
    e
}

/// A `Core.State` reference Lean code lends, borrowed.
pub(super) type CoreRef<'a> = Ref<'a, lean_rt::view::StRef<lean_rt::views::CoreState>>;

/// A Lean state that holds an environment (`Core.State`, `Command.State`).
pub(super) trait EnvState: Sized + lean_rt::obj::Erasable {
    fn env_of(st: Ref<'_, Self>) -> Ref<'_>;
    fn with_env(st: Obj<Self>, env: Obj) -> Obj<Self>;
}

impl EnvState for lean_rt::views::CoreState {
    fn env_of(st: Ref<'_, Self>) -> Ref<'_> { st.env() }
    fn with_env(st: Obj<Self>, env: Obj) -> Obj<Self> {
        let mut st = st.into_mut();
        st.set_env(env);
        st.into_obj()
    }
}

impl EnvState for lean_rt::views::CommandState {
    fn env_of(st: Ref<'_, Self>) -> Ref<'_> { st.env() }
    fn with_env(st: Obj<Self>, env: Obj) -> Obj<Self> {
        let mut st = st.into_mut();
        st.set_env(env);
        st.into_obj()
    }
}

/// The constants epoch of the environment in the state `state`.
fn state_epoch<C: Core, S: EnvState>(rt: &Rt<H<C>>, state: Ref<'_, lean_rt::view::StRef<S>>) -> usize {
    state.with_value(rt, |st| Env::lean(S::env_of(st)).epoch())
}

/// Whether `state` is the Core state the native elaborator runs in.
fn is_running_state<C: Core>(rt: &Rt<H<C>>, state: CoreRef<'_>) -> bool {
    rt.host.core_state().is_some_and(|s| s.borrow().addr() == state.addr())
}

/// Lean code added the constants `names` (`addDecl`, `mkAuxTheorem`): a new constants epoch, the environment in the
/// Core state `state` at it, as Lean's `addDecl` sets the environment it adds to; the epoch at which the
/// environment has them.
pub fn added_constants<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], state: CoreRef<'_>) -> R<Option<usize>> {
    bind_constants(rt, names.iter().copied().map(|name| (name, true)), state)
}

/// Replay the constants and records of a memoized realization into the Lean caller's environment.
pub fn replayed_constants<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], state: CoreRef<'_>) -> R<()> {
    if names.is_empty() { return Ok(()); }
    let replays: Vec<_> = names.iter().copied().filter(|&n| {
        rt.elab().command.realized_by.get(&n).is_some_and(|r| !r.records.is_empty())
            && (rt.elab().command.held_realizations.contains_key(&n) || state.with_value(rt, |st| hidden(rt, Env::lean(st.env()), n)))
    }).collect();
    bind_constants(rt, names.iter().copied().map(|name| (name, false)), state)?;
    for &n in names {
        rt.elab().restore_realization(n);
    }
    if !replays.is_empty() {
        let layer = super::layers::enter(rt);
        for n in replays {
            rt.elab().copy_realization_records(n);
        }
        super::layers::leave_into(rt, layer, state)?;
    }
    Ok(())
}

/// The constants `names` of a memoized realization a native request found, in the Lean environment the native
/// elaborator works in: the Core state of the Lean code it runs for, else its current constants epoch, which a child
/// epoch binding the ones it does not see extends, as `realizeConst`'s replay binds them in its caller's.
pub(super) fn replayed_natively<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) -> R<()> {
    if let Some(state) = rt.host.core_state() {
        replayed_constants(rt, names, state.borrow())?;
        return Ok(());
    }
    for &n in names {
        rt.elab().restore_held_realization(n);
    }
    bind_replayed(rt, names);
    Ok(())
}

/// Give the current Lean environment a binding for each installation
/// replayed from a discarded branch. The binding on that branch stays live
/// for snapshots which still refer to it.
pub(super) fn bind_replayed<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) {
    let epoch = rt.host.exts.current_epoch;
    let exts = &rt.host.exts;
    let unseen: Vec<Name> = names.iter().copied()
        .filter(|n| exts.added_at.get(&n.0).is_some_and(|b| !exts.sees_epoch(epoch, b.epoch))).collect();
    if unseen.is_empty() { return; }
    let module = rt.elab().module;
    let installations = installed(rt, unseen);
    rt.host.exts.enter_constants_epoch_with_ownership(module, epoch, installations.into_iter().map(|(n, at)| (n, false, at)));
}

fn bind_constants<C: Core>(rt: &mut Rt<H<C>>, names: impl ExactSizeIterator<Item = (Name, bool)>, state: CoreRef<'_>) -> R<Option<usize>> {
    if names.len() == 0 {
        return Ok(None);
    }
    let parent = state_epoch(rt, state);
    let names: Vec<(Name, bool)> = names.collect();
    // The environment has them already (the native elaborator put them there for the same Lean code), at the
    // epochs of their bindings.
    let exts = &rt.host.exts;
    let bound: Option<Vec<usize>> = names.iter()
        .map(|(n, _)| exts.added_at.get(&n.0).filter(|b| exts.sees_epoch(parent, b.epoch)).map(|b| b.epoch)).collect();
    if let Some(epochs) = bound {
        return Ok(epochs.into_iter().max());
    }
    let module = rt.elab().module;
    let installations = installed(rt, names.iter().map(|&(n, _)| n));
    let names = names.into_iter().zip(installations).map(|((n, owns), (_, at))| (n, owns, at));
    let epoch = rt.host.exts.enter_constants_epoch_with_ownership(module, parent, names);
    set_state_epoch(rt, state, epoch)?;
    // The native elaborator goes on in the environment of the Core state it runs in, and so do the frames it enters.
    if is_running_state(rt, state) {
        let seen = state_epoch(rt, state);
        select_epoch(rt, seen);
    }
    Ok(Some(epoch))
}

/// The environment in the Core state reference `state` at constants epoch `epoch`.
fn set_state_epoch<C: Core, S: EnvState>(rt: &mut Rt<H<C>>, state: Ref<'_, lean_rt::view::StRef<S>>, epoch: usize) -> R<()> {
    update_state_environment(rt, state, |rt, env| with_epoch(rt, Env::lean(env), epoch))
}

/// The argument kinds of the congruence theorem `name` the native elaborator realized for Lean code, in `congrKindsExt`
/// of the Core state `state`'s environment.
pub(super) fn publish_congr_kinds<C: Core>(rt: &mut Rt<H<C>>, state: CoreRef<'_>, name: Name, kinds: &[crate::info::CongrArgKind]) -> R<()> {
    let n = super::syntax::lean_name_owned(&mut rt.host, name);
    let env = state.get_owned().borrow().env().to_owned();
    let already = {
        let checked = Env::resolve(rt, env.borrow())?;
        if checked.engine() && !lean_states(checked.exts()) {
            let p = match rt.host.exts.congr_kinds_ext {
                Some(p) => p,
                None => {
                    let f = rt.find_str("Lean.Meta.congrKindsExt").expect("congrKindsExt");
                    let p = rt.call_values(f, Vec::new())?.persist();
                    rt.host.exts.congr_kinds_ext = Some(p);
                    p
                }
            };
            let env_ext = p.field(0);
            let version = exts_version(checked.exts())?;
            let st = env_state(rt, env_ext, version, checked)?;
            let mut tree = st.ref_handle().field(1).downcast::<lean::TreeImpl<lean::Name, Any>>().map_err(Trap)?;
            let mut found = false;
            while let lean::TreeImplView::Inner(node) = tree.view() {
                match n.borrow().quick_cmp(node.k()) {
                    std::cmp::Ordering::Less => tree = node.l(),
                    std::cmp::Ordering::Greater => tree = node.r(),
                    std::cmp::Ordering::Equal => { found = true; break; }
                }
            }
            found
        } else {
            false
        }
    };
    if already {
        return Ok(());
    }
    let strings = Obj::<lean_rt::view::Array<lean_rt::view::Str>>::array_of(kinds.iter().map(|k| Obj::<lean_rt::view::Str>::string_of(k.as_str())));
    let out = lean_rt::calls::publish_congr_kinds(rt, env, n, strings, Erased)?;
    let env = super::io_value(rt, out, "Leap.publishCongrKinds")?;
    update_state_environment(rt, state, |_, _| env)
}

/// The state reference `state` with the environment `update` makes of its own (borrowed).
pub(super) fn update_state_environment<C: Core, S: EnvState>(rt: &mut Rt<H<C>>, state: Ref<'_, lean_rt::view::StRef<S>>,
    update: impl FnOnce(&mut Rt<H<C>>, Ref<'_>) -> Obj) -> R<()> {
    state.update_in_place(rt, |rt, st| {
        let env = update(rt, S::env_of(st.borrow()));
        Ok((S::with_env(st, env), ()))
    })
}

/// A Lean frame the native elaborator ran ended with environment `env` (borrowed, its `Out.env`).
pub(super) fn frame_ended<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>) -> R<()> {
    let checked = env;
    let seen = select_constants_epoch(rt, checked);
    if seen > rt.host.exts.frames_epoch {
        rt.host.exts.frames_epoch = seen;
    }
    // The Lean code the native elaborator runs the frame for shares its Core state: what the frame keeps is in that
    // state's environment from now on, which what the native elaborator adds next extends.
    if let Some(state) = rt.host.core_state() {
        adopt_constants(rt, state.borrow(), checked)?;
    }
    Ok(())
}

/// The Core state reference `state` with the constants of environment `env` (borrowed) when they extend its own:
/// the state shares the environment's constants, as Lean's environments are values.
fn adopt_constants<C: Core>(rt: &mut Rt<H<C>>, state: CoreRef<'_>, env: Env<'_>) -> R<()> {
    let (seen, own_scope) = state.with_value(rt, |st| (Env::lean(st.env()).epoch(), Env::lean(st.env()).scope()));
    let epoch = env.epoch();
    if !(epoch > seen && rt.host.exts.sees_epoch(epoch, seen)) {
        return Ok(());
    }
    if env.scope() != own_scope {
        return set_state_epoch(rt, state, epoch);
    }
    let consts = env.constants().to_owned();
    let owner = rt.tasks.owner_id();
    update_state_environment(rt, state, |rt, own| with_env_constants(&mut rt.host.exts, owner, own, consts))
}

/// The Lean caller with the Core state reference `state` sees the constants the Lean code of the frames the native
/// elaborator ran for it added, as the one `Core.State` they share in Lean (a `term_elab` adding a matcher, for
/// instance).
pub(super) fn adopt_frames_epoch<C: Core>(rt: &mut Rt<H<C>>, state: CoreRef<'_>) -> R<()> {
    adopt_epoch(rt, state, rt.host.exts.frames_epoch)
}

/// The Core state reference `state` at constants epoch `epoch` when that extends its environment's.
fn adopt_epoch<C: Core>(rt: &mut Rt<H<C>>, state: CoreRef<'_>, epoch: usize) -> R<()> {
    let seen = state_epoch(rt, state);
    if epoch > seen && rt.host.exts.sees_epoch(epoch, seen) {
        set_state_epoch(rt, state, epoch)?;
    }
    Ok(())
}

/// Select the constants branch of `env` for native work and any Lean frames it enters.
pub(super) fn select_constants_epoch<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>) -> usize {
    select_epoch(rt, env.epoch())
}

/// Select the constants branch of epoch `seen`.
fn select_epoch<C: Core>(rt: &mut Rt<H<C>>, seen: usize) -> usize {
    if rt.host.exts.current_epoch != seen {
        rt.host.exts.set_epoch(seen);
        rt.host.exts.clear_envs();
    }
    seen
}

/// The constants of the module that environment `env` (borrowed) does not see, but realizations: bound in
/// environments Lean code went back from, or in other branches.
pub(super) fn hidden_constants<C: Core>(rt: &mut Rt<H<C>>, seen: usize) -> crate::meta::BranchView {
    let hidden = rt.host.exts.hidden_from(seen);
    if hidden.is_empty() {
        return hidden;
    }
    // A realization lives in the context of the constant it was realized for: Lean memoizes it for every branch that
    // has that constant, and a request replays it into the caller's environment (`realize_const_in`). What the
    // realization paths register (equations, splitters, unfolding theorems) follows the installation of the
    // constant they are for.
    let realized = {
        let e = rt.elab();
        (e.command.realized_consts.len(), e.branch_realized.len(), e.command.async_realized.len(), e.command.realization_owners_generation, e.m.env().revision())
    };
    if let Some((of, count, view)) = &rt.host.exts.realized_view && std::sync::Arc::ptr_eq(of, &hidden) && *count == realized {
        return view.clone();
    }
    let e = rt.elab();
    let realization = |n: &Name| e.command.realized_consts.contains(n) || e.branch_realized.contains(n) || e.command.async_realized.contains(n);
    let installation = |n: Name| hidden.get(&n).copied().flatten().map(|i| i as usize).or_else(|| e.m.env().index_of(n));
    let owner_hidden = |n: &Name| e.realization_owner(*n, installation(*n)).is_some_and(|o| {
        let selected = hidden.get(&o.name).copied().unwrap_or_else(|| e.m.env().index_of(o.name).map(|i| i as u32));
        match o.installation {
            Some(i) => selected != Some(i),
            None => hidden.get(&o.name) == Some(&None),
        }
    });
    let of_hidden = hidden.keys()
        .flat_map(|o| e.command.realizations_of.get(o).map(|v| v.as_slice()).unwrap_or_default().iter().copied())
        .filter(|r| owner_hidden(r));
    let mut hidden_realizations = of_hidden.peekable();
    let view = if hidden.iter().any(|(n, v)| v.is_none() && realization(n) && !owner_hidden(n)) || hidden_realizations.peek().is_some() {
        let mut view: rustc_hash::FxHashMap<Name, Option<u32>> = hidden.iter()
            .filter(|(n, v)| v.is_some() || !realization(n) || owner_hidden(n)).map(|(&n, &v)| (n, v)).collect();
        for r in hidden_realizations { view.insert(r, None); }
        crate::meta::BranchView::new(view)
    } else {
        hidden.clone()
    };
    rt.host.exts.realized_view = Some((hidden, realized, view.clone()));
    view
}

/// The bindings of `names`, whose constants leave the module with the constants they were realized for: they leave the
/// meta layer's caches, environments that hold them keeping their constants.
pub fn retract_bindings<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) -> R<()> {
    for &n in names {
        let Some(binding) = rt.host.exts.added_at.remove(n.0) else { continue };
        rt.host.exts.clear_envs();
        retire_binding(rt, n, &binding, None)?;
    }
    Ok(())
}

/// The bindings of `names`, whose constants a branch that does not see them adds again: the meta layer's caches give
/// them up for the new installations, environments that hold the bindings keeping their constants. The bindings
/// stay, superseded where the new ones are bound (`Binding::superseded`).
pub fn supersede_bindings<C: Core>(rt: &mut Rt<H<C>>, names: &[Name]) -> R<()> {
    for &n in names {
        let Some(binding) = rt.host.exts.added_at.get(&n.0).cloned() else { continue };
        rt.host.exts.clear_envs();
        retire_binding(rt, n, &binding, None)?;
    }
    Ok(())
}

/// A branch retrying a staged addDecl replaces the earlier branch's pending publication.
/// Snapshots still see the earlier constant, and switching back restores its queue position.
fn supersede_staged<C: Core>(rt: &mut Rt<H<C>>, n: Name) -> R<()> {
    if !rt.elab().m.branch_hides(n) { return Ok(()); }
    let Some(binding) = rt.host.exts.added_at.get(&n.0).cloned() else { return Ok(()) };
    let pending = &mut rt.elab().aux_decls;
    let Some(index) = pending.iter().rposition(|d| d.name == n) else { return Ok(()) };
    let d = pending.extract_from(index, |d| d.name == n).next().unwrap();
    rt.elab().m.retract_pending_decide(&[n]);
    rt.host.exts.clear_envs();
    retire_binding(rt, n, &binding, Some(Box::new((index, d))))
}

/// Only the owner can promote handles into a permanent slot in place.
fn retain_forms<C: Core>(rt: &mut Rt<H<C>>, mut forms: [Option<State>; 2]) -> R<[Option<State>; 2]> {
    if rt.elab().m.st_ref().names.is_reader() {
        for value in forms.iter_mut().flatten() {
            *value = State::from(realize::owned(rt, value.ref_handle())?);
        }
    } else {
        let mut previous = Ref::scalar(0);
        for value in forms.iter().flatten() {
            super::handles::make_lasting(&mut rt.host, value.ref_handle(), previous)?;
            previous = value.ref_handle();
        }
    }
    Ok(forms)
}

/// The installation of `n`, whose binding `binding` left: the environments that hold the binding keep its constant.
fn retire_binding<C: Core>(
    rt: &mut Rt<H<C>>, n: Name, binding: &Binding, staged: Option<Box<(usize, crate::elab::decl::AuxDecl)>>,
) -> R<()> {
    if std::sync::Arc::strong_count(&binding.identity) > 1 && rt.host.exts.retired_bindings.get(&binding.identity).is_none() {
        super::proof_worker::Owners::demand(rt, n, false)?;
        let [private, public] = match binding.installation {
            Some(i) => retain_installed_constant(rt, i as usize)?,
            None => [constant_info(&mut rt.host, n), public_constant(&mut rt.host, n)],
        };
        let [private, public] = retain_forms(rt, [private, public])?;
        rt.host.exts.retired_bindings.keep(&binding.identity, RetiredConstant { forms: [private, public], staged });
    }
    rt.host.exts.public_axioms.remove(&n.0);
    rt.host.exts.consts.remove(&n.0);
    Ok(())
}

/// Capture the forms of the binding's installation, independent of provisional auxiliaries of the same name.
fn retain_installed_constant<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<[Option<State>; 2]> {
    let (constant, export) = {
        let m = rt.elab().m.engine();
        let c = m.env.at(&m.st, i).clone();
        let export = m.modules.as_ref().and_then(|modules| {
            modules.current.and_then(|module| modules.exported_form(module, i))
        }).unwrap_or(if m.st.names.is_private(c.name) { Exported::Absent } else { Exported::AsIs });
        (c, export)
    };
    let preliminary = rt.host.exts.preliminary_consts.get(&i);
    let private = match preliminary {
        Some((info, _)) => info.clone(),
        None => State::from(encode_constant_info(&mut rt.host, &constant).ok_or_else(missing_proof)?),
    };
    let public = match export {
        Exported::Absent => None,
        Exported::AsIs => Some(private.clone()),
        Exported::Axiom => {
            let axiom = constant.exported_axiom();
            Some(State::from(encode_constant_info(&mut rt.host, &axiom).ok_or_else(missing_proof)?))
        }
    };
    Ok([Some(private), public])
}

/// The constants Lean code added after constants epoch `epoch0` that environment `env` (borrowed), the one a command
/// ends with, does not see: the command dropped them with the environment it added them to (`withoutModifyingEnv`,
/// as `#eval` does with its `_eval`). They leave the meta layer's caches. Also the realizations among them, which
/// stay: Lean memoizes a realization for every branch, which replays it on demand.
pub fn dropped_constants<C: Core>(rt: &mut Rt<H<C>>, epoch0: usize, env: Env<'_>) -> R<Dropped> {
    let seen = select_constants_epoch(rt, env);
    if rt.host.exts.newest_epoch() == epoch0 {
        return Ok(Dropped::default());
    }
    let restored = constants_ref(env.constants());
    let realized = std::mem::take(&mut rt.elab().command.realized_consts);
    let module = rt.elab().module;
    let (retracted, held) = rt.host.exts.retract_unseen(epoch0, seen, restored, module, &|n| realized.contains(&Name(n)));
    rt.elab().command.realized_consts = realized;
    let mut dropped = Vec::new();
    let mut superseded = Vec::new();
    for (n, retracted) in retracted {
        match retracted {
            Retracted::Gone(binding) => {
                dropped.push(n);
                retire_binding(rt, Name(n), &binding, None)?;
            }
            Retracted::Staged(binding, pending) => {
                retire_binding(rt, Name(n), &binding, None)?;
                let (index, d) = *pending;
                let elab = rt.elab();
                elab.m.retract_pending_decide(&[d.name]);
                elab.aux_decls.extract_from(0, |a| a.name == d.name).for_each(drop);
                elab.install_queued_aux(&d);
                elab.aux_decls.splice_at(index, [d]);
            }
            Retracted::Superseded(binding, kept) => {
                retire_binding(rt, Name(n), &binding, None)?;
                superseded.push((Name(n), kept));
            }
        }
    }
    if !dropped.is_empty() && rt.trace_frames {
        let epoch = rt.host.exts.newest_epoch();
        let names = &rt.elab().m.st_ref().names;
        eprintln!("[env] dropped (epochs {epoch0}..{epoch} seen {seen}): {:?}", dropped.iter().map(|&n| names.display(Name(n))).collect::<Vec<_>>());
    }
    Ok(Dropped { gone: dropped.into_iter().map(Name).collect(), held: held.into_iter().map(Name).collect(), superseded })
}

/// What `dropped_constants` found Lean code dropped: constants that leave the module, realizations it holds, and names
/// whose constant is an earlier installation again (with its native index position, when it has one).
#[derive(Default)]
pub struct Dropped {
    pub gone: Vec<Name>,
    pub held: Vec<Name>,
    pub superseded: Vec<(Name, Option<u32>)>,
}

/// A nested native command shares its declaration environment with every Lean frame it enters.
/// Record the prefix at entry so a frame retains precisely the declarations published by then.
pub(super) fn with_forwarded_declarations<C: Core, T>(
    rt: &mut Rt<H<C>>, start: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<T> {
    let outer = rt.host.exts.forwarded_prefix.replace(start);
    let result = f(rt);
    if result.is_ok() { sync_forwarded_declarations(rt); }
    rt.host.exts.forwarded_prefix = outer;
    result
}

fn sync_forwarded_declarations<C: Core>(rt: &mut Rt<H<C>>) {
    let Some(from) = rt.host.exts.forwarded_prefix else { return };
    let elab = rt.elab();
    let module = elab.module;
    let end = elab.effects.consts.len();
    if from == end { return; }
    let names: Vec<_> = elab.effects.consts[from.min(end)..].iter().map(|c| c.name).collect();
    rt.host.exts.forwarded_prefix = Some(end);
    let current = rt.host.exts.current_epoch;
    if names.iter().any(|n| rt.host.exts.added_at.get(&n.0).is_none_or(|b| !rt.host.exts.sees_epoch(current, b.epoch))) {
        let names = installed(rt, names);
        rt.host.exts.enter_constants_epoch(module, current, &names);
    }
}

/// A command Lean code elaborated natively (the Lean caller's Command state reference `state_ref`) added constants
/// `names`, starting from the module's extension states `before`: a new constants epoch, at which the caller's
/// environment sees them, what Lean code added under the command and the extension states it left; an earlier
/// environment sees none of it ([`end_forwarded`]).
pub fn forwarded_effects<C: Core>(rt: &mut Rt<H<C>>, before: ForwardedStart, names: &[Name], states: State,
    state: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>) -> R<usize> {
    let parent = state.with_value(rt, |st| Env::lean(st.env()).epoch());
    let module = rt.elab().module;
    let current = rt.host.exts.current_epoch;
    let parent = if rt.host.exts.sees_epoch(current, parent) { current } else { parent };
    let names = installed(rt, names.iter().copied());
    let epoch = rt.host.exts.enter_constants_epoch(module, parent, &names);
    update_state_environment(rt, state, |rt, env| {
        let checked = Env::lean(env);
        let consts = constants_object_with_extra(&rt.host.exts, realize::with_epoch_data(checked, epoch), &rt.host.exts.added_at, imported_projection(checked), None);
        with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env, |kernel| {
            let mut kernel = replace_field(kernel, 0, consts);
            kernel.set(3, states.into_obj());
            kernel
        })
    })?;
    rt.host.exts.forwarded.push(Forwarded { epoch, start: before });
    Ok(epoch)
}

/// Use the caller's explicit extension states when a forwarded command runs Lean code.
pub(super) fn with_forwarded_extensions<C: Core, T>(
    rt: &mut Rt<H<C>>, states: State, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<(T, State)> {
    let outer = rt.host.exts.forwarded_exts.replace(states);
    rt.host.exts.clear_envs();
    let result = f(rt);
    let states = std::mem::replace(&mut rt.host.exts.forwarded_exts, outer).expect("forwarded extension states");
    rt.host.exts.clear_envs();
    result.map(|value| (value, states))
}

/// Run native elaboration in the caller's Core state reference `state`. Nested Lean code reads the caller's
/// extension states, and its changes go back to that same environment. The enclosing command decides which
/// environment it keeps, so changes made inside a discarded environment do not enter the module.
pub(super) fn with_caller_extensions<C: Core, T>(
    rt: &mut Rt<H<C>>, state: CoreRef<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<T> {
    let states = state.with_value(rt, |st| Env::of(st.env()).map(|e| State::of(e.exts())))?;
    let (value, states) = with_forwarded_extensions(rt, states, f)?;
    let changed = state.with_value(rt, |st| Env::of(st.env()).map(|e| e.exts()).map(|exts| !exts.same(states.ref_handle())))?;
    if changed {
        let owner = rt.tasks.owner_id();
        update_state_environment(rt, state, |rt, env| with_env_kernel(&mut rt.host.exts, owner, env, |kernel| replace_field(kernel, 3, states.into_obj())))?;
    }
    Ok(value)
}

/// A command Lean code elaborated natively: its constants epoch and the module's extension states before it.
struct Forwarded {
    epoch: usize,
    start: ForwardedStart,
}

/// The module's extension states before a command Lean code elaborates natively, with the scope changes they had
/// applied (the length of the scope log then, and how much of it each state had applied) and the states before the
/// record layers they had taken up.
pub struct ForwardedStart {
    base: ExtensionStates,
    applied: Shared<realize::Applied>,
    carried: Shared<rustc_hash::FxHashSet<usize>>,
    scope_log: usize,
    scope_seen: Shared<FxHashMap<usize, usize>>,
    layered_bases: Shared<FxHashMap<usize, (State, usize, usize)>>,
}

pub fn forwarded_start<C: Core>(rt: &Rt<H<C>>) -> ForwardedStart {
    let exts = &rt.host.exts;
    ForwardedStart { base: exts.base.clone(), applied: exts.applied.clone(), carried: exts.carried.clone(),
        scope_log: exts.scope_log.len(), scope_seen: exts.scope_seen.clone(),
        layered_bases: exts.layered_bases.clone() }
}

/// How many commands Lean code elaborated natively in the running Lean commands.
pub fn forwarded_mark<C: Core>(rt: &Rt<H<C>>) -> usize {
    rt.host.exts.forwarded.len()
}

/// A Lean command that started at `mark` ends with environment `env` (borrowed): the module's extension states go
/// back to those before the first command Lean code elaborated natively in it that `env` does not see (it went back
/// to an earlier environment: `withoutModifyingEnv`, a docstring's examples), and so do the scope changes, which
/// Lean's scoped extensions keep in the environment (`activateScoped` of an `open` the command elaborated).
pub fn end_forwarded<C: Core>(rt: &mut Rt<H<C>>, mark: usize, env: Env<'_>) {
    let seen = env.epoch();
    let exts = &mut rt.host.exts;
    let ended: Vec<Forwarded> = exts.forwarded.drain(mark..).collect();
    if let Some(f) = ended.into_iter().find(|f| !exts.sees_epoch(seen, f.epoch)) {
        let start = f.start;
        exts.base = start.base;
        exts.applied = start.applied;
        exts.carried = start.carried;
        if exts.scope_log.len() > start.scope_log {
            exts.scope_log.truncate(start.scope_log);
        }
        exts.scope_seen = start.scope_seen;
        // A state saved before a layer the command's work took up has that work's scope changes and records.
        exts.layered_bases = start.layered_bases;
        exts.clear_envs();
    }
}

/// A layer of its own for the records of native work Lean code entered.
pub(super) fn new_record_layer<C: Core>(rt: &mut Rt<H<C>>) -> RecordLayer {
    rt.host.exts.last_record_layer += 1;
    rt.host.exts.last_record_layer
}

/// The records of `layer` are in the Lean environments at constants epoch `epoch`.
pub(super) fn bind_record_layer_at<C: Core>(rt: &mut Rt<H<C>>, layer: RecordLayer, epoch: usize) {
    rt.host.exts.record_layers.bind(BoundRecordLayer { layer, epoch, caller: None, visible: true });
}

/// The record layers bound to Lean environments, and which of them the selected environment sees.
#[derive(Clone, Default)]
pub(super) struct RecordLayers {
    bound: Vec<BoundRecordLayer>,
    /// Constants epochs whose environments see exactly the visible layers: the one `layers::select_environment`
    /// selected all of them for, and those whose reads found nothing to change (`layers::select_for_read`). A read of
    /// another engine environment's states selects that one's first.
    pub(super) selected: Vec<usize>,
    /// While reads of other environments' states have changed the selection (`layers::select_for_read`), the
    /// selection the frames made, which the module's records take at the end of the command
    /// (`layers::restore_frame_selection`).
    pub(super) frame_selection: Option<(Vec<usize>, Vec<(RecordLayer, bool)>)>,
}

impl RecordLayers {
    /// A layer visible from now on, which the selected epochs do not see.
    fn bind(&mut self, layer: BoundRecordLayer) {
        self.bound.push(layer);
        self.selected.clear();
    }
}

/// A committed record layer and the Core state that can replace its environment while a frame is running.
#[derive(Clone)]
struct BoundRecordLayer {
    layer: RecordLayer,
    epoch: usize,
    caller: Option<State>,
    visible: bool,
}

/// Native work for the Lean caller with the Core state reference `state_ref` took records in `layer`: a new constants
/// epoch, at which the caller's environment holds them, as Lean code that adds entries makes a new environment.
pub(super) fn bind_record_layer<C: Core, S: EnvState>(rt: &mut Rt<H<C>>, layer: RecordLayer, state: Ref<'_, lean_rt::view::StRef<S>>) -> R<()> {
    let parent = state_epoch(rt, state);
    let module = rt.elab().module;
    let epoch = rt.host.exts.enter_constants_epoch(module, parent, &[]);
    set_state_epoch(rt, state, epoch)?;
    rt.host.exts.record_layers.bind(BoundRecordLayer { layer, epoch, caller: Some(State::of(state.erase())), visible: true });
    Ok(())
}

/// Changes in which record layers the selected environment sees, with the epochs that own them.
pub(super) fn select_record_layers<C: Core>(rt: &mut Rt<H<C>>, seen: usize, scope: super::layers::Selection) -> Vec<(RecordLayer, usize, bool)> {
    if rt.host.exts.record_layers.bound.is_empty() { return Vec::new(); }

    let exts = &mut rt.host.exts;
    let selected = |b: &BoundRecordLayer| match scope {
        super::layers::Selection::After(epoch) => b.epoch > epoch,
        super::layers::Selection::Caller(state) => b.caller.as_ref().is_some_and(|caller| caller.ref_handle().addr() == state),
    };
    let changed: Vec<_> = exts.record_layers.bound.iter().filter(|b| selected(b))
        .filter_map(|b| {
            let visible = exts.epochs.sees(seen, b.epoch);
            (visible != b.visible).then_some((b.layer, b.epoch, visible))
        }).collect();
    if !changed.is_empty() {
        for b in exts.record_layers.bound.iter_mut().filter(|b| selected(b)) {
            b.visible = exts.epochs.sees(seen, b.epoch);
        }
    }
    changed
}

/// Which record layers are visible.
pub(super) fn record_layer_visibility<C: Core>(rt: &Rt<H<C>>) -> Vec<(RecordLayer, bool)> {
    rt.host.exts.record_layers.bound.iter().map(|b| (b.layer, b.visible)).collect()
}

/// Changes that make the record layers in `visibility` visible as it says, with the epochs that own them.
pub(super) fn reselect_record_layers<C: Core>(rt: &mut Rt<H<C>>, visibility: &[(RecordLayer, bool)]) -> Vec<(RecordLayer, usize, bool)> {
    let mut changed = Vec::new();
    for b in rt.host.exts.record_layers.bound.iter_mut() {
        let Some(&(_, visible)) = visibility.iter().find(|&&(layer, _)| layer == b.layer) else { continue };
        if visible != b.visible {
            b.visible = visible;
            changed.push((b.layer, b.epoch, visible));
        }
    }
    changed
}

/// Rewind module extension states that have passed records whose layer selection changed.
pub(super) fn restore_layered_states<C: Core>(rt: &mut Rt<H<C>>, removed: &[std::sync::Arc<super::Logged>], resumed: &[std::sync::Arc<super::Logged>]) {
    if removed.is_empty() && resumed.is_empty() { return; }
    for c in rt.host.exts.pinned_catch_ups.values_mut() { c.with_records = None; }
    let exts = &mut rt.host.exts;
    if exts.layered_bases.is_empty() { return; }
    // A state can have passed a suspended record without ever encoding it.
    let earliest_resumed = resumed.iter().map(|r| r.id as usize).min();
    let mut names = FxHashSet::default();
    let mut entries = Vec::new();
    for rec in removed {
        let Some(es) = cached_record_entries(exts, rec) else { continue; };
        for k in 0..es.ref_handle().array_size() {
            names.insert(name_key(es.ref_handle().array_get(k).field(0)));
        }
        // The names stay theirs while the set holds them.
        entries.push(es);
    }
    let restored: Vec<_> = exts.layered_bases.iter()
        .filter(|(i, _)| exts.applied.get(i).is_some_and(|(p, taken)| {
            earliest_resumed.is_some_and(|id| id <= *taken) || names.contains(&name_key(p.ref_handle().field(1)))
        }))
        .map(|(&i, (s, n, seen))| (i, s.clone(), *n, *seen)).collect();
    if restored.is_empty() { return; }
    for (i, s, n, seen) in restored {
        let p = exts.applied.get(&i).expect("an extension taking the module's records").0.clone();
        exts.applied.insert(i, (p, n));
        exts.base.insert(i, s);
        exts.scope_seen.insert(i, seen);
    }
    exts.clear_envs();
}

/// The records of the layers made so far are the module's: no Lean code drops them any more.
pub(super) fn settle_record_layers<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    let exts = &mut rt.host.exts;
    exts.settled_record_layer = exts.last_record_layer;
    let suspended = exts.record_layers.bound.iter().any(|b| !b.visible);
    if !exts.record_layers.bound.is_empty() { exts.record_layers = Default::default(); }
    if !exts.layered_bases.is_empty() { exts.layered_bases = Default::default(); }
    exts.version_undo.clear();
    exts.purge_retired();
    suspended
}

/// A record that left the module's log, kept for environments that see its ownership epoch.
pub(super) struct Retired {
    record: std::sync::Arc<super::Logged>,
    epoch: usize,
    bound_to_layer: bool,
}

/// Keep the records `removed` for environments that see the epoch that owns each record.
fn retire_records(exts: &mut Exts, removed: impl IntoIterator<Item = Retired>) {
    for retired in removed {
        exts.retired.push(retired);
        exts.retired_revision += 1;
    }
    exts.purge_retired();
}

/// The records of layers the selected environment sees again.
pub(super) fn resume_retired_layers<C: Core>(rt: &mut Rt<H<C>>, selected: &[(RecordLayer, usize, bool)]) -> Vec<std::sync::Arc<super::Logged>> {
    let exts = &mut rt.host.exts;
    let restored: Vec<_> = exts.retired.extract_if(.., |r| {
        r.bound_to_layer && selected.contains(&(r.record.layer, r.epoch, true))
    }).map(|r| r.record).collect();
    if !restored.is_empty() {
        exts.retired_revision += 1;
        exts.retired_views.clear();
    }
    restored
}

/// A callback's records belong to the epoch at which it published its layer to Lean. Environments saved before
/// that publication see their own state.
pub(super) fn retire_dropped<C: Core>(rt: &mut Rt<H<C>>, removed: Vec<std::sync::Arc<super::Logged>>, layers: &[(RecordLayer, usize, bool)]) {
    let retired = removed.into_iter().map(|record| {
        let epoch = layers.iter().find(|&&(layer, _, visible)| layer == record.layer && !visible)
            .map(|&(_, epoch, _)| epoch).expect("a dropped layer's record");
        Retired { record, epoch, bound_to_layer: true }
    });
    retire_records(&mut rt.host.exts, retired);
}

/// A constants epoch of the module after the current one, for native work on a branch of its own.
pub(super) fn enter_branch<C: Core>(rt: &mut Rt<H<C>>) -> usize {
    let module = rt.elab().module;
    let current = rt.host.exts.current_epoch;
    rt.host.exts.enter_constants_epoch(module, current, &[])
}

/// The records `removed` that left the module's log as the native elaborator went back to a checkpoint, whose constants
/// epoch is the current one again: the environments at the epoch a record was taken at keep it, unless the current
/// epoch sees that epoch (it was taken before the epoch changed, where no environment tells the branches apart).
pub(super) fn retire_rolled_back(exts: &mut Exts, removed: Vec<std::sync::Arc<super::Logged>>) {
    let restored = exts.current_epoch;
    let retired: Vec<_> = removed.into_iter().filter(|r| !exts.sees_epoch(restored, r.epoch))
        .map(|record| Retired { epoch: record.epoch, record, bound_to_layer: false }).collect();
    retire_records(exts, retired);
}

impl Exts {
    /// Release the retired records and discarded constants no live constants object sees.
    fn purge_retired(&mut self) {
        if self.retired.is_empty() && self.discarded.is_empty() { return; }
        let mut live: Vec<usize> = self.live_epochs.borrow().keys().copied().collect();
        if let Some(local) = &self.reader_live_epochs {
            live.extend(local.borrow().keys().copied());
        }
        let epochs = &self.epochs;
        let seen = |e: usize| live.iter().any(|&l| epochs.sees(l, e));
        self.discarded.retain(|_, forms| {
            forms.retain(|&(e, _)| seen(e));
            !forms.is_empty()
        });
        let before = self.retired.len();
        self.retired.retain(|r| seen(r.epoch));
        if self.retired.len() != before {
            self.retired_revision += 1;
            self.retired_views.clear();
        }
    }
}

/// The state `s` the module's states give extension `i`, with the retired records an environment at constants epoch
/// `seen` sees added (each entry as `PersistentEnvExtension.addEntry` adds it): that environment keeps what it saw
/// when the records left the module's log. Shared by the environments at `seen` and made again only when `s` or the
/// retired records change.
fn retired_view<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: State, seen: usize) -> R<State> {
    if rt.host.exts.retired.is_empty() { return Ok(s); }
    let Some(p) = rt.host.exts.applied.get(&i).map(|(p, _)| p.clone()) else { return Ok(s) };
    let exts = &rt.host.exts;
    let revision = exts.retired_revision;
    if let Some((from, made, view)) = exts.retired_views.get(&(i, seen)) && *from == s && *made == revision {
        return Ok(view.clone());
    }
    let mut visible: Vec<std::sync::Arc<super::Logged>> = exts.retired.iter()
        .filter(|r| exts.sees_epoch(seen, r.epoch)).map(|r| r.record.clone()).collect();
    if visible.is_empty() {
        rt.host.exts.retired_views.insert((i, seen), (s.clone(), revision, s.clone()));
        return Ok(s);
    }
    visible.sort_by_key(|r| r.id);
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let st = add_record_entries(rt, &p, s.ref_handle().field(1).to_owned(), env_root.ref_handle(), &visible, None)?;
    let view = if st.borrow().same(s.ref_handle().field(1)) {
        s.clone()
    } else {
        State::from(Obj::ctor(0, [s.ref_handle().field(0).to_owned(), st], 0))
    };
    rt.host.exts.retired_views.insert((i, seen), (s.clone(), revision, view.clone()));
    Ok(view)
}

/// The state of extension `ext` (borrowed) at extension version `v` of environment `env` (borrowed): one the version
/// does not hold a state of its own for is the module's, with the retired records the environment's epoch sees.
fn env_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, v: usize, env: Env<'_>) -> R<State> {
    super::layers::select_for_read(rt, env).map_err(Trap)?;
    let (s, own) = state_of(rt, ext, v)?;
    if own || !env.engine() { return Ok(s); }
    retired_view(rt, ext_idx(ext), s, env.epoch())
}

pub(super) fn some(o: O) -> O {
    some_obj(State::adopt(o).into_obj()).into_raw()
}

/// `some o`.
pub(super) fn some_obj(o: Obj) -> Obj {
    Obj::ctor(1, [o], 0)
}

/// A constant retained across an isolated environment's temporary cache lifetime.
#[derive(Clone)]
pub(super) struct Constant(State);

impl Constant {
    /// Another reference to the `ConstantInfo` `o`.
    fn of(o: Ref<'_>) -> Self { Self(State::of(o)) }
    /// The constant, borrowed.
    fn ref_handle(&self) -> Ref<'_> { self.0.ref_handle() }
    pub(super) fn into_obj(self) -> Obj { self.0.into_obj() }
    /// The constant's `ConstantInfo`, owned.
    pub(super) fn into_info(self) -> Obj<lean::ConstantInfo> {
        self.ref_handle().downcast::<lean::ConstantInfo>().expect("a ConstantInfo").to_owned()
    }
}

impl From<State> for Constant {
    fn from(s: State) -> Self { Self(s) }
}

/// The version removed from the native index while this constants map was still alive.
/// Whether `consts` holds a retired or extra constant for `n` (without cloning its `State`).
#[inline]
fn has_retired_constant<C: Core>(rt: &Rt<H<C>>, consts: Ref<'_>, n: Name, public: bool) -> Option<bool> {
    let map = constants_ref(consts);
    if map.extra.is_none() && map.bindings.ptr_eq(&rt.host.exts.added_at) && rt.host.exts.discarded.is_empty() {
        return None;
    }
    if let Some(ci) = map.extra.as_ref().and_then(|e| e.get(&n.0)) {
        return Some(ci.0.is_some());
    }
    let seen = realize::epoch(map.epoch_scope);
    if !map.bindings.ptr_eq(&rt.host.exts.added_at)
        && let Some(binding) = map.bindings.get(&n.0).and_then(|b| b.seen_by(&rt.host.exts.epochs, seen))
        && let Some(RetiredConstant { forms, .. }) = rt.host.exts.retired_bindings.get(&binding.identity)
    {
        let m = &rt.host.elab_ref().m;
        if m.is_hidden(n) && m.find_kernel(n).is_none() { return Some(false); }
        return Some(forms[public as usize].is_some());
    }
    let exts = &rt.host.exts;
    let (_, forms) = exts.discarded.get(&n.0)?.iter().rev().find(|&&(e, _)| exts.sees_epoch(seen, e))?;
    Some(forms[public as usize].is_some())
}

fn retired_constant<C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'_>, n: Name, public: bool) -> Option<Option<State>> {
    let map = constants_ref(consts);
    if map.extra.is_none() && map.bindings.ptr_eq(&rt.host.exts.added_at) && rt.host.exts.discarded.is_empty() {
        return None;
    }
    if let Some(ci) = map.extra.as_ref().and_then(|e| e.get(&n.0)) {
        return Some(ci.0.as_ref().map(|o| State::of(o.borrow())));
    }
    let seen = realize::epoch(map.epoch_scope);
    if !map.bindings.ptr_eq(&rt.host.exts.added_at)
        && let Some(binding) = map.bindings.get(&n.0).and_then(|b| b.seen_by(&rt.host.exts.epochs, seen))
        && let Some(RetiredConstant { forms, .. }) = rt.host.exts.retired_bindings.get(&binding.identity)
    {
        let m = &rt.host.elab_ref().m;
        if m.is_hidden(n) && m.find_kernel(n).is_none() { return Some(None); }
        return Some(forms[public as usize].clone());
    }
    // A constant of a discarded branch the environment saw.
    let exts = &rt.host.exts;
    let (_, forms) = exts.discarded.get(&n.0)?.iter().rev().find(|&&(e, _)| exts.sees_epoch(seen, e))?;
    Some(forms[public as usize].clone())
}

/// A saved environment can see an earlier installation of this name. Check that installation's visibility.
fn kernel_only_binding<C: Core>(rt: &Rt<H<C>>, consts: Ref<'_>, n: Name) -> bool {
    let m = &rt.host.elab_ref().m;
    if !m.env().has_kernel_only() {
        return false;
    }
    let map = constants_ref(consts);
    let binding = map.bindings.get(&n.0).or_else(|| rt.host.exts.added_at.get(&n.0));
    binding.and_then(|b| b.seen_by(&rt.host.exts.epochs, realize::epoch(map.epoch_scope)))
        .and_then(|b| b.installation).is_some_and(|i| m.is_kernel_only(i as usize))
}

/// The constants `names` of a native branch at constants epoch `epoch` that the native elaborator discards (an
/// `example`'s, which Lean elaborates without modifying the environment): the environments that saw the branch keep
/// them, as they keep its records (`retire_rolled_back`). Runs while the branch's constants are still there.
pub(super) fn retire_discarded<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], epoch: usize) -> R<()> {
    for &n in names {
        super::proof_worker::Owners::demand(rt, n, false)?;
        let private = constant_info_in::<C, true>(&mut rt.host, n);
        let public = public_constant(&mut rt.host, n);
        let [private, public] = retain_forms(rt, [private, public])?;
        if private.is_some() || public.is_some() {
            rt.host.exts.discarded.entry(n.0).or_default().push((epoch, [private, public]));
        }
    }
    rt.host.exts.purge_retired();
    Ok(())
}

/// The generation of `FindMemo`'s entries made under the engine's current lookup state.
fn memo_generation<C: Core>(h: &mut H<C>) -> u64 {
    let (found, revision) = h.elab_ref().m.find_revision();
    if h.exts.find_memo.stamped(found, revision, &h.exts.added_at) {
        return h.exts.find_memo.generation;
    }
    let found = found.clone();
    let added_at = h.exts.added_at.map.clone();
    h.exts.find_memo.restamp(found, revision, added_at)
}

/// A retained constant, after this environment's visibility and hidden-target checks.
pub(super) fn lookup_constant<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>) -> R<Option<Constant>> {
    Ok(lookup_entry(rt, env, name)?.0)
}

/// Look up a constant in the caller's environment, retaining its typed view.
pub(super) fn lookup_constant_info<C: Core>(rt: &mut Rt<H<C>>, env: Ref, name: Ref<lean_rt::views::Name>) -> R<Option<Obj<lean_rt::views::ConstantInfo>>> {
    Ok(lookup_constant(rt, Env::of(env)?, name.erase())?.map(Constant::into_info))
}

/// Look up a constant as `Environment.find? (skipRealize := false)` does, including Lean-side `asyncConsts`
/// and the abandoned-async-theorem fallback (`Form::Info`).
pub(in crate::elab::lean_meta) fn find_constant_info<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref,
    name: Ref<lean_rt::views::Name>,
) -> R<Option<Obj<lean_rt::views::ConstantInfo>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => Some(checked),
        _ => {
            let checked = Env::of(env)?;
            (checked.engine() && !has_lean_async(checked)).then_some(checked)
        }
    };
    let opt = match checked_env {
        Some(checked) => find_constant(rt, checked, name.erase())?,
        None => lean_rt::calls::environment_find(rt, env.to_owned(), name.to_owned(), false)?.erase(),
    };
    let opt = opt.downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>().map_err(Trap)?;
    Ok(opt.borrow().get().map(|c| c.to_owned()))
}

#[inline(always)]
fn read_grind_constant<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_>, value: Option<Ref<'_>>) {
    if !rt.host.grind_simprocs.is_reading() {
        return;
    }
    read_grind_constant_slow(rt, name, value);
}

#[cold]
#[inline(never)]
fn read_grind_constant_slow<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_>, value: Option<Ref<'_>>) {
    let Ok(name) = name.downcast::<lean::Name>() else { return };
    let value = match value.map(|v| v.downcast::<lean::ConstantInfo>()) {
        Some(Ok(v)) => Some(v),
        Some(Err(_)) => return,
        None => None,
    };
    rt.host.grind_simprocs.read_constant(name, value);
}

/// `lookup_constant`, with the slot of the `FindMemo` entry that holds the constant now, if one does.
fn lookup_entry<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>) -> R<(Option<Constant>, Option<usize>)> {
    in_environments_view(rt, |rt| environment_entry(rt, env, name))
}

/// `f`, a lookup Lean code makes in an environment: the environment's bindings decide what of the module it sees, not
/// the engine's view for the native work running (`Meta::branch_view`).
#[inline(always)]
fn in_environments_view<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let viewing = rt.elab().m.suspend_branch_view();
    let r = f(rt);
    rt.elab().m.resume_branch_view(viewing);
    r
}

fn environment_entry<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>) -> R<(Option<Constant>, Option<usize>)> {
    if !env.engine() {
        let name = name.downcast::<lean::Name>().map_err(Trap)?.to_owned();
        let found = if !env.full() {
            lean_rt::calls::kernel_environment_find(rt, env.kernel().downcast::<lean::KernelEnvironment>().map_err(Trap)?.to_owned(), name)?
        } else {
            lean_rt::calls::environment_find(rt, env.get().to_owned(), name, false)?
        };
        return Ok((found.borrow().get().map(|c| Constant::of(c.erase())), None));
    }
    let id = env.scope();
    let consts = env.constants();
    if !env.full() {
        let value = constants_find(rt, consts, name)?;
        read_grind_constant(rt, name, value.as_ref().map(Constant::ref_handle));
        return Ok((value, None));
    }
    if constants_ref(consts).extra.is_some() {
        let n = super::syntax::native_name_ref(&mut rt.host, name);
        if let Some(ci) = extra_constant(consts, n) {
            read_grind_constant(rt, name, Some(ci.ref_handle()));
            return Ok((Some(Constant::from(ci)), None));
        }
    }
    let public = env.exporting();
    let current = id == 0 || rt.host.exts.realizations.active() == id;
    let memo = (current && !name.is_scalar()).then(|| {
        let generation = memo_generation(&mut rt.host);
        let bindings = &constants_ref(consts).bindings;
        (generation, rt.host.exts.find_memo.get(name, bindings, public, generation))
    });
    if let Some((_, Some(i))) = memo {
        let value = rt.host.exts.find_memo.entries[i].value.clone();
        if value.ref_handle().is_scalar() {
            read_grind_constant(rt, name, None);
            return Ok((None, None));
        }
        read_grind_constant(rt, name, Some(value.ref_handle()));
        return Ok((Some(Constant::from(value)), Some(i)));
    }
    let n = super::syntax::native_name_ref(&mut rt.host, name);
    // A frozen context other than the running one answers from its kept lookups, without forking its elaborator.
    let key = (!current).then(|| (id, env.epoch(), public, n.0));
    let kept = key.and_then(|k| rt.host.exts.realizations.lookup(k));
    let value = match kept {
        Some(v) => v,
        None => {
            let value = realize::with_environment(rt, env, |rt| {
                Ok(if kernel_only_binding(rt, consts, n) { None }
                    else if let Some(value) = retired_constant(rt, consts, n, public) { value }
                    else if hidden(rt, env, n) { None }
                    else {
                        super::proof_worker::Owners::demand(rt, n, public)?;
                        if public { public_constant(&mut rt.host, n) } else { constant_info(&mut rt.host, n) }
                    })
            })?;
            if let Some(k) = key {
                rt.host.exts.realizations.keep_lookup(k, value.clone());
            }
            value
        }
    };
    let mut slot = None;
    if let Some((generation, None)) = memo {
        let bindings = &constants_ref(consts).bindings;
        if !bindings.contains_key(&n.0) && !rt.host.exts.added_at.contains_key(&n.0)
            && !rt.host.exts.discarded.contains_key(&n.0)
            && memo_generation(&mut rt.host) == generation
        {
            match &value {
                Some(c) if rt.host.elab_ref().m.finds_imported(n) => {
                    slot = Some(rt.host.exts.find_memo.insert(name, bindings, public, generation, c.clone()));
                }
                None => {
                    rt.host.exts.find_memo.insert(name, bindings, public, generation, State::from(Obj::scalar(0)));
                }
                _ => {}
            }
        }
    }
    read_grind_constant(rt, name, value.as_ref().map(State::ref_handle));
    Ok((value.map(Constant::from), slot))
}

/// The object `form` of the constant `name` of `env` (both borrowed), or `none`: the one kept with the constant's
/// `FindMemo` entry, made first when missing.
fn find_form<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>, form: Form) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    in_environments_view(rt, |rt| {
        if env.engine() && env.full() && !name.is_scalar() {
            let id = env.scope();
            let consts = env.constants();
            if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
                let public = env.exporting();
                let generation = memo_generation(&mut rt.host);
                let bindings = &constants_ref(consts).bindings;
                if let Some(i) = rt.host.exts.find_memo.get(name, bindings, public, generation) {
                    let entry = &rt.host.exts.find_memo.entries[i];
                    if entry.value.ref_handle().is_scalar() {
                        if rt.host.grind_simprocs.is_reading() {
                            read_grind_constant_slow(rt, name, None);
                        }
                        return Ok(Obj::scalar(0));
                    }
                    if let Some(cached) = entry.forms[form as usize].as_ref() {
                        let cached = cached.clone();
                        if rt.host.grind_simprocs.is_reading() {
                            let v = entry.value.ref_handle().to_owned();
                            read_grind_constant_slow(rt, name, Some(v.borrow()));
                        }
                        return Ok(cached.into_obj());
                    }
                    let constant = Constant::from(entry.value.clone());
                    if rt.host.grind_simprocs.is_reading() {
                        read_grind_constant_slow(rt, name, Some(constant.ref_handle()));
                    }
                    let o = super::handles::uncounted(|| make_form(rt, constant, form));
                    rt.host.exts.find_memo.entries[i].forms[form as usize] = Some(State::from(o.clone()));
                    return Ok(o);
                }
                return find_form_miss(rt, env, consts, name, form, public, Some(generation));
            }
        }
        let (Some(constant), slot) = environment_entry(rt, env, name)? else { return Ok(Obj::scalar(0)) };
        if let Some(i) = slot && let Some(o) = rt.host.exts.find_memo.entries[i].forms[form as usize].clone() {
            return Ok(o.into_obj());
        }
        let o = if slot.is_some() {
            super::handles::uncounted(|| make_form(rt, constant, form))
        } else {
            make_form(rt, constant, form)
        };
        if let Some(i) = slot {
            rt.host.exts.find_memo.entries[i].forms[form as usize] = Some(State::from(o.clone()));
        }
        Ok(o)
    })
}

#[inline(always)]
fn make_form<C: Core>(rt: &Rt<H<C>>, constant: Constant, form: Form) -> Obj {
    match form {
        Form::Info => some_obj(constant.into_obj()),
        Form::Val => some_obj(constant_val(constant.ref_handle()).to_owned()),
        Form::Async => some_obj(async_constant_info(rt.tasks.owner_id(), &constant)),
    }
}

#[inline(never)]
fn find_form_miss<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Env<'_>,
    consts: Ref<'_>,
    name: Ref<'_>,
    form: Form,
    public: bool,
    generation: Option<u64>,
) -> R<Obj> {
    let n = super::syntax::native_name_ref(&mut rt.host, name);
    // Both getConstVal and findAsync? can return the committed
    // signature while the body is still being elaborated.
    if matches!(form, Form::Val | Form::Async) && !rt.host.grind_simprocs.is_reading()
        && rt.host.elab_ref().m.env().has_pending_theorems()
    {
        let signature = realize::with_environment(rt, env, |rt| {
            if kernel_only_binding(rt, consts, n) || retired_constant(rt, consts, n, public).is_some()
                || hidden(rt, env, n) { return Ok(None); }
            super::proof_worker::Owners::nested(rt, n)?;
            let m = &rt.host.elab_ref().m;
            if public && (!m.contains_public(n) || !m.has_exposed_body(n)) { return Ok(None); }
            let Some(Resolved::Indexed { i, axiom: false }) = m.resolve(n) else { return Ok(None); };
            Ok(m.env().pending_theorem(i).cloned())
        })?;
        if let Some(c) = signature {
            let name = super::syntax::lean_name_owned(&mut rt.host, c.name).erase();
            let lps = names(&mut rt.host, &c.lparams);
            let ty = expr(&mut rt.host, c.ty).erase();
            let sig = Obj::ctor(0, [name, lps, ty], 0);
            let result = if matches!(form, Form::Async) {
                helper_obj(rt, rt.host.fns.pending_theorem_info, [env.get().to_owned(), sig])?
            } else { sig };
            return Ok(some_obj(result));
        }
    }
    let value = realize::with_environment(rt, env, |rt| {
        Ok(if kernel_only_binding(rt, consts, n) { None }
            else if let Some(value) = retired_constant(rt, consts, n, public) { value }
            else if hidden(rt, env, n) { None }
            else {
                super::proof_worker::Owners::demand(rt, n, public)?;
                if public { public_constant(&mut rt.host, n) } else { constant_info(&mut rt.host, n) }
            })
    })?;
    let mut slot = None;
    if let Some(generation) = generation {
        let bindings = &constants_ref(consts).bindings;
        if !bindings.contains_key(&n.0) && !rt.host.exts.added_at.contains_key(&n.0)
            && !rt.host.exts.discarded.contains_key(&n.0)
            && memo_generation(&mut rt.host) == generation
        {
            match &value {
                Some(c) if rt.host.elab_ref().m.finds_imported(n) => {
                    slot = Some(rt.host.exts.find_memo.insert(name, bindings, public, generation, c.clone()));
                }
                None => {
                    rt.host.exts.find_memo.insert(name, bindings, public, generation, State::from(Obj::scalar(0)));
                }
                _ => {}
            }
        }
    }
    read_grind_constant(rt, name, value.as_ref().map(State::ref_handle));
    let Some(constant) = value.map(Constant::from) else { return Ok(Obj::scalar(0)) };
    // An asynchronous theorem whose `commitConst` was never reached: its signature stays, its full information is
    // `mkFallbackConstInfo`'s. The exported view (an axiom at the signature) and the signature need no full view.
    if !matches!(form, Form::Val) && !public && commit_abandoned(&rt.host, n) {
        let fallback = Constant::from(fallback_theorem_info(&mut rt.host, n));
        return Ok(match form {
            Form::Info => make_form(rt, fallback, Form::Info),
            _ => some_obj(abandoned_async_constant_info(rt.tasks.owner_id(), &constant, &fallback)),
        });
    }
    let o = if slot.is_some() {
        super::handles::uncounted(|| make_form(rt, constant, form))
    } else {
        make_form(rt, constant, form)
    };
    if let Some(i) = slot {
        rt.host.exts.find_memo.entries[i].forms[form as usize] = Some(State::from(o.clone()));
    }
    Ok(o)
}

/// `SMap.map₂` of the constants map at `epoch` (borrowed): the module's constants that Lean code at that epoch sees,
/// in the constants' own context (an environment after import, or a program's import root, has its own module), a
/// `PersistentHashMap` from name to `ConstantInfo`.
pub(super) fn module_constant_map<'a, C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'a>) -> R<Ref<'a>> {
    realize::with_constants(rt, consts, |rt| module_constant_map_in(rt, consts))
}

fn module_constant_map_in<'a, C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'a>) -> R<Ref<'a>> {
    let constants = constants_ref(consts);
    let revision = rt.elab().m.env().revision();
    let (made_at, addr) = constants.materialized.get();
    if made_at == revision && let Some(existing) = constants.cache.get(addr) { return Ok(existing); }
    let epoch = constants.epoch_scope;
    // Captured readers can carry distinct bindings or `extra` overlays at the same epoch.
    let cacheable = constants.extra.is_none() && constants.bindings.ptr_eq(&rt.host.exts.added_at);
    let module = rt.elab().module;
    if cacheable && let Some((m, e, r, o)) = &rt.host.exts.module_constant_map
        && *m == module.0 && *e == epoch && *r == revision
    {
        let kept = constants.cache.keep(o.clone().into_obj());
        constants.materialized.set((revision, kept.addr()));
        return Ok(kept);
    }
    let mut names = rt.elab().m.module_constants(module, true);
    // The native module index contains committed declarations. Lean's local map
    // also contains declarations retained by this snapshot of the command.
    let mut indexed: FxHashSet<_> = names.iter().copied().collect();
    names.extend(constants.bindings.iter().filter_map(|(&n, binding)| {
        let name = Name(n);
        (binding.module == module && indexed.insert(name)).then_some(name)
    }));
    if let Some(extra) = &constants.extra {
        names.extend(extra.keys().filter_map(|&n| {
            let name = Name(n);
            indexed.insert(name).then_some(name)
        }));
    }
    let find = |rt: &Rt<H<C>>, n: &str| rt.find_str(n).unwrap_or_else(|| panic!("{n}"));
    let (beq, hashable) = (lean_rt::calls::name_inst_beq(rt)?, lean_rt::calls::inst_hashable_name(rt)?);
    let insert = find(rt, "Lean.PersistentHashMap.insert._redArg");
    let mut map = lean_rt::calls::phm_empty(rt, Erased, Erased, beq.borrow(), hashable.borrow())?.erase();
    for n in names {
        let Some(ci) = constant_at(rt, consts, n)? else { continue };
        let key = super::syntax::lean_name_owned(&mut rt.host, n).erase();
        map = helper_obj(rt, insert, [beq.clone(), hashable.clone(), map, key, ci.into_obj()])?;
    }
    if cacheable {
        rt.host.exts.module_constant_map = Some((module.0, epoch, revision, State::of(map.borrow())));
    }
    let kept = constants.cache.keep(map);
    constants.materialized.set((revision, kept.addr()));
    Ok(kept)
}

/// Keep the same lazy `ConstMap.map₁` for kernels with the same imported module data, even
/// when their local constants or their realization scopes differ.
fn imported_consts_handle(exts: &Exts, data: Ref<'_>) -> State {
    let mut last = exts.imported_constant_map.borrow_mut();
    if let Some(map) = &*last
        && map.ref_handle().external::<ImportedConstsHandle>().unwrap().get().module_data.ref_handle().same(data)
    {
        return map.clone();
    }
    let handle = Obj::<lean_rt::containers::External<ImportedConstsHandle>>::new(ImportedConstsHandle {
        module_data: State::of(data),
        materialized: std::cell::OnceCell::new(),
    }).erase();
    let map = State::from(handle);
    *last = Some(map.clone());
    map
}

impl ImportedConstsHandle {
    /// Build the tree on projection or when a different module's engine is active.
    fn materialize<C: Core>(&self, rt: &mut Rt<H<C>>) -> R<Ref<'_, lean::ImportedConsts<lean::ConstantInfo>>> {
        if let Some(map) = self.materialized.get() { return Ok(map.borrow()); }
        let data = self.module_data.ref_handle().downcast::<lean_rt::view::Array<lean::ModuleData>>().map_err(Trap)?;
        let map = import_work(rt, |rt| {
            rt.with_imported_thunks(|rt| lean_rt::calls::imported_constant_map(rt, data.to_owned()))
        })?;
        // The global cache assumes that the imported environment lives for the process.
        // This tree and all of its answers live only as long as their projection.
        let map = replace_field(map.borrow().erase(), 0, some_obj(lookup_cache())).downcast().map_err(Trap)?;
        let _ = self.materialized.set(map);
        Ok(self.materialized.get().expect("materialized ImportedConsts").borrow())
    }
}

/// Names `contains` found: persistent ones by address, those Lean code built by their structure (retained), and the
/// latest found objects by address in a direct-mapped table (Lean code asks for the same name objects again and again).
/// Captured environments start with three empty caches. Allocate each on its first insertion.
#[derive(Clone, Default)]
pub struct Found(Option<Box<FoundNames>>);

#[derive(Clone)]
struct FoundNames {
    persistent: FxHashSet<usize>,
    /// Each name retained (8 B/bucket, keyed by `Name` hash/equality).
    built: hashbrown::HashTable<Obj<lean::Name>>,
    recent: [std::cell::Cell<usize>; 256],
}

#[inline(always)]
fn name_ref_hash(k: NameRef<'_>) -> u64 {
    use std::hash::BuildHasher as _;
    rustc_hash::FxBuildHasher.hash_one(k)
}

impl Default for FoundNames {
    fn default() -> Self {
        Self {
            persistent: Default::default(),
            built: Default::default(),
            recent: std::array::from_fn(|_| std::cell::Cell::new(0)),
        }
    }
}

impl FoundNames {
    #[inline]
    fn slot(&self, name: Ref<'_>) -> &std::cell::Cell<usize> {
        &self.recent[(name.addr() >> 4) & 255]
    }
}

impl Found {
    pub(super) fn is_empty(&self) -> bool {
        self.0.as_ref().is_none_or(|names| names.persistent.is_empty() && names.built.is_empty())
    }
    /// Whether `name` (borrowed) was found.
    #[inline(always)]
    pub(super) fn contains(&self, name: Ref<'_>) -> bool {
        let Some(names) = &self.0 else { return false };
        let slot = names.slot(name);
        if slot.get() == name.addr() {
            return true;
        }
        if name.is_persistent() {
            if names.persistent.contains(&name.addr()) {
                slot.set(name.addr());
                return true;
            }
            return false;
        }
        let key = NameRef::from_any(name);
        let Some(k) = names.built.find(name_ref_hash(key), |s| lean_rt::name::eq(s.borrow(), key.0)) else { return false; };
        // A built name equal to a retained one is another object: only the retained ones' addresses stay valid.
        if k.borrow().erase().same(name) {
            slot.set(name.addr());
        }
        true
    }
    /// Note `name` (borrowed) found.
    pub(super) fn insert(&mut self, name: Ref<'_>) {
        let names = self.0.get_or_insert_default();
        if name.is_persistent() {
            names.persistent.insert(name.addr());
            names.slot(name).set(name.addr());
        } else {
            let key = NameRef::from_any(name);
            let h = name_ref_hash(key);
            if let hashbrown::hash_table::Entry::Vacant(e) = names.built.entry(
                h,
                |s| lean_rt::name::eq(s.borrow(), key.0),
                |s| name_ref_hash(NameRef(s.borrow())),
            ) {
                e.insert(key.0.to_owned());
                names.slot(name).set(name.addr());
            }
        }
    }
    pub fn clear(&mut self) {
        let Some(names) = &mut self.0 else { return };
        names.persistent.clear();
        for slot in &names.recent { slot.set(0); }
        names.built.clear();
    }
}

/// Whether `env` (borrowed) is an `Environment` in its public scope (`isExporting`).
pub(super) fn exporting(env: Ref<'_>) -> bool {
    env.num_objs() == 13 && env.scalar_field::<u8>(13, 0) != 0
}

/// Constant `n` in the public environment (Lean's `addDecl` exports): absent when private, an axiom when its value is
/// not exposed (a theorem, or a definition elaborated outside the public scope).
fn public_constant<C: Core>(h: &mut H<C>, n: Name) -> Option<State> {
    let viewing = h.elab_held().m.suspend_branch_view();
    let o = indexed_public_constant(h, n);
    h.elab_held().m.resume_branch_view(viewing);
    o
}

/// `public_constant` as the constant index has it (`constant_info`).
fn indexed_public_constant<C: Core>(h: &mut H<C>, n: Name) -> Option<State> {
    let m = &h.elab_ref().m;
    if !m.contains_public(n) {
        return None;
    }
    if !h.exts.preliminary_consts.is_empty()
        && let Some(i) = m.env().index_of(n)
        && let Some((c, export)) = h.exts.preliminary_consts.get(&i)
    {
        if matches!(export, Exported::AsIs) { return Some(c.clone()); }
        if let Some(o) = h.exts.public_axioms.get(&n.0) { return Some(o.clone()); }
        let c = m.find(n)?.exported_axiom();
        let o = State::from(encode_constant_info(h, &c)?);
        h.exts.public_axioms.insert(n.0, o.clone());
        return Some(o);
    }
    if !m.find(n)?.has_value() || m.has_exposed_body(n) {
        return constant_info(h, n);
    }
    if let Some(o) = h.exts.public_axioms.get(&n.0) {
        return Some(o.clone());
    }
    let c = h.elab_held().m.find(n)?.exported_axiom();
    let o = State::from(encode_constant_info(h, &c)?);
    h.exts.public_axioms.insert(n.0, o.clone());
    Some(o)
}

/// Whether `env` has constants added to `asyncConstsMap` directly by Lean (e.g. `addConstAsync`).
#[inline]
fn has_lean_async(env: Env<'_>) -> bool {
    env.full() && !async_consts::reports_no_states(env)
}

pub(super) use compiler::{InlineDeclLookup, SimpDeclCacheEntry};

pub(super) fn simp_decl_cache_begin<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    phase: u8,
    small_threshold: u64,
) -> R<()> {
    let module = rt.elab().module;
    let exts_ver = exts_version(checked_env.exts())?;
    let checked_ver = checked_exts_version(rt, checked_env.get())?;
    let recording = checked_env.is_recording_deps();
    let env_key = (
        module,
        checked_env.epoch(),
        checked_env.scope(),
        exts_ver,
        checked_ver,
        checked_env.exporting(),
        recording,
    );
    let decl_key = (env_key, phase, small_threshold);
    let decl_hit = rt
        .host
        .exts
        .compiler_entries
        .simp_decl_cache_matches(decl_key)
        .is_some_and(|stamp| same_built_state_opt(rt, checked_env.get(), stamp));
    let env_hit = rt
        .host
        .exts
        .compiler_entries
        .simp_env_cache_matches(env_key)
        .is_some_and(|stamp| same_built_state_opt(rt, checked_env.get(), stamp));
    if !decl_hit {
        let stamp = try_built_state_stamp(rt, checked_env.get());
        rt.host.exts.compiler_entries.simp_decl_cache_reset(decl_key, stamp);
    }
    if !env_hit {
        let stamp = try_built_state_stamp(rt, checked_env.get());
        rt.host.exts.compiler_entries.simp_env_cache_reset(env_key, stamp);
    }
    Ok(())
}

pub(super) fn simp_decl_cache_get<C: Core>(
    rt: &Rt<H<C>>,
    name: Ref<'_, lean::Name>,
) -> Option<SimpDeclCacheEntry> {
    rt.host.exts.compiler_entries.simp_decl_cache_get(name).cloned()
}

pub(super) fn simp_decl_cache_insert<C: Core>(
    rt: &mut Rt<H<C>>,
    name: Obj<lean::Name>,
    entry: SimpDeclCacheEntry,
) {
    rt.host.exts.compiler_entries.simp_decl_cache_insert(name, entry);
}

pub(super) fn impl_by_cache_get<C: Core>(
    rt: &Rt<H<C>>,
    name: Ref<'_, lean::Name>,
) -> Option<Option<Obj<lean::Name>>> {
    rt.host.exts.compiler_entries.impl_by_cache_get(name)
}

pub(super) fn impl_by_cache_insert<C: Core>(
    rt: &mut Rt<H<C>>,
    name: Obj<lean::Name>,
    val: Option<Obj<lean::Name>>,
) {
    rt.host.exts.compiler_entries.impl_by_cache_insert(name, val);
}

pub(super) fn to_lcnf_flags_begin<C: Core>(rt: &mut Rt<H<C>>, checked_env: Env<'_>) -> R<()> {
    let module = rt.elab().module;
    let exts_ver = exts_version(checked_env.exts())?;
    let checked_ver = checked_exts_version(rt, checked_env.get())?;
    let key = (
        module,
        checked_env.epoch(),
        checked_env.scope(),
        exts_ver,
        checked_ver,
        checked_env.exporting(),
    );
    let hit = rt
        .host
        .exts
        .compiler_entries
        .to_lcnf_flags_matches(key)
        .is_some_and(|stamp| same_built_state_opt(rt, checked_env.get(), stamp));
    if !hit {
        let stamp = try_built_state_stamp(rt, checked_env.get());
        rt.host.exts.compiler_entries.to_lcnf_flags_reset(key, stamp);
    }
    Ok(())
}

pub(super) fn to_lcnf_flags_get<C: Core>(rt: &Rt<H<C>>, name: Name) -> Option<u8> {
    rt.host.exts.compiler_entries.to_lcnf_flags_get(name)
}

pub(super) fn to_lcnf_flags_insert<C: Core>(rt: &mut Rt<H<C>>, name: Name, flags: u8) {
    rt.host.exts.compiler_entries.to_lcnf_flags_insert(name, flags);
}

pub(super) fn impl_by_cases_on_get<C: Core>(rt: &Rt<H<C>>, name: Name) -> Option<bool> {
    rt.host.exts.compiler_entries.impl_by_cases_on_get(name)
}

pub(super) fn impl_by_cases_on_insert<C: Core>(rt: &mut Rt<H<C>>, name: Name, v: bool) {
    rt.host.exts.compiler_entries.impl_by_cases_on_insert(name, v);
}

pub(super) fn csimp_smap_in<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
) -> R<Option<Obj<lean::SMap<lean::Name, Any>>>> {
    if lean_states(checked_env.exts()) {
        return Ok(None);
    }
    let pext = match rt.host.exts.compiler_entries.csimp_ext {
        Some(p) => p,
        None => {
            let ext = lean_rt::calls::lcnf_csimp_ext(rt)?;
            let p = ext.borrow().ext().erase().to_owned().persist();
            rt.host.exts.compiler_entries.csimp_ext = Some(p);
            p
        }
    };
    let st = persistent_state_default_in(rt, pext, checked_env)?;
    // SimpleScopedEnvExtension State = ScopedEnvExtension.State: field 0 = stateStack (List (Entry))
    let stack = st.borrow().field(0);
    if stack.is_scalar() {
        return Ok(None);
    }
    // stack.head = ScopedEntry { state : CSimp.State, ... }; CSimp.State = { map : SMap Name Entry, thmNames : NameSet }
    let csimp_state = stack.field(0).field(0);
    let smap = csimp_state.field(0);
    match smap.downcast::<lean::SMap<lean::Name, Any>>() {
        Ok(m) => Ok(Some(m.to_owned())),
        Err(_) => Ok(None),
    }
}

pub(super) use maps::is_class_in_env;

/// Whether `name` is a constructor (`ConstantInfo.ctorInfo`) in `env` (`None` for non-engine environments).
pub(super) fn is_ctor_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<bool>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                return Ok(Some(!v.is_scalar() && v.obj_tag() == 6));
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let b = res.borrow();
    Ok(Some(!b.is_scalar() && b.field(0).obj_tag() == 6))
}

/// `ConstructorVal.numParams` if `name` is a constructor in `env`: `Some(Some(n))` for a constructor,
/// `Some(None)` for non-constructor or missing, `None` for non-engine environments.
pub(super) fn ctor_num_params_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<usize>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) => checked,
        None => {
            let checked = Env::of(env)?;
            if !checked.engine() {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                if v.is_scalar() || v.obj_tag() != 6 {
                    return Ok(Some(None));
                }
                let Ok(cv) = v.field(0).downcast::<lean::ConstructorVal>() else {
                    return Ok(None);
                };
                return Ok(Some(cv.num_params().to_machine::<usize>()));
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let b = res.borrow();
    if b.is_scalar() || b.field(0).obj_tag() != 6 {
        return Ok(Some(None));
    }
    let Ok(cv) = b.field(0).field(0).downcast::<lean::ConstructorVal>() else {
        return Ok(None);
    };
    Ok(Some(cv.num_params().to_machine::<usize>()))
}

/// Whether `name` exists in `env` (`None` for non-engine environments).
pub(super) fn const_exists_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<bool>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                return Ok(Some(!v.is_scalar()));
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    Ok(Some(!res.borrow().is_scalar()))
}

/// If `name` is a constructor in `env`, returns `Some(Some((induct, num_fields)))`;
/// `Some(None)` if not a constructor; `None` for non-engine environments or big `num_fields`.
pub(super) fn ctor_info_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<(Obj<lean::Name>, usize)>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                if v.is_scalar() {
                    return Ok(Some(None));
                }
                if let Ok(ci) = v.downcast::<lean_rt::views::ConstantInfo>() {
                    if let lean_rt::views::ConstantInfoView::CtorInfo(c) = ci.view() {
                        let cv = c.val();
                        let Some(nf) = cv.num_fields().small() else { return Ok(None); };
                        return Ok(Some(Some((cv.induct().to_owned(), nf))));
                    }
                    return Ok(Some(None));
                }
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let Ok(opt) = res.borrow().downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>() else {
        return Ok(None);
    };
    match opt.get() {
        Some(ci) => match ci.view() {
            lean_rt::views::ConstantInfoView::CtorInfo(c) => {
                let cv = c.val();
                let Some(nf) = cv.num_fields().small() else { return Ok(None); };
                Ok(Some(Some((cv.induct().to_owned(), nf))))
            }
            _ => Ok(Some(None)),
        },
        None => Ok(Some(None)),
    }
}

/// Whether `name` is registered as an active instance in `env` (`Meta.isInstanceCore`).
/// Returns `None` for non-engine environments so callers can fall back to Lean.

/// Whether `name` is an inductive type with zero constructors in `env`.
/// Returns `None` for non-engine environments.
pub(super) fn induct_has_no_ctors_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<bool>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) => checked,
        None => {
            let checked = Env::of(env)?;
            if !checked.engine() {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                if v.is_scalar() {
                    return Ok(Some(false));
                }
                if let Ok(ci) = v.downcast::<lean_rt::views::ConstantInfo>() {
                    return Ok(Some(match ci.view() {
                        lean_rt::views::ConstantInfoView::InductInfo(iv) => iv.val().ctors().uncons().is_none(),
                        _ => false,
                    }));
                }
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let Ok(opt) = res.borrow().downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>() else {
        return Ok(None);
    };
    Ok(Some(match opt.get() {
        Some(ci) => match ci.view() {
            lean_rt::views::ConstantInfoView::InductInfo(iv) => iv.val().ctors().uncons().is_none(),
            _ => false,
        },
        None => false,
    }))
}

/// The `Expr` type of constant `name` in `env` (`info.type`), or `Some(None)` if absent;
/// `None` for non-engine environments.
pub(super) fn const_type_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<Obj<lean::Expr>>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) => checked,
        None => {
            let checked = Env::of(env)?;
            if !checked.engine() {
                return Ok(None);
            }
            checked
        }
    };
    let res = find_constant(rt, checked_env, name.erase())?;
    let Ok(opt) = res.borrow().downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>() else {
        return Ok(None);
    };
    Ok(Some(opt.get().map(|ci| match ci.view() {
        lean_rt::views::ConstantInfoView::AxiomInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::DefnInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::ThmInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::OpaqueInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::QuotInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::InductInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::CtorInfo(v) => v.val().to_constant_val().type_().to_owned(),
        lean_rt::views::ConstantInfoView::RecInfo(v) => v.val().to_constant_val().type_().to_owned(),
    })))
}

pub(super) fn is_instance_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<bool>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    if !checked_env.engine() || lean_states(checked_env.exts()) {
        return Ok(None);
    }
    let pext = match rt.host.exts.compiler_entries.instance_pext {
        Some(p) => p,
        None => {
            let ext = lean_rt::calls::instance_extension(rt)?;
            let p = ext.borrow().ext().erase().to_owned().persist();
            rt.host.exts.compiler_entries.instance_pext = Some(p);
            p
        }
    };
    let pext_typed = pext.downcast::<lean::PersistentEnvExtension<Any, Any, Any>>().map_err(Trap)?;
    let async_mode = pext_typed.to_env_extension().async_mode();
    if !async_mode.is_scalar() {
        return Ok(None);
    }
    let checked = async_mode.unbox() == 0;
    let v = if checked { checked_exts_version(rt, checked_env.get())? } else { exts_version(checked_env.exts())? };
    let ext_base = pext.field(0);
    let check_state = |rt: &mut Rt<H<C>>, st: Ref<'_>| -> R<bool> {
        let stack = st.field(0);
        if stack.is_scalar() {
            return Ok(false);
        }
        let instance_names = stack
            .field(0)
            .field(0)
            .field(1)
            .downcast::<lean::DeclKeyedMap<lean::Name, lean::MetaInstanceEntry>>()
            .map_err(Trap)?;
        super::simp::trie::map::decl_keyed_name_contains(rt, instance_names, name)
    };
    let s = env_state(rt, ext_base, v, checked_env)?;
    Ok(Some(check_state(rt, s.ref_handle().field(1))?))
}

/// If `name` is a constructor in `env`, returns `Some(Some(ctor_val))`;
/// `Some(None)` if not a constructor; `None` for non-engine environments.
pub(super) fn ctor_val_obj_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<Obj<lean_rt::views::ConstructorVal>>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                if v.is_scalar() {
                    return Ok(Some(None));
                }
                if let Ok(ci) = v.downcast::<lean_rt::views::ConstantInfo>() {
                    return Ok(Some(match ci.view() {
                        lean_rt::views::ConstantInfoView::CtorInfo(c) => Some(c.val().to_owned()),
                        _ => None,
                    }));
                }
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let Ok(opt) = res.borrow().downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>() else {
        return Ok(None);
    };
    Ok(Some(match opt.get() {
        Some(ci) => match ci.view() {
            lean_rt::views::ConstantInfoView::CtorInfo(c) => Some(c.val().to_owned()),
            _ => None,
        },
        None => None,
    }))
}

/// If `name` is an inductive type in `env`, returns `Some(Some(num_params))`;
/// `Some(None)` if not an inductive; `None` for non-engine environments or big `num_params`.
pub(super) fn induct_num_params_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<usize>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                if v.is_scalar() {
                    return Ok(Some(None));
                }
                if let Ok(ci) = v.downcast::<lean_rt::views::ConstantInfo>() {
                    return match ci.view() {
                        lean_rt::views::ConstantInfoView::InductInfo(ind) => {
                            let Some(np) = ind.val().num_params().small() else { return Ok(None); };
                            Ok(Some(Some(np)))
                        }
                        _ => Ok(Some(None)),
                    };
                }
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let Ok(opt) = res.borrow().downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>() else {
        return Ok(None);
    };
    match opt.get() {
        Some(ci) => match ci.view() {
            lean_rt::views::ConstantInfoView::InductInfo(ind) => {
                let Some(np) = ind.val().num_params().small() else { return Ok(None); };
                Ok(Some(Some(np)))
            }
            _ => Ok(Some(None)),
        },
        None => Ok(Some(None)),
    }
}

/// Number of constructors of inductive `name` in `env`.
/// `Some(None)` if not an inductive; `None` for non-engine environments.
pub(super) fn induct_num_ctors_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<usize>>> {
    let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env, c)) {
        Some(checked) if !has_lean_async(checked) => checked,
        _ => {
            let checked = Env::of(env)?;
            if !checked.engine() || has_lean_async(checked) {
                return Ok(None);
            }
            checked
        }
    };
    let name_any = name.erase();
    if checked_env.engine() && checked_env.full() && !name_any.is_scalar() {
        let id = checked_env.scope();
        let consts = checked_env.constants();
        if (id == 0 || rt.host.exts.realizations.active() == id) && constants_ref(consts).extra.is_none() {
            let public = checked_env.exporting();
            let generation = memo_generation(&mut rt.host);
            let bindings = &constants_ref(consts).bindings;
            if let Some(i) = rt.host.exts.find_memo.get(name_any, bindings, public, generation) {
                let entry = &rt.host.exts.find_memo.entries[i];
                let v = entry.value.ref_handle();
                if v.is_scalar() {
                    return Ok(Some(None));
                }
                if let Ok(ci) = v.downcast::<lean_rt::views::ConstantInfo>() {
                    return match ci.view() {
                        lean_rt::views::ConstantInfoView::InductInfo(ind) => {
                            let mut n = 0usize;
                            let mut cs = ind.val().ctors();
                            while let Some((_, tail)) = cs.uncons() {
                                n += 1;
                                cs = tail;
                            }
                            Ok(Some(Some(n)))
                        }
                        _ => Ok(Some(None)),
                    };
                }
            }
        }
    }
    let res = find_constant(rt, checked_env, name_any)?;
    let Ok(opt) = res.borrow().downcast::<lean_rt::view::Opt<lean_rt::views::ConstantInfo>>() else {
        return Ok(None);
    };
    match opt.get() {
        Some(ci) => match ci.view() {
            lean_rt::views::ConstantInfoView::InductInfo(ind) => {
                let mut n = 0usize;
                let mut cs = ind.val().ctors();
                while let Some((_, tail)) = cs.uncons() {
                    n += 1;
                    cs = tail;
                }
                Ok(Some(Some(n)))
            }
            _ => Ok(Some(None)),
        },
        None => Ok(Some(None)),
    }
}

/// The constant `name` of `env` (both borrowed), an `Option ConstantInfo`.
fn find_constant<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>) -> R<Obj> {
    find_form(rt, env, name, Form::Info)
}
lean_rt::prim! {
    /// `Environment.find? (env) (n) (skipRealize)`.
    fn find[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        let checked_env = match rt.host.exts.checked_env.as_ref().and_then(|c| Env::of_checked(env.borrow(), c)) {
            Some(checked) if !has_lean_async(checked) => checked,
            _ => {
                let checked = Env::of(env.borrow())?;
                if !checked.engine() || has_lean_async(checked) {
                    return rt.fallback_fn((env, name, skip_realize));
                }
                checked
            }
        };
        find_constant(rt, checked_env, name.borrow())
    }
}
lean_rt::prim! {
    /// `Kernel.Environment.find? (env) (n)`.
    fn kernel_find[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        if !checked_env.engine() {
            return rt.fallback_fn((env, name));
        }
        let (env, name) = (env.borrow(), name.borrow());
        let n = super::syntax::native_name_ref(&mut rt.host, name);
        let has_extra = extra_constant(checked_env.constants(), n).is_some();
        let checked = if has_extra {
            None
        } else {
            with_kernel_environment(rt, checked_env, |rt| {
                // The kernel never received an asynchronous theorem whose `commitConst` was never reached.
                if commit_abandoned(&rt.host, n) { return Ok(Some(Obj::scalar(0))); }
                if hidden(rt, checked_env, n) { return Ok(None); }
                super::proof_worker::Owners::demand(rt, n, false)?;
                if rt.elab().m.find_kernel(n).is_none() { return Ok(None); }
                if let Some(&gid) = rt.elab().realized_kernel_group_of.get(&n) {
                    let status = rt.elab().realized_kernel_groups[gid].checked;
                    let ok = match status {
                        Some(ok) => ok,
                        None => {
                            let consts = rt.elab().realized_kernel_groups[gid].consts.clone();
                            let mut all_ok = true;
                            for c in consts {
                                if rt.elab().m.find_kernel(c).is_none() {
                                    all_ok = false;
                                    break;
                                }
                                if rt.elab().m.checked_kernel_replacement(c)
                                    .map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?
                                    .is_some()
                                {
                                    all_ok = false;
                                    break;
                                }
                            }
                            rt.elab().realized_kernel_groups[gid].checked = Some(all_ok);
                            all_ok
                        }
                    };
                    if !ok {
                        return Ok(Some(Obj::scalar(0)));
                    }
                }
                let replacement = rt.elab().m.checked_kernel_replacement(n).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))?;
                if let Some(c) = replacement {
                    return Ok(Some(match c {
                        Some(c) => some_obj(encode_constant_info(&mut rt.host, &c).ok_or_else(missing_proof)?),
                        None => Obj::scalar(0),
                    }));
                }
                let Some(crate::meta::Resolved::Indexed { i, .. }) = rt.elab().m.resolve_kernel(n) else { return Ok(None) };
                if !rt.host.exts.preliminary_consts.contains_key(&i) { return Ok(None); }
                let c = rt.elab().m.find_kernel(n).unwrap().clone();
                Ok(Some(some_obj(encode_constant_info(&mut rt.host, &c).ok_or_else(missing_proof)?)))
            })?
        };
        if let Some(checked) = checked { return Ok(checked); }
        find_constant(rt, checked_env, name)
    }
}
/// The `ConstantVal` of a `ConstantInfo` (borrowed).
fn constant_val(ci: Ref<'_>) -> Ref<'_> {
    let val = ci.field(0);
    if val.is_external() { val.external_field(0).expect("a lazy theorem's ConstantVal") } else { val.field(0) }
}
/// `findConstVal? (env) (n)` (both borrowed): an `Option ConstantVal`.
pub(super) fn find_const_val_in<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>) -> R<Obj> {
    find_form(rt, env, name, Form::Val)
}
lean_rt::prim! {
    fn find_const_val[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        if !checked_env.engine() || has_lean_async(checked_env) {
            return rt.fallback_fn((env, name, skip_realize));
        }
        find_const_val_in(rt, checked_env, name.borrow())
    }
}
lean_rt::prim! {
    fn find_task[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        if !checked_env.engine() || has_lean_async(checked_env) {
            return rt.fallback_fn((env, name, skip_realize));
        }
        // `Task (Option AsyncConstantInfo)`.
        let r = find_form(rt, checked_env, name.borrow(), Form::Async)?;
        Ok(Obj::completed_task(r, rt.tasks.owner_id()))
    }
}
lean_rt::prim! {
    /// The signature can be complete while the full declaration is still pending.
    fn find_async[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        if !checked_env.engine() || has_lean_async(checked_env) {
            return rt.fallback_fn((env, name, skip_realize));
        }
        find_form(rt, checked_env, name.borrow(), Form::Async)
    }
}
/// The `AsyncConstantInfo` of `constant`, with finished tasks.
fn async_constant_info(owner: usize, constant: &Constant) -> Obj {
    let c = constant.ref_handle();
    let cv = constant_val(c);
    let (sig, ci) = (Obj::completed_task(cv.to_owned(), owner), Obj::completed_task(c.to_owned(), owner));
    let mut o = Obj::ctor(0, [cv.field(0).to_owned(), sig, ci], 1);
    o.set_scalar_field::<u8>(3, 0, info_kind(c) as u8);
    o
}

/// The `AsyncConstantInfo` of an asynchronous theorem whose `commitConst` was never reached: its committed signature
/// (`constant`'s), and `fallback` (`mkFallbackConstInfo`) as its full information.
fn abandoned_async_constant_info(owner: usize, constant: &Constant, fallback: &Constant) -> Obj {
    let cv = constant_val(constant.ref_handle());
    let (sig, ci) = (Obj::completed_task(cv.to_owned(), owner), Obj::completed_task(fallback.ref_handle().to_owned(), owner));
    let mut o = Obj::ctor(0, [cv.field(0).to_owned(), sig, ci], 1);
    o.set_scalar_field::<u8>(3, 0, info_kind(fallback.ref_handle()) as u8);
    o
}

/// Whether the constant `n` the elaborator sees is an asynchronous theorem whose `commitConst` was never reached.
fn commit_abandoned<C: Core>(h: &H<C>, n: Name) -> bool {
    let m = &h.elab_ref().m;
    matches!(C::resolve(m, n), Some(Resolved::Indexed { i, .. }) if m.is_commit_abandoned(i))
}

/// Lean's `mkFallbackConstInfo n .thm`: a theorem without universe parameters of type `sorryAx Prop true`, proved
/// by `sorryAx (sorryAx Prop true) true`.
fn fallback_theorem_info<C: Core>(h: &mut H<C>, n: Name) -> State {
    let c = {
        let st = h.elab_held().m.st();
        let sorry = st.names.of("sorryAx");
        let tt = st.names.of("Bool.true");
        let tt = st.cnst(tt, &[]);
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let f = st.cnst(sorry, &[one]);
        let prop = st.prop();
        let ty = st.apps(f, &[prop, tt]);
        let f = st.cnst(sorry, &[crate::level::LevelStore::ZERO]);
        let value = st.apps(f, &[ty, tt]);
        Const { name: n, lparams: Vec::new(), ty, kind: Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false }
    };
    State::from(encode_constant_info(h, &c).expect("an eager theorem"))
}

/// Lean's `ConstantKind` of a `ConstantInfo` constructor.
fn info_kind(c: Ref<'_>) -> usize {
    match c.tag() {
        1 => 0,
        2 => 1,
        0 => 2,
        3 => 3,
        4 => 4,
        5 => 5,
        6 => 6,
        _ => 7,
    }
}

/// Lean's `ConstantKind` tags, independently of a constant's exported form.
fn constant_kind(kind: &Kind) -> usize {
    match kind {
        Kind::Def { .. } => 0,
        Kind::Thm { .. } => 1,
        Kind::Axiom => 2,
        Kind::Opaque { .. } => 3,
        Kind::Quot(_) => 4,
        Kind::Induct { .. } => 5,
        Kind::Ctor { .. } => 6,
        Kind::Rec { .. } => 7,
    }
}

lean_rt::prim! {
    /// `getOriginalConstKind?`: source imports retain their original declarations in the engine, even when their
    /// visible form is an axiom. Other declarations use Lean's extension lookup and asynchronous-kind query.
    fn original_kind[C: Core](rt: H<C>) for lean_rt::overrides::GetOriginalConstKind => (env, name) -> Obj<lean_rt::view::Opt<Any>> {
        if !Env::lean(env.borrow()).engine() {
            return rt.fallback_fn((env, name));
        }
        let scope = env.clone();
        result_as(realize::with_environment(rt, Env::of(scope.borrow())?, |rt| original_kind_active(rt, env, name))?)
    }
}

fn original_kind_active<C: Core>(rt: &mut Rt<H<C>>, env_arg: Obj, name: Obj<lean::Name>) -> R<Obj> {
    let env = env_arg.borrow();
    let checked_env = Env::of(env)?;
    let n = super::syntax::native_name_ref(&mut rt.host, name.borrow());
    let consts = checked_env.constants();
    if let Some(visible) = retired_constant(rt, consts, n, checked_env.exporting()) {
        let original = visible.and_then(|_| retired_constant(rt, consts, n, false).flatten());
        return Ok(original.map_or(Obj::scalar(0), |c| some_obj(Obj::scalar(info_kind(c.ref_handle())))));
    }
    if hidden(rt, checked_env, n) {
        return Ok(Obj::scalar(0));
    }
    super::proof_worker::Owners::nested(rt, n)?;
    let m = &rt.elab().m;
    let Some(visible) = m.find(n) else { return Ok(Obj::scalar(0)) };
    let visible_kind = constant_kind(&visible.kind);
    // A current auxiliary can shadow the hidden stock target; its kind comes only from the auxiliary.
    if m.is_hidden(n) {
        return Ok(some_obj(Obj::scalar(visible_kind)));
    }
    if matches!(visible.kind, Kind::Axiom)
        && let Some(original) = m.env().get(m.st_ref(), n)
    {
        let kind = constant_kind(&original.kind);
        if kind != visible_kind {
            return Ok(some_obj(Obj::scalar(kind)));
        }
    }
    // Lean's own query, which consumes both arguments.
    let ir: lean_rt::typed::Fun<(Obj, Obj<lean::Name>), Obj> = rt.typed_fn(rt.host.fns.original_kind);
    rt.call_fn_ir(ir, (env_arg, name))
}
/// The index of the engine's constant map (`Kernel.Environment.constants`, borrowed) among the arguments `a`
/// of a specialization of an `SMap` function: `None` for another map.
fn constants_arg_index<C: Core>(rt: &Rt<H<C>>, a: &[u64]) -> Option<usize> {
    (0..a.len()).position(|i| rt.object_arg(a, i).and_then(Ref::external_word).is_some_and(|(kind, _)| kind == K_CONSTS))
}
/// The engine's constant map (`Kernel.Environment.constants`, borrowed) among the arguments `a` of a specialization
/// of an `SMap` function, with the argument after it, the key: `None` for another map.
fn constants_arg<'a, C: Core>(rt: &Rt<H<C>>, a: &'a [u64]) -> Option<(Ref<'a>, Ref<'a>)> {
    let i = constants_arg_index(rt, a)?;
    Some((rt.object_arg(a, i)?, rt.object_arg(a, i + 1)?))
}
/// The constant `key` (a Lean name, borrowed) in the constant map `consts`: none that Lean code added after the map.
fn constants_find<C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'_>, key: Ref<'_>) -> R<Option<Constant>> {
    realize::with_constants(rt, consts, |rt| {
        let n = super::syntax::native_name_ref(&mut rt.host, key);
        Ok(constant_at(rt, consts, n)?.map(Constant::from))
    })
}

fn constant_at<C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'_>, n: Name) -> R<Option<State>> {
    if let Some(ci) = retired_constant(rt, consts, n, false) { return Ok(ci); }
    if rt.host.exts.hidden_at(consts, n) {
        return Ok(None);
    }
    super::proof_worker::Owners::demand(rt, n, false)?;
    Ok(constant_info_in::<C, true>(&mut rt.host, n))
}
// `SMap.find? (m) (k)` and `SMap.find?' (m) (k)`, each specialization, on the engine's constant map.
fn smap_find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let Some((consts, key)) = constants_arg(rt, a) else { return rt.fallback(a) };
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    Ok(match constants_find(rt, consts, key)? {
        Some(c) => some_obj(c.into_obj()).into_raw() as u64,
        None => bx(0) as u64,
    })
}
// `SMap.contains (m) (k)`, each specialization, on the engine's constant map: a `._boxed` variant's `Bool` boxed.
fn smap_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let Some((consts, key)) = constants_arg(rt, a) else { return rt.fallback(a) };
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let found = constants_find(rt, consts, key)?.is_some();
    let boxed = rt.fns[rt.current() as usize].head.as_ref().is_some_and(|h| h.ret_is_obj());
    Ok(if boxed { Obj::scalar(found as usize).into_raw() as u64 } else { found as u64 })
}
// `SMap.insert (m) (k) (v)` and `SMap.insert' (m) (k) (v)`, each specialization, on the engine's constant map:
// inserts into the handle's `extra` overlay without materializing `SMap.map₁` (`imported_constant_map`). It takes
// its arguments as the declaration does, so that another map's insert, which runs the IR, gets the map it owns.
fn smap_insert<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let Some(i) = constants_arg_index(rt, a) else { return rt.fallback_given(a) };
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let (Some(consts), Some(key), Some(val)) = (rt.object_arg(a, i), rt.object_arg(a, i + 1), rt.object_arg(a, i + 2)) else {
        return rt.fallback_given(a);
    };
    let next = constants_insert(rt, consts, key, val);
    rt.release_given(a);
    Ok(next.into_raw() as u64)
}
// `_private.Lean.Environment.0.Lean.Kernel.Environment.add (env) (cinfo)` (`@[export lean_environment_add]`):
// inserts `cinfo` into `env.constants` lazily even when Lean inlines `SMap.insert`.
fn kernel_env_add<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let (Some(env), Some(cinfo)) = (rt.object_arg(a, 0), rt.object_arg(a, 1)) else { return rt.fallback(a) };
    let checked_env = Env::of(env)?;
    if !checked_env.engine() {
        return rt.fallback(a);
    }
    let cv = constant_val(cinfo);
    let next = constants_insert(rt, checked_env.constants(), cv.field(0), cinfo);
    Ok(replace_field(env, 0, next).into_raw() as u64)
}
lean_rt::prim! {
    /// `containsOnBranch (env) (n)`.
    fn is_imported[C: Core](rt: H<C>, env: Ref, name: Ref) -> u8 {
        let checked_env = Env::of(env)?;
        if !checked_env.engine() || has_lean_async(checked_env) {
            return rt.fallback_fn((env, name));
        }
        Ok(environment_contains_miss(rt, checked_env, name, true)? as u8)
    }
}

lean_rt::prim! {
    fn is_imported_const[C: Core](rt: H<C>, env: Ref, name: Ref) -> u8 {
        let checked_env = Env::of(env)?;
        if !checked_env.engine() {
            return rt.fallback_fn((env, name));
        }
        realize::with_environment(rt, checked_env, |rt| Ok(lean_module_idx(rt, name)?.is_some() as u8))
    }
}
lean_rt::prim! {
    /// `contains (env) (n) (skipRealize)`: with `skipRealize`, a constant realized on another branch is not contained.
    fn contains[C: Core](rt: H<C>, env: Obj, name: Obj, skip_realize: u8) -> u8 {
        let env_ref = env.borrow();
        let name_ref = name.borrow();
        let skip = skip_realize & 1 != 0;
        if let Some(checked) = &rt.host.exts.checked_env
            && checked.object.ref_handle().same(env_ref)
        {
            if !name_ref.is_scalar()
                && checked.no_extra
                && (checked.scope == 0 || checked.scope == rt.host.exts.realizations.active())
            {
                if !checked.exporting {
                    if rt.host.exts.found_imported.contains(name_ref)
                        || ((!skip || (rt.host.elab_ref().command.async_realized.is_empty()
                            && !rt.host.elab_ref().m.env().has_pending_theorems()))
                            && rt.host.exts.found.contains(name_ref))
                    {
                        return Ok(1);
                    }
                } else if rt.host.exts.found_imported_public.contains(name_ref) {
                    return Ok(1);
                }
            }
            let checked_env = Env::of_checked(env_ref, checked).expect("checked environment");
            let no_lean_async = checked.no_lean_async;
            let hit = in_environments_view(rt, |rt| environment_contains_miss(rt, checked_env, name_ref, skip))?;
            if hit != 0 || no_lean_async {
                return Ok(hit as u8);
            }
            return rt.fallback_fn((env, name, skip_realize));
        }
        let checked = Env::of(env_ref)?;
        if !checked.engine() {
            return rt.fallback_fn((env, name, skip_realize));
        }
        let no_lean_async = !has_lean_async(checked);
        let hit = in_environments_view(rt, |rt| environment_contains_miss(rt, checked, name_ref, skip))?;
        if hit != 0 || no_lean_async {
            return Ok(hit as u8);
        }
        rt.fallback_fn((env, name, skip_realize))
    }
}

/// `Environment.contains` of `env` and `name` (both borrowed), after the caller's fast check missed.
#[inline]
fn environment_contains_miss<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>, skip_realize: bool) -> R<u64> {
    let lookup = |rt: &mut Rt<H<C>>| realize::with_environment(rt, env, |rt| {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let n = super::syntax::native_name_ref(&mut rt.host, name);
        if !skip_realize {
            if contains_any_named(rt, env, name, n)? == 1 { return Ok(1); }
            // `findAsyncConst?`'s `allRealizations`: a reserved name the module realized, on whichever branch and
            // whatever the environment exports, keyed on it or made by the realization of another key.
            let e = rt.elab();
            return Ok((e.realization_of(n).is_some() && e.reserved_name(n).is_some()) as u64);
        }
        contains_in_named(rt, env, name, n)
    });
    if rt.host.formatting_message && env.scope() != 0 && env.scope() != rt.host.exts.realizations.active() {
        let key = lean_rt::name::NameKey::of(name.downcast().map_err(Trap)?);
        let query = super::reserved::Query::Contains { skip_realize };
        Ok(super::reserved::query_in_format(rt, env.get(), key, query, |rt| Ok(lookup(rt)? != 0))? as u64)
    } else {
        lookup(rt)
    }
}

#[cfg(test)]
fn environment_contains<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>, skip_realize: bool) -> R<u64> {
    in_environments_view(rt, |rt| {
        if let Some(checked) = &rt.host.exts.checked_env
            && checked.object.ref_handle().same(env.get()) && !checked.exporting
            && (checked.scope == 0 || checked.scope == rt.host.exts.realizations.active())
            && (!skip_realize || (rt.elab().command.async_realized.is_empty() && !rt.elab().m.env().has_pending_theorems()))
            && !name.is_scalar()
            && rt.host.exts.found.contains(name)
        {
            return Ok(1);
        }
        environment_contains_miss(rt, env, name, skip_realize)
    })
}
/// Whether the current branch has constant `name` (borrowed): not one an earlier declaration's asynchronous proof
/// realized and this branch did not realize again.
#[inline]
fn contains_in_named<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>, n: Name) -> R<u64> {
    let e = rt.elab();
    if !e.command.async_realized.is_empty() && e.command.async_realized.contains(&n) && !e.branch_realized.contains(&n) {
        return Ok(0);
    }
    if e.projected_realization(n) && !e.branch_realized.contains(&n)
        && !e.command.main_projections.contains(&n) { return Ok(0); }
    contains_any_named(rt, env, name, n)
}
fn contains_any<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>) -> R<u64> {
    let n = super::syntax::native_name_ref(&mut rt.host, name);
    contains_any_named(rt, env, name, n)
}
fn contains_any_named<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, name: Ref<'_>, n: Name) -> R<u64> {
    let consts = env.constants();
    // Holding the checked object prevents its address from being reused and keeps its shape immutable.
    if rt.host.exts.checked_env.as_ref().is_none_or(|checked| !checked.object.ref_handle().same(env.get())) {
        rt.host.exts.checked_env = Some(CheckedEnvironment {
            object: State::of(env.get()),
            kernel: State::of(env.kernel()),
            scope: env.scope(),
            exporting: env.exporting(),
            no_lean_async: !has_lean_async(env),
            no_extra: constants_ref(consts).extra.is_none(),
        });
    }
    if kernel_only_binding(rt, consts, n) {
        return Ok(0);
    }
    if let Some(present) = has_retired_constant(rt, consts, n, env.exporting()) {
        return Ok(present as u64);
    }
    if rt.host.elab_ref().m.env().has_pending_theorems() && !hidden(rt, env, n) {
        super::proof_worker::Owners::nested(rt, n)?;
    }
    if env.exporting() {
        if !name.is_scalar() && rt.host.exts.found_imported_public.contains(name) {
            return Ok(1);
        }
        let found = !hidden(rt, env, n) && rt.elab().m.contains_public(n);
        if found
            && !name.is_scalar()
            && !rt.host.exts.added_at.contains_key(&n.0)
            && !rt.elab().command.async_realized.contains(&n)
            && rt.elab().is_imported_const(n)
        {
            rt.host.exts.found_imported_public.insert(name);
        }
        return Ok(found as u64);
    }
    if !name.is_scalar()
        && (rt.host.exts.found_imported.contains(name) || rt.host.exts.found.contains(name))
    {
        return Ok(1);
    }
    if rt.host.exts.added_at.contains_key(&n.0) {
        return Ok((!hidden(rt, env, n) && rt.elab().m.contains(n)) as u64);
    }
    // Only what is found is kept: `find` notes a miss of the hidden target, and an auxiliary declaration can make
    // a miss a hit.
    let found = rt.elab().m.contains(n);
    if found && !name.is_scalar() {
        rt.host.exts.found.insert(name);
        if !rt.elab().command.async_realized.contains(&n) && rt.elab().is_imported_const(n) {
            rt.host.exts.found_imported.insert(name);
        }
    }
    Ok(found as u64)
}
// `getModuleIdxFor? (env) (declName)`: the module that declares a constant, by which Lean code finds the constant's
// entries in an extension's `importedEntries` (reducibility, `@[simp]`, equation lemmas...).
lean_rt::prim! {
    fn module_idx[C: Core](rt: H<C>, env: Ref, decl_name: Ref) -> Obj {
        let checked = Env::resolve(rt, env)?;
        if !checked.engine() {
            return rt.fallback_fn((env, decl_name));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let exporting = checked.exporting() && checked.is_module();
        let lookup = |rt: &mut Rt<H<C>>| current_module_idx(rt, decl_name, exporting);
        let id = checked.scope();
        if id == 0 || rt.host.exts.realizations.active() == id {
            return Ok(match lookup(rt)? {
                Some(k) => some_obj(Obj::scalar(k)),
                None => Obj::scalar(0),
            });
        }
        // In another branch of the module being elaborated, an imported constant's module is the module's answer.
        if realize::context_module(rt, id) == rt.elab().module {
            if let Some(k) = lookup(rt)? {
                return Ok(some_obj(Obj::scalar(k)));
            }
        }
        realize::with_environment(rt, checked, |rt| {
            Ok(match lookup(rt)? {
                Some(k) => some_obj(Obj::scalar(k)),
                None => Obj::scalar(0),
            })
        })
    }
}

/// Lean's `getModuleIdxFor?` in the active import view. IR lookup and the
/// public query must choose the same imported or local declaration.
fn current_module_idx<C: Core>(rt: &mut Rt<H<C>>, decl_name: Ref<'_>, exporting: bool) -> R<Option<usize>> {
    let Some(mut k) = lean_module_idx(rt, decl_name)? else { return Ok(None) };
    if exporting {
        let c = super::syntax::native_name_ref(&mut rt.host, decl_name);
        // Lean 4.37: `getModuleIdxFor?` reads `env.base.get env`. When exporting in a `module`
        // file, `base.public.constants.map₁` holds only publicly imported constants, while
        // `base.public.importedExtraConsts` holds `irData.extraConstNames` (all IR decls for
        // modules whose `.ir` is loaded, plus private/auxiliary compiled IR decls from `.olean`).
        let module = rt.elab().module;
        let viewing = rt.host.elab_held().m.suspend_branch_view();
        let in_consts = rt.host.elab_ref().m.module_of(c).is_some();
        let is_pub = !in_consts || rt.host.elab_ref().m.contains_public(c);
        if in_consts && is_pub {
            let m = &rt.host.elab_ref().m;
            let multi_holder = m.env().copies(c).is_some()
                || m.env().index_of(c).is_some_and(|i| m.installed_modules().is_some_and(|ms| ms.has_adopted(i)));
            if multi_holder
                && let Some(h) = rt.host.exts.headers.get(&module.0)
                && let Some(Some(pub_k)) = m.public_module_holder_pos(c, module, &h.by_native_module)
            {
                k = pub_k;
            }
        }
        rt.host.elab_held().m.resume_branch_view(viewing);
        if !is_pub {
            let ir_loaded = rt.host.exts.headers.get(&module.0)
                .and_then(|h| h.ir_loaded.get(k).copied())
                .unwrap_or(false);
            let in_extra = (ir_loaded || rt.elab().m.st_ref().names.is_private(c))
                && (extra_owner(rt, decl_name).is_some() || build_ir_owner(rt, module, decl_name, c).is_some());
            if !in_extra {
                return Ok(None);
            }
        }
    }
    Ok(Some(k))
}

/// The `ModuleIdx` of the module that declares constant `n` (a Lean name, borrowed) among the current module's
/// imports, as Lean's `getModuleIdxFor?` gives it: `None` for one of the current module.
/// What `lean_module_idx`'s answers depend on besides the name: the current module (its header and imports), the view's
/// build modules and the build modules' IR owners.
const MODULE_IDX_RECENT_BITS: u32 = 10;
const MODULE_IDX_RECENT_LEN: usize = 1 << MODULE_IDX_RECENT_BITS;

struct ModuleIdxMemo {
    module: Name,
    project: crate::shared::Identity<Vec<(ModuleId, bool)>>,
    owners_revision: usize,
    answers: FxHashMap<u32, Option<usize>>,
    persistent_answers: FxHashMap<usize, Option<usize>>,
    /// Direct-mapped cache for persistent `Name` addresses: `(addr, encoded)` where `0` = empty,
    /// `1` = `None`, `k + 2` = `Some(k)`.
    recent: Box<[std::cell::Cell<(usize, u64)>; MODULE_IDX_RECENT_LEN]>,
}

impl ModuleIdxMemo {
    #[inline(always)]
    fn slot(addr: usize) -> usize {
        addr.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (usize::BITS - MODULE_IDX_RECENT_BITS)
    }

    #[inline(always)]
    fn encode(ans: Option<usize>) -> u64 {
        match ans {
            None => 1,
            Some(k) => (k as u64) + 2,
        }
    }

    #[inline(always)]
    fn decode(v: u64) -> Option<usize> {
        if v == 1 { None } else { Some((v - 2) as usize) }
    }

    #[inline(always)]
    fn record_recent(&self, addr: usize, ans: Option<usize>) {
        self.recent[Self::slot(addr)].set((addr, Self::encode(ans)));
    }
}

impl Exts {
    #[inline]
    fn select_module_idx_memo(&mut self, module: Name) {
        let matches = |m: &ModuleIdxMemo| m.module == module && m.owners_revision == self.artifacts.owners_revision
            && m.project.is(&self.project);
        if self.module_idx_memo.as_ref().is_some_and(matches) {
            return;
        }
        if self.previous_idx_memo.as_ref().is_some_and(matches) {
            std::mem::swap(&mut self.module_idx_memo, &mut self.previous_idx_memo);
            return;
        }
        self.previous_idx_memo = self.module_idx_memo.take().filter(|m| m.owners_revision == self.artifacts.owners_revision);
        self.module_idx_memo = Some(ModuleIdxMemo {
            module,
            project: Shared::identity(&self.project),
            owners_revision: self.artifacts.owners_revision,
            answers: FxHashMap::default(),
            persistent_answers: FxHashMap::default(),
            recent: Box::new(std::array::from_fn(|_| std::cell::Cell::new((0, 0)))),
        });
    }
}

fn lean_module_idx<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_>) -> R<Option<usize>> {
    let module = rt.elab().module;
    let persistent = !n.is_scalar() && n.is_persistent();
    {
        let exts = &mut rt.host.exts;
        exts.select_module_idx_memo(module);
        if persistent {
            let memo = exts.module_idx_memo.as_ref().expect("the memo");
            let addr = n.addr();
            let (ra, rv) = memo.recent[ModuleIdxMemo::slot(addr)].get();
            if rv != 0 && ra == addr {
                return Ok(ModuleIdxMemo::decode(rv));
            }
            if let Some(&r) = memo.persistent_answers.get(&addr) {
                memo.record_recent(addr, r);
                return Ok(r);
            }
        }
    }
    let c = super::syntax::native_name_ref(&mut rt.host, n);
    if let Some(&r) = rt.host.exts.module_idx_memo.as_ref().expect("the memo").answers.get(&c.0) {
        if persistent {
            let memo = rt.host.exts.module_idx_memo.as_mut().expect("the memo");
            let addr = n.addr();
            memo.persistent_answers.insert(addr, r);
            memo.record_recent(addr, r);
        }
        return Ok(r);
    }
    let r = module_idx_of(rt, module, n, c)?;
    let memo = rt.host.exts.module_idx_memo.as_mut().expect("the memo");
    memo.answers.insert(c.0, r);
    if persistent {
        let addr = n.addr();
        memo.persistent_answers.insert(addr, r);
        memo.record_recent(addr, r);
    }
    Ok(r)
}

/// A declaration as held by the first importing part. When parts disagree on its form,
/// Lean's `resolveImportedEntry` chooses the value, keeping the first module index.
struct ImportedEntry {
    position: usize,
    constant: usize,
    axiom: bool,
}

enum ImportedLookup {
    Native(Option<ImportedEntry>),
    Lean(Obj),
}

impl Imported {
    /// Read the parts recorded by this header. Auxiliary declarations, hiding a name on a
    /// branch and the caller's exporting mode cannot change a module's imported constants.
    fn entry<const VALUE: bool>(&self, modules: &crate::modules::Modules, env: &crate::env::Env, name: Name) -> Option<ImportedLookup> {
        let mut first: Option<ImportedEntry> = None;
        let copies = env.copies(name);
        let single = if copies.is_none() { env.index_of(name) } else { None };
        for i in single.into_iter().chain(copies.into_iter().flatten().map(|&i| i as usize)) {
            for m in modules.installed_holders(i) {
                let Some(&position) = self.by_native_module.get(&modules.name(m)) else { continue };
                let Some(level) = self.srcs[position].1 else { continue };
                let Some(axiom) = modules.part_form(m, i, level == OLeanLevel::Private) else { continue };
                if let Some(entry) = &mut first {
                    if VALUE && (entry.constant, entry.axiom) != (i, axiom) { return None; }
                    entry.position = entry.position.min(position);
                } else {
                    first = Some(ImportedEntry { position, constant: i, axiom });
                }
            }
        }
        Some(ImportedLookup::Native(first))
    }
}

fn imported_lookup<'a, C: Core, const VALUE: bool>(
    rt: &mut Rt<H<C>>, root: Ref<'_>, cache: impl FnOnce() -> Ref<'a, lean_rt::view::Opt<Any>>, name: Ref<'_, lean::Name>,
) -> R<ImportedLookup> {
    let Some(handle) = root.external::<ImportedConstsHandle>() else {
        return cached_imported_lookup(rt, cache(), root, name).map(ImportedLookup::Lean);
    };
    let module = rt.elab().module;
    if let Some(imports) = rt.host.exts.headers.get(&module.0)
        && imports.from_modules
        && imports.header.ref_handle().field(7).same(handle.get().module_data.ref_handle())
        && rt.host.elab_ref().m.installed_modules().is_some()
    {
        let c = super::syntax::native_name_ref(&mut rt.host, name.erase());
        let m = &rt.host.elab_ref().m;
        let imports = &rt.host.exts.headers[&module.0];
        if let Some(result) = imports.entry::<VALUE>(m.installed_modules().unwrap(), m.env(), c) {
            return Ok(result);
        }
    }
    let map = handle.get().materialize(rt)?;
    cached_imported_lookup(rt, map.cache(), map.erase(), name).map(ImportedLookup::Lean)
}

impl ImportedLookup {
    fn index(self) -> R<Option<usize>> {
        match self {
            Self::Native(entry) => Ok(entry.map(|e| e.position)),
            Self::Lean(val) if val.borrow().is_scalar() => Ok(None),
            Self::Lean(val) => Ok(val.borrow().field(0).field(1).downcast::<lean_rt::view::Nat>().map_err(Trap)?.to_machine::<usize>()),
        }
    }
}

/// The module index of an imported auxiliary IR constant (in `importedExtraConsts`), or `None`.
fn imported_extra_mod_idx<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_>) -> R<Option<usize>> {
    let module = rt.elab().module;
    imported(rt, module)?;
    match extra_owner(rt, n) {
        Some(i) => Ok(rt.host.exts.headers[&module.0].image_pos.get(&i).copied()),
        None => {
            let c = super::syntax::native_name_ref(&mut rt.host, n);
            Ok(build_ir_owner(rt, module, n, c))
        }
    }
}

/// Lookup an entry in a real (non-engine) `ImportedConsts`, using `cache?` (or the host global cache) and
/// calling `Lean.ImportedConsts.findEntry?._redArg` inside `import_work` on a miss.
fn cached_imported_lookup<C: Core>(
    rt: &mut Rt<H<C>>,
    cache_opt: Ref<'_, lean_rt::view::Opt<Any>>,
    root: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Obj> {
    let key = (root.addr(), NameKey::of(name));
    if let Some(cache_obj) = cache_opt.get()
        && let Some(cache) = cache_obj.external::<LookupCacheTable>()
    {
        if let Some(hit) = cache.get().entries.borrow().get(&key) {
            return Ok(hit.clone());
        }
        let val = import_work(rt, |rt| {
            let f = rt.find_str("Lean.ImportedConsts.findEntry?._redArg")
                .ok_or_else(|| Trap("Lean.ImportedConsts.findEntry?._redArg not found".into()))?;
            rt.call_objs(f, vec![root.to_owned(), name.to_owned().erase()])
        })?;
        cache.get().entries.borrow_mut().insert(key, val.clone());
        return Ok(val);
    }
    if let Some((_, hit)) = rt.host.exts.imported_consts_cache.get(&key) {
        return Ok(hit.clone());
    }
    let val = import_work(rt, |rt| {
        let f = rt.find_str("Lean.ImportedConsts.findEntry?._redArg")
            .ok_or_else(|| Trap("Lean.ImportedConsts.findEntry?._redArg not found".into()))?;
        rt.call_objs(f, vec![root.to_owned(), name.to_owned().erase()])
    })?;
    rt.host.exts.imported_consts_cache.insert(key, (root.to_owned(), val.clone()));
    Ok(val)
}

/// Public helper for `ImportedDeclKeyedMap.findOwned?`: module index of `name` in `consts`.
pub(super) fn imported_consts_mod_idx_of<C: Core>(
    rt: &mut Rt<H<C>>,
    consts: Ref<'_, lean::ImportedConsts<lean::ConstantInfo>>,
    name: Ref<'_, lean::Name>,
) -> R<Option<usize>> {
    imported_consts_mod_idx_ref(rt, consts.erase(), name)
}

/// Public helper for `ImportedDeclKeyedMap.findOwned?` on a raw `ImportedConsts` handle or struct.
pub(in crate::elab::lean_meta) fn imported_consts_mod_idx_ref<C: Core>(
    rt: &mut Rt<H<C>>,
    consts: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<usize>> {
    if consts.external::<ImportedConstsHandle>().is_some() {
        return imported_lookup::<C, false>(rt, consts, || unreachable!("handle path skips cache closure"), name)?.index();
    }
    let typed = consts.downcast::<lean::ImportedConsts<lean::ConstantInfo>>().map_err(Trap)?;
    imported_lookup::<C, false>(rt, consts, || typed.cache(), name)?.index()
}

lean_rt::prim! {
    /// `@[extern "lean_mark_non_native_module"]`: no-op in Leap (all modules run through Leap's interpreter/JIT).
    pub(super) fn mark_non_native_module[C: Core](rt: H<C>) for lean_rt::overrides::MarkNonNativeModule => (_mod, _w) -> Obj<Any> {
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `@[extern "lean_imported_consts_cache_new"]`: allocate an owned `LookupCache`.
    pub(super) fn imported_consts_cache_new[C: Core](rt: H<C>) for lean_rt::overrides::ImportedConstsCacheNew => (_w) -> Obj<Any> {
        Ok(lookup_cache())
    }
}

lean_rt::prim! {
    /// `@[extern "lean_imported_consts_find_entry_cached"]`
    pub(super) fn imported_consts_find_entry_cached[C: Core](rt: H<C>) for lean_rt::overrides::ImportedConstsFindEntryCached => (cache_opt, root, name) -> Obj<lean_rt::view::Opt<lean_rt::view::Prod<lean::ConstantInfo, lean_rt::view::Nat>>> {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        match imported_lookup::<C, true>(rt, root.erase(), || cache_opt, name)? {
            ImportedLookup::Lean(val) => val.downcast().map_err(Trap),
            ImportedLookup::Native(None) => Ok(Obj::none()),
            ImportedLookup::Native(Some(entry)) => {
                let ci = indexed_constant_obj(&mut rt.host, entry.constant, entry.axiom);
                Ok(Obj::some(Obj::pair(ci, Obj::<lean_rt::view::Nat>::of_u64(entry.position as u64))))
            }
        }
    }
}

lean_rt::prim! {
    /// `@[extern "lean_imported_consts_find_mod_idx_cached"]`
    pub(super) fn imported_consts_find_mod_idx_cached[C: Core](rt: H<C>) for lean_rt::overrides::ImportedConstsFindModIdxCached => (cache_opt, root, name) -> Obj<lean_rt::view::Nat> {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let idx = imported_lookup::<C, false>(rt, root.erase(), || cache_opt, name)?.index()?;
        Ok(Obj::<lean_rt::view::Nat>::of_u64(idx.map_or(0, |p| (p as u64) + 1)))
    }
}

lean_rt::prim! {
    /// `@[extern "lean_imported_extra_consts_find_entry_cached"]`
    pub(super) fn imported_extra_consts_find_entry_cached[C: Core](rt: H<C>) for lean_rt::overrides::ImportedExtraConstsFindEntryCached => (cache_opt, root, name) -> Obj<lean_rt::view::Opt<lean_rt::view::Prod<Any, lean_rt::view::Nat>>> {
        if let Some(r) = root.erase().external::<realize::Root>() {
            let _meter = super::meters::enter(super::meters::Kind::Environment);
            return realize::with_scope(rt, r.get().id, |rt| {
                let Some(pos) = imported_extra_mod_idx(rt, name.erase())? else {
                    return Ok(Obj::none());
                };
                Ok(Obj::some(Obj::pair(Obj::scalar(0), Obj::<lean_rt::view::Nat>::of_u64(pos as u64))))
            });
        }
        let val = cached_imported_lookup(rt, cache_opt, root.erase(), name)?;
        val.downcast().map_err(Trap)
    }
}

lean_rt::prim! {
    /// `@[extern "lean_imported_extra_consts_find_mod_idx_cached"]`
    pub(super) fn imported_extra_consts_find_mod_idx_cached[C: Core](rt: H<C>) for lean_rt::overrides::ImportedExtraConstsFindModIdxCached => (cache_opt, root, name) -> Obj<lean_rt::view::Nat> {
        if let Some(r) = root.erase().external::<realize::Root>() {
            let _meter = super::meters::enter(super::meters::Kind::Environment);
            let idx = realize::with_scope(rt, r.get().id, |rt| imported_extra_mod_idx(rt, name.erase()))?;
            return Ok(Obj::<lean_rt::view::Nat>::of_u64(idx.map_or(0, |p| (p as u64) + 1)));
        }
        let val = cached_imported_lookup(rt, cache_opt, root.erase(), name)?;
        let r = val.borrow();
        if r.is_scalar() {
            return Ok(Obj::<lean_rt::view::Nat>::of_u64(0));
        }
        let idx = r.field(0).field(1).downcast::<lean_rt::view::Nat>().map_err(Trap)?;
        let n = idx.to_machine::<u64>().unwrap_or(0).saturating_add(1);
        Ok(Obj::<lean_rt::view::Nat>::of_u64(n))
    }
}

fn module_idx_of<C: Core>(rt: &mut Rt<H<C>>, module: Name, n: Ref<'_>, c: Name) -> R<Option<usize>> {
    imported(rt, module)?;
    // A constant: the position of the first of the module's imports, in its import order, that holds it
    // (`finalizeImport`'s `const2ModIdx.insertIfNew` over the imports' constants), which for a constant several
    // imports realized independently need not be the module that declared it first in the build.
    let positions = &rt.host.exts.headers[&module.0].by_native_module;
    if let Some(res) = rt.host.elab_ref().m.module_holder_pos(c, module, positions) {
        return Ok(res);
    }
    // A name no import whose data the module loads has: the module whose IR declares it (`extraConstNames`), an
    // auxiliary declaration of the compiler, or a declaration of an import loaded for its IR only, whose IR data names
    // every declaration it compiled.
    match extra_owner(rt, n) {
        Some(i) => Ok(rt.host.exts.headers[&module.0].image_pos.get(&i).copied()),
        None => Ok(build_ir_owner(rt, module, n, c)),
    }
}

/// Where module `module`'s imports define function `f`, which compiled code of the module may call: the import whose
/// compiled code it is, as `getModuleIdxFor?` answers ([`module_idx_of`]: the holder of a declaration, the module
/// whose IR declares a function a compiler made); none when no import has `f`.
pub(crate) fn ir_definer<C: Core>(rt: &mut Rt<H<C>>, module: Name, f: Name) -> R<Option<Name>> {
    let n = super::syntax::lean_name_owned(&mut rt.host, f);
    let Some(p) = module_idx_of(rt, module, n.borrow().erase(), f)? else { return Ok(None) };
    Ok(rt.host.exts.headers[&module.0].by_native_module.iter().find_map(|(&m, &k)| (k == p).then_some(m)))
}

/// The interface of leap's compiled code of function `f` of module `definer`, from that module's own IR (its `.ir`'s
/// counterpart, every declaration with its body), not an importer's view of it, which of a `module` imported at the
/// exported level holds bodiless externs: LeapMeta's `irSig`, and with `via` its `irVia`; none when it has no IR of `f`.
/// A module of this build's has its IR among the build's; one of the dependency set, in its image.
pub(crate) fn ir_head<C: Core>(rt: &mut Rt<H<C>>, definer: Name, f: Name, via: bool) -> R<Option<(String, Option<String>)>> {
    let name = super::syntax::lean_name_owned(&mut rt.host, f);
    if let Some(d) = build_ir_decl(rt, name.borrow().erase()) {
        let d = d.downcast::<lean_rt::views::IrDecl>().map_err(lean_rt::interp::Trap)?;
        let sig = lean_rt::calls::ir_sig(rt, d)?.borrow().as_str().to_owned();
        let via = if via { lean_rt::calls::ir_via(rt, d.to_owned())?.borrow().get().map(|v| v.as_str().to_owned()) } else { None };
        return Ok(Some((sig, via)));
    }
    let text = rt.elab().m.st_ref().names.display(definer).to_string();
    let Some(&i) = module_indices(rt).get(&text) else { return Ok(None) };
    let root = rt.host.im.modules()[i].ir.root();
    let data = root.downcast::<lean_rt::views::ModuleData>().map_err(|e| Trap(format!("{text}'s IR: {e}")))?;
    let head = super::stock::ir_heads_at(rt, data, &[f])?.pop().flatten();
    Ok(head.map(|(sig, v)| (sig, if via { v } else { None })))
}

/// Whether `n` (a Lean name, borrowed) is a constant of one of the build's modules: one the elaborator has that no
/// image declares.
pub fn is_build_constant<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_, lean::Name>) -> bool {
    let c = native_name_ref(&mut rt.host, n);
    match rt.elab().m.module_of(c) {
        Some(m) => {
            let m = rt.elab().m.st_ref().names.display(m);
            !module_indices(rt).contains_key(&m)
        }
        None => rt.elab().m.find(c).is_some(),
    }
}

/// Whether a native `Name` has a string component that makes dotted-string flattening ambiguous
/// (empty, containing `.`, or all ASCII digits).
fn has_ambiguous_dotted_component(names: &crate::name::Names, mut n: Name) -> bool {
    while !n.is_anon() {
        if let crate::name::Part::Str(sym) = names.part(n) {
            let s = names.sym_str(sym);
            if s.is_empty() || s.contains('.') || s.bytes().all(|b| b.is_ascii_digit()) {
                return true;
            }
        }
        n = names.prefix(n);
    }
    false
}

/// The position among module `module`'s imports of the first build module whose IR declares `n` (a Lean name,
/// borrowed).
fn build_ir_owner<C: Core>(rt: &mut Rt<H<C>>, module: Name, n: Ref<'_>, c: Name) -> Option<usize> {
    if rt.host.exts.artifacts.ir_owners.is_empty() && !rt.host.exts.has_unresolved_ir_unknown() {
        return None;
    }
    let key = ir_name_key_ref(n);
    if rt.host.exts.has_unresolved_ir_unknown() && rt.host.exts.artifacts.ir_owners.get(key).is_none() {
        ensure_ir_for_name(rt, n, key, Some(module));
    }
    let owners = rt.host.exts.artifacts.ir_owners.get(key)?;
    let build_pos = &rt.host.exts.headers[&module.0].build_pos;
    let mut candidates = smallvec::SmallVec::<[(ModuleId, usize); 1]>::new();
    for &id in owners.as_slice() {
        if let Some(&idx) = build_pos.get(&id) {
            candidates.push((id, idx));
        }
    }
    candidates.sort_unstable_by_key(|&(_, idx)| idx);
    for (id, idx) in candidates {
        // Mapped IR always gets an exact name check. Only an unmapped owner
        // needs to know whether the dotted spelling alone is ambiguous.
        if rt.host.exts.artifacts.module_ir_entries.get(&id).is_none() {
            if !has_ambiguous_dotted_component(&rt.elab().m.st_ref().names, c) {
                return Some(idx);
            }
            ensure_module_ir_by_id(rt, id);
            if rt.host.exts.artifacts.module_ir_entries.get(&id).is_none() {
                return Some(idx);
            }
        }
        if find_ir_decl_in_module(rt, id, n).is_some() {
            return Some(idx);
        }
    }
    None
}

/// Build the import caches that depend only on the images: by name, the image entry table of each
/// extension the images hold entries of. The build's zygote builds them before it forks, so that
/// the processes it forks for the modules inherit them instead of each building its own. Per-module
/// IR entries (`ir_entries`) stay lazy so unused IR sections are never faulted into the page cache.
pub fn build_image_caches<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    // By name, for every extension the images hold entries of: one a module's header registers is registered only
    // in the lane that builds the module, at an index of its own.
    let names = rt.host.im.extension_names().map_err(|e| Trap(e.to_string()))?;
    for name in names {
        image_entry_table(rt, &name)?;
    }
    ensure_is_artifact_module(rt);
    // A build fixes its module set before forking. LSP workers add the edited module after
    // forking, so they compute image membership on first use in the worker.
    if super::is_multi_module_build() {
        rt.host.exts.ensure_ir_regions(&rt.host.im);
    }
    module_indices(rt);
    let n_im = rt.host.im.modules().len();
    for i in 0..n_im {
        let lean_name = rt.host.im.module_name(i);
        let text = lean_rt::name::to_string(lean_name);
        let native = {
            let names = &rt.elab().m.st_ref().names;
            let mut n = Name::ANON;
            let mut ok = true;
            for part in text.split('.') {
                if let Some(next) = names.find_str(n, part) {
                    n = next;
                } else {
                    ok = false;
                    break;
                }
            }
            ok.then_some(n)
        };
        if let Some(native) = native {
            let idx = rt.host.exts.module_indices.get(&text).copied();
            let id = rt.host.exts.intern_module(&text);
            rt.host.exts.image_by_name.insert(native, idx);
            rt.host.exts.module_id_by_name.insert(native, id);
        }
    }
    Ok(())
}

fn ensure_is_artifact_module<C: Core>(rt: &mut Rt<H<C>>) {
    let n = rt.host.im.modules().len();
    if rt.host.exts.is_artifact_module.len() == n {
        return;
    }
    let flags: Vec<bool> = (0..n).map(|i| {
        let text = rt.host.im.module_name(i).to_string();
        super::artifact_module(&text)
    }).collect();
    rt.host.exts.is_artifact_module = flags;
}

fn summary_exporter<C: Core>(rt: &Rt<H<C>>) -> u32 {
    rt.find_str("Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_5")
        .expect("scoped extension summary exporter")
}

/// The summary exporter captures the scoped extension it summarizes. Lean appends
/// `moduleSummary` before any macro scopes, and unrelated extensions can use that suffix.
fn summarized_extension(exporter: u32, export: Ref<'_>) -> Option<Ref<'_>> {
    let (f, arity, fixed) = export.closure_info()?;
    if f != exporter { return None; }
    assert_eq!((arity, fixed), (5, 3), "scoped summary exporter layout");
    let [ext, _, _] = export.children_slice() else { unreachable!() };
    let ext = ext.downcast::<lean::ScopedEnvExtension<Any, Any, Any>>().expect("summarized scoped extension");
    Some(ext.ext().erase())
}

/// Probe currently registered unmodified non-scoped, non-decoded persistent extensions once in the zygote so
/// forked lanes skip the `Leap.recordsExportUnsafe(..., #[])` probe on ~130 core extensions during `module_export`.
pub fn warm_unmodified_export_empty<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let env = env_root.ref_handle();
    let r = lean_rt::calls::pexts_ref(rt)?;
    let pexts = r.borrow().get_owned();
    let extra_uses = super::extra_mod_uses_name(rt)?;
    let empty = Obj::<lean_rt::view::Array<Any>>::array_of(std::iter::empty());
    let pexts = pexts.borrow();
    let n = pexts.len();
    let start = rt.host.exts.warmed_unmodified_pexts;
    if n <= start {
        return Ok(());
    }
    let exporter = summary_exporter(rt);
    for p in pexts.iter().skip(start) {
        let i = ext_idx(p.to_env_extension().erase());
        if rt.host.exts.unmodified_export_empty.contains(&i) {
            continue;
        }
        let name = name_text(p.name().erase());
        if name == EXPORTED_AXIOMS
            || summarized_extension(exporter, p.export_entries_fn()).is_some()
            || (extra_uses != name && decoded(rt, &name)?)
            || scoped_descr(rt, i)?.is_some()
        {
            continue;
        }
        let Ok(out) = lean_rt::calls::records_export_unsafe(rt, env.to_owned(), p.to_owned(), empty.borrow(), Erased) else { continue };
        let Ok(out) = super::io_value(rt, out, "zygote unmodified export probe") else { continue };
        let out_r = out.borrow();
        let all_empty = (0..3).all(|j| out_r.field(j).array_size() == 0);
        if all_empty {
            rt.host.exts.unmodified_export_empty.insert(i);
        }
    }
    rt.host.exts.warmed_unmodified_pexts = n;
    Ok(())
}

/// Pre-populate image-module entries in `image_by_name`, `imported_modules`, and already-mapped
/// `artifact_module_data` once in the zygote so forked lanes hit shared read-only caches in `build_imported`.
pub fn warm_imported_image_caches<C: Core>(rt: &mut Rt<H<C>>) {
    use crate::modules::IrPhases;
    module_indices(rt);
    ensure_is_artifact_module(rt);
    let n_im = rt.host.im.modules().len();
    for i in 0..n_im {
        let im_name = rt.host.im.module_name(i);
        let text = lean_rt::name::to_string(im_name);
        let idx = rt.host.exts.module_indices.get(&text).copied();
        let native = super::syntax::native_name_ref(&mut rt.host, im_name);
        rt.host.exts.image_by_name.insert(native, idx);
        let Some(i) = idx else { continue };
        let src = Src::Image(u32::try_from(i).expect("image module index"));
        let _ = imported_module_cached(rt, src, native, true, true, false, IrPhases::All, true);
        let _ = imported_module_cached(rt, src, native, false, true, false, IrPhases::All, true);
        if rt.host.exts.is_artifact_module[i]
            && let Some(parts) = rt.host.im.modules()[i].mapped_olean()
        {
            let _ = artifact_module_data(rt, i, true, parts[2].root());
            let _ = artifact_module_data(rt, i, false, parts[0].root());
        }
    }
    rt.host.exts.name_cache_len = rt.elab().m.st_ref().names.len();
    // Pre-compute entry keys along the shared dependency-image layer for every registered scoped extension
    // so forked lanes stop walking at the shared dependency prefix instead of re-walking ~1,500 image layers.
    if ensure_scoped_descrs(rt).is_ok() {
        ensure_import_layers(rt);
        let dep_layer = rt.host.exts.scoped_dependency_layer;
        if dep_layer != 0 {
            let ext_ids: Vec<usize> = rt.host.exts.scoped_descrs.as_ref().map(|m| m.keys().copied().collect()).unwrap_or_default();
            let mut chain = Vec::new();
            let mut cur = dep_layer;
            while cur != 0 {
                chain.push(cur);
                cur = rt.host.exts.imports.node(cur).parent();
            }
            chain.reverse();
            let empty = empty_array();
            for i in ext_ids {
                if rt.host.exts.cached_entry_key(i, dep_layer).is_some() {
                    continue;
                }
                let Ok(Some(p)) = persistent_ext(rt, i) else { continue };
                let name = name_text(p.ref_handle().field(1));
                let Ok(table) = image_entry_table(rt, &name) else { continue };
                let mut key = 0usize;
                for &layer in &chain {
                    let source = rt.host.exts.imports.node(layer).source();
                    let entries = match source {
                        ImportSource::Image(m, private) => table.get(m, private).map_or(empty, Persistent::get),
                        ImportSource::Entries(..) => empty,
                    };
                    if !entries.same(empty) && entries.array_size() > 0 {
                        key = rt.host.exts.nonempty_entry_key(i, key, entries, false);
                    }
                    rt.host.exts.cache_entry_key(i, layer, key);
                }
            }
        }
    }
}

/// Pre-populate `image_by_name`, `module_id_by_name`, `build_data`, and `imported_modules` for a
/// restored build module once in the zygote so forked lanes do not rebuild and CoW-dirty them.
pub fn warm_restored_module_caches<C: Core>(rt: &mut Rt<H<C>>, module: &str) {
    use crate::modules::IrPhases;
    if module.is_empty() {
        return;
    }
    let mut native = Name::ANON;
    for part in module.split('.') {
        let Some(next) = rt.elab().m.st_ref().names.find_str(native, part) else {
            return;
        };
        native = next;
    }
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.image_by_name.insert(native, None);
    rt.host.exts.module_id_by_name.insert(native, id);
    let src = Src::Build(native, id);
    let _ = imported_module_cached(rt, src, native, true, true, false, IrPhases::All, true);
    if rt.elab().m.module_is_module(native).is_some() {
        let _ = build_module_data(rt, native, id, Some(OLeanLevel::Private));
    }
}

/// Compile and cache the native `.so` for precompiled build module `module` inside the lane that produced it,
/// so the single-threaded zygote and downstream importers hit the cached `.so` instead of stalling on `opt`/`llc`.
pub fn warm_precompiled_module<C: Core>(rt: &mut Rt<H<C>>, module: &str) {
    if !super::precompiled::is_precompiled(module) {
        return;
    }
    let mut native = Name::ANON;
    for part in module.split('.') {
        let Some(next) = rt.elab().m.st_ref().names.find_str(native, part) else {
            return;
        };
        native = next;
    }
    if let Some(decls) = module_ir_entries(rt, module, "Lean.IR.declMapExt")
        && let Some(&content) = rt.host.exts.artifacts.module_names.ids.get(module)
            .and_then(|id| rt.host.exts.artifacts.module_entries_content.get(id))
        && let Ok(decls) = decls.downcast::<lean_rt::view::Array<Any>>()
    {
        let n = super::syntax::lean_name_owned(&mut rt.host, native);
        let exports = super::precompiled::exports(module_private_entries(rt, module, "Lean.exportAttr"));
        super::precompiled::load(rt, module, n.borrow(), decls, &exports, content);
    }
}

/// External objects standing for an artifact image's `ModuleData` at a level ([`artifact_module_data`]).
pub const K_MODULE_DATA: usize = 13;

/// A `ModuleData` at a level: its module, whether the level is the private one, its root (an artifact image's part,
/// or a build module's fields but its constants) and the fields made so far (null until made).
struct ModuleDataView {
    source: ModuleDataSource,
    private: bool,
    root: Ref<'static>,
    fields: [Option<Ref<'static>>; 7],
}

/// Where a `ModuleData`'s module comes from: an artifact image, by its index, or the build, by the module's name.
#[derive(Clone, Copy)]
enum ModuleDataSource { Image(usize), Build(Name), Ir(Name, ModuleId) }

/// The `ModuleData` Lean code gets for artifact image `i` at the level imported (private or exported), `root` its
/// part: an external object whose fields are made on first projection ([`module_data_field`]), so that a module whose
/// Lean code reads no import's constants pays nothing for them. One per image and level, persistent.
fn artifact_module_data<C: Core>(rt: &mut Rt<H<C>>, i: usize, private: bool, root: Ref<'static>) -> Ref<'static> {
    if let Some(&o) = rt.host.exts.module_data_objects.get(&(i, private)) { return o; }
    let o = super::handles::uncounted(|| module_data_external(rt, ModuleDataSource::Image(i), private, root));
    rt.host.exts.module_data_objects.insert((i, private), o);
    o
}

/// A persistent `ModuleData` external object of `source` at level `private`, `root` its part.
fn module_data_external<C: Core>(rt: &mut Rt<H<C>>, source: ModuleDataSource, private: bool, root: Ref<'static>) -> Ref<'static> {
    let k = rt.host.exts.module_data_views.len();
    rt.host.exts.module_data_views.push(ModuleDataView { source, private, root, fields: [None; 7] });
    Obj::external_fields(K_MODULE_DATA, k, 0).persist()
}

/// Field `i` of the `ModuleData` external `o` (borrowed; [`artifact_module_data`]), made on first projection, as Lean's
/// `.olean` part has it, whichever module's Lean code reads it: its imports and entries, the names of the module's
/// constants at the part's level (those the part exports, in their exported form, every one at the private level) in
/// `mkModuleData`'s order (`Leap.moduleDataOrder`) with their `ConstantInfo`s, and its IR's auxiliary declarations
/// (`extraConstNames`).
pub(super) fn module_data_field<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>, i: usize) -> R<Ref<'static>> {
    let Some((_, k)) = o.external_word() else { return trap("a ModuleData that is not an external object") };
    let field = *rt.host.exts.module_data_views[k].fields.get(i).ok_or_else(|| Trap(format!("ModuleData field {i}")))?;
    if let Some(field) = field { return Ok(field); }
    let ModuleDataView { source, private, root, .. } = rt.host.exts.module_data_views[k];
    let field = import_work(rt, |rt| -> R<Ref<'static>> {
    let field = match source {
        ModuleDataSource::Build(m) | ModuleDataSource::Ir(m, _) => match i {
            lean_rt::region::module_data::IMPORTS => {
                let modules = rt.elab().m.installed_modules().expect("installed module directory");
                let (_, imports) = modules.direct_imports(modules.index(m).expect("a build module's imports"));
                let imports: Vec<Obj> = imports.iter().map(|&(i, public, all, meta)| {
                    import_obj(super::syntax::lean_name_owned(&mut rt.host, i).erase(), all, public, meta)
                }).collect();
                Obj::array(imports.into_iter()).persist()
            }
            // ImportedModule.mainModule? uses mkIRData when the import loads only IR.
            // Every compiled declaration is an extra name and none is a kernel constant.
            _ if let ModuleDataSource::Ir(_, id) = source => {
                match i {
                    lean_rt::region::module_data::EXTRA_CONST_NAMES => {
                        let decls = module_ir_entries_by_id(rt, id, "Lean.IR.declMapExt").unwrap_or_else(empty_array);
                        Obj::array((0..decls.array_size()).map(|k| decls.array_get(k).field(0).to_owned())).persist()
                    }
                    lean_rt::region::module_data::ENTRIES => {
                        ensure_module_ir_by_id(rt, id);
                        let entries = rt.host.exts.artifacts.module_ir_entries.get(&id).map_or(&[][..], |p| &p[..]);
                        let fields = entries.iter().map(|&(ext, es)| (rt.host.exts.artifacts.ext_names.name(ext), es.get())).collect();
                        module_data_entries(fields)
                    }
                    _ => root.field(i),
                }
            }
            lean_rt::region::module_data::CONST_NAMES => part_constant_names(rt, m, private)?.persist(),
            lean_rt::region::module_data::CONSTANTS => {
                let names = module_data_field(rt, o, lean_rt::region::module_data::CONST_NAMES)?;
                part_constant_infos(rt, m, private, names).persist()
            }
            lean_rt::region::module_data::EXTRA_CONST_NAMES => empty_array(),
            lean_rt::region::module_data::ENTRIES => {
                let text = rt.elab().m.st_ref().names.display(m);
                let mut exts = Vec::new();
                if let Some(id) = rt.host.exts.artifacts.module_names.ids.get(text.as_str()).copied() {
                    ensure_module_entries_by_id(rt, id);
                    ensure_module_cold_entries_by_id(rt, id);
                    let level = OLeanLevel::declaration(private) as usize;
                    if let Some(parts) = rt.host.exts.artifacts.module_entries.get(&id) {
                        exts.extend(parts[level].iter().map(|&(ext_id, es)| (rt.host.exts.artifacts.ext_names.name(ext_id), es.get())));
                    }
                    if let Some(parts) = rt.host.exts.artifacts.module_cold_entries.get(&id) {
                        exts.extend(parts[level].iter().map(|&(ext_id, es)| (rt.host.exts.artifacts.ext_names.name(ext_id), es.get())));
                    }
                }
                module_data_entries(exts)
            }
            lean_rt::region::module_data::CONST_TRIE | lean_rt::region::module_data::EXTRA_CONST_TRIE => Ref::scalar(0),
            _ => return Err(Trap(format!("ModuleData field {i}"))),
        },
        ModuleDataSource::Image(image) => match i {
            lean_rt::region::module_data::IMPORTS
            | lean_rt::region::module_data::ENTRIES
            | lean_rt::region::module_data::CONST_TRIE
            | lean_rt::region::module_data::EXTRA_CONST_TRIE => root.field(i),
            lean_rt::region::module_data::CONST_NAMES => {
                let module = image_module(rt, image);
                part_constant_names(rt, module, private)?.persist()
            }
            lean_rt::region::module_data::CONSTANTS => {
                let names = module_data_field(rt, o, lean_rt::region::module_data::CONST_NAMES)?;
                let module = image_module(rt, image);
                part_constant_infos(rt, module, private, names).persist()
            }
            lean_rt::region::module_data::EXTRA_CONST_NAMES => {
                let extra = image_extra_names(rt, image);
                Obj::array(extra.into_iter().map(|n| n.to_owned())).persist()
            }
            _ => return Err(Trap(format!("ModuleData field {i}"))),
        },
    };
    Ok(field)
    })?;
    rt.host.exts.module_data_views[k].fields[i] = Some(field);
    o.record_external_field(i, field);
    Ok(field)
}

fn module_data_entries(mut fields: Vec<(&str, Ref<'static>)>) -> Ref<'static> {
    fields.sort_unstable_by(|a, b| a.0.cmp(b.0));
    Obj::array(fields.into_iter().map(|(ext, es)| {
        Obj::ctor(0, [Obj::<lean::Name>::of_str(ext).erase(), es.to_owned()], 0)
    })).persist()
}

/// Artifact image `image`'s module's constants as its part of level `private` holds them.
fn image_module<C: Core>(rt: &mut Rt<H<C>>, image: usize) -> Name {
    let text = rt.host.im.module_name(image).to_string();
    crate::meta::discr::parse_name(&mut rt.elab().m.st().names, &text)
}

/// `ModuleData.constNames` of module `m`'s part of level `private`: its constants as the part holds them, whoever
/// reads it ([`Core::module_part_constant_names`]), in `mkModuleData`'s order (`Leap.moduleDataOrder`), without
/// decoding any constant bodies or types.
fn part_constant_names<C: Core>(rt: &mut Rt<H<C>>, m: Name, private: bool) -> R<Obj> {
    let names: Vec<_> = rt.elab().m.module_part_constant_names(m, private).into_iter().map(|n| super::syntax::lean_name_owned(&mut rt.host, n)).collect();
    let names = Obj::<lean_rt::view::Array<lean::Name>>::array_of(names.into_iter());
    Ok(lean_rt::calls::module_data_order(rt, names, private)?.erase())
}

/// `ModuleData.constants` of module `m`'s part of level `private`, in the order of its names `names` (borrowed).
fn part_constant_infos<C: Core>(rt: &mut Rt<H<C>>, m: Name, private: bool, names: Ref<'_>) -> Obj {
    let forms: FxHashMap<Name, (usize, bool)> = {
        let e = &rt.elab().m;
        e.module_part_forms(m, private).into_iter().map(|(i, axiom)| (e.env().name_at(i), (i, axiom))).collect()
    };
    let objects: Vec<Obj> = (0..names.array_size()).map(|k| {
        let n = super::syntax::native_name_ref(&mut rt.host, names.array_get(k));
        let (i, axiom) = forms[&n];
        indexed_info(&mut rt.host, i, axiom).expect("imported module constant").into_obj()
    }).collect();
    Obj::array(objects.into_iter())
}

/// If `mdata` is a `K_MODULE_DATA` external view, return its native module name and whether it is the private part.
pub(super) fn module_data_info<C: Core>(rt: &mut Rt<H<C>>, mdata: Ref<'_, lean_rt::views::ModuleData>) -> Option<(Name, bool)> {
    let (K_MODULE_DATA, k) = mdata.erase().external_word()? else { return None };
    let ModuleDataView { source, private, .. } = rt.host.exts.module_data_views[k];
    let module = match source {
        ModuleDataSource::Image(i) => image_module(rt, i),
        ModuleDataSource::Build(m) => m,
        ModuleDataSource::Ir(..) => return None,
    };
    Some((module, private))
}

/// Owned `ConstantInfo` for imported constant index `i` (with lazy type/value roots if undecoded).
pub(super) fn indexed_constant_obj<C: Core>(h: &mut H<C>, i: usize, axiom: bool) -> Obj<lean_rt::views::ConstantInfo> {
    Constant::from(indexed_info(h, i, axiom).expect("imported module constant")).into_info()
}

/// `ModuleData.isModule` of the `ModuleData` external `o` (borrowed; [`artifact_module_data`]): its part's.
pub(super) fn module_data_is_module<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> u64 {
    let Some((_, k)) = o.external_word() else { return 0 };
    rt.host.exts.module_data_views[k].root.scalar_field::<u8>(7, 0) as u64
}

impl Exts {
    /// Index the address ranges of the mapped IR and signature parts without reading either part.
    fn ensure_ir_regions(&mut self, images: &Images) {
        if !self.ir_regions.is_empty() { return; }
        self.ir_regions = images.modules().iter().enumerate()
            .flat_map(|(i, m)| [Some(m.ir), m.ir_sig].into_iter().flatten().map(move |r| (r.begin, r.begin + r.size, i)))
            .collect();
        self.ir_regions.sort_unstable();
        self.is_build_image = images.modules().iter().map(|m| super::is_build_module(&m.name.to_string())).collect();
    }
}

/// The image whose IR declares `n` (a Lean name, borrowed), an auxiliary declaration of the compiler, when it is not
/// a build module: the first in the images' order, as the runtime's directory of imported functions keeps a name's
/// first declaration. The directory and the declaration's address answer it, so that no image's IR is read for it.
fn extra_owner<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_>) -> Option<usize> {
    if let Some(&i) = rt.host.exts.extra_owners.get(&lean_rt::name::AnyNameRef(n)) { return Some(i); }
    let n_name = n.downcast::<lean::Name>().ok()?;
    let id = rt.find_name(n_name)? as usize;
    let fun = &rt.fns[id];
    let (name, declaration) = (fun.name(), fun.head.as_ref()?.source_addr());
    rt.host.exts.ensure_ir_regions(&rt.host.im);
    let regions = &rt.host.exts.ir_regions;
    let &(_, end, i) = regions.get(regions.partition_point(|r| r.0 <= declaration).checked_sub(1)?)?;
    if declaration >= end || rt.host.exts.is_build_image.get(i).copied().unwrap_or(false) { return None; }
    // The function's name is the image's, persistent: the record outlives the borrowed `n`.
    rt.host.exts.extra_owners.insert(NameKey::of(name), i);
    Some(i)
}

/// The auxiliary declarations of the compiler image `i`'s IR has (`ModuleData.extraConstNames`), in order, borrowed. An
/// artifact's IR has no `extraConstNames`: its declarations without a constant of the environment are those.
fn image_extra_names<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> Vec<Ref<'static>> {
    if super::artifact_ir(&rt.host.im.module_name(i).to_string()) {
        let Some(decls) = rt.host.im.ir_extension_entry("Lean.IR.declMapExt", i).ok().flatten() else { return Vec::new() };
        return auxiliary_ir_names(rt, decls.get());
    }
    let names = rt.host.im.modules()[i].ir.root().field(lean_rt::region::module_data::EXTRA_CONST_NAMES);
    (0..names.array_size()).map(|k| names.array_get(k)).collect()
}

/// The names of the IR declarations `decls` (`declMapExt` entries, borrowed) without a constant of the environment, in
/// order, borrowed. A name the native name table lacks has no constant, so the test adds none of them to the table.
fn auxiliary_ir_names<'a, C: Core>(rt: &mut Rt<H<C>>, decls: Ref<'a>) -> Vec<Ref<'a>> {
    (0..decls.array_size()).map(|k| decls.array_get(k).field(0))
        .filter(|&n| {
            super::syntax::known_native_name(&mut rt.host, n).is_none_or(|native| rt.elab().m.env().index_of(native).is_none())
        })
        .collect()
}

/// `Environment.const2ModIdx` of module `module`'s imports (owned by the cache), as Lean's `finalizeImport` builds it,
/// for Lean code that reads the map itself rather than asking it about a name (`modules_contains`).
pub(super) fn imported_const2modidx<C: Core>(rt: &mut Rt<H<C>>) -> R<State> {
    let module = rt.elab().module;
    if let Some((m, map)) = &rt.host.exts.imported_const2modidx && *m == module.0 {
        return Ok(map.clone());
    }
    let map = module_const2modidx(rt)?;
    rt.host.exts.imported_const2modidx = Some((module.0, map.clone()));
    Ok(map)
}

/// `Environment.importedExtraConsts` of the current module's imports, as Lean's `finalizeImport` builds it.
pub(super) fn module_const2modidx<C: Core>(rt: &mut Rt<H<C>>) -> R<State> {
    let module = rt.elab().module;
    import_work(rt, |rt| -> R<State> {
        // Each module's `extraConstNames`, at its position.
        let srcs: Vec<Src> = imported(rt, module)?.srcs.iter().map(|s| s.0).collect();
        let extra: Vec<Obj> = srcs.into_iter().map(|src| {
            let names: Vec<Obj> = match src {
                Src::Image(i) => image_extra_names(rt, i as usize).into_iter().map(Ref::to_owned).collect(),
                Src::Build(_, id) => {
                    match module_ir_entries_by_id(rt, id, "Lean.IR.declMapExt") {
                        Some(decls) => auxiliary_ir_names(rt, decls).into_iter().map(Ref::to_owned).collect(),
                        None => Vec::new(),
                    }
                }
            };
            Obj::array(names.into_iter())
        }).collect();
        let extra = Obj::array(extra.into_iter());
        let extra = extra.borrow().downcast::<lean_rt::view::Array<lean_rt::view::Array<lean::Name>>>().map_err(Trap)?;
        let map = rt.with_imported_thunks(|rt| lean_rt::calls::imported_extra_consts(rt, extra.to_owned()))?;
        Ok(State::from(map.erase()))
    })
}

/// Per-extension cached metadata for single-module entry lookups (`single_module_decl_entries`).
struct ExtEntryMeta {
    name: std::rc::Rc<str>,
    is_cold: bool,
    image_table: Option<std::rc::Rc<ImageEntryTable>>,
    ext_id: Option<u16>,
}

/// Build the indexed public/private views of an extension from its immutable sparse directory.
fn image_entry_table<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> R<std::rc::Rc<ImageEntryTable>> {
    let slot = rt.host.exts.image_entry_tables.entry(name.to_string());
    match slot {
        std::collections::hash_map::Entry::Occupied(e) => Ok(e.get().clone()),
        std::collections::hash_map::Entry::Vacant(e) => {
            let entries = rt.host.im.extension_entries(name).map_err(|e| lean_rt::interp::Trap(e.to_string()))?;
            let deferred = rt.host.im.deferred_cold(name);
            let source = (!deferred.is_empty()).then(|| (rt.host.im.clone(), name.to_string()));
            Ok(e.insert(std::rc::Rc::new(ImageEntryTable::with_deferred(entries, deferred, source))).clone())
        }
    }
}

/// An image's declarations at the level visible in the current environment.
fn visible_image_entries<C: Core>(rt: &Rt<H<C>>, module: usize, table: &ImageEntryTable) -> Option<Persistent> {
    let private = match &rt.host.exts.visible {
        None => true,
        Some(v) => *v.get(&module)?,
    };
    table.get(module, private)
}

/// An IR image's imported entries are indexed in `Images::ir_entry_directory()` (cached in
/// `olean-entries.bin`) so querying extensions absent from `Section::Ir` faults zero IR pages.
fn ir_entries<C: Core>(rt: &Rt<H<C>>, module: usize, name: &str) -> Option<Persistent> {
    rt.host.im.ir_extension_entry(name, module).ok().flatten()
}

/// The identity of the records log of module `module`: its length and the revision that made it.
fn record_key(module: &str) -> super::RecordKey {
    super::RECORDS.with(|records| records.borrow().get(module).map_or_else(Default::default, |log| log.key))
}

fn ensure_import_layers<C: Core>(rt: &mut Rt<H<C>>) {
    if rt.host.exts.layers_ready {
        return;
    }
    let mut layer = 0;
    for i in 0..rt.host.im.modules().len() {
        let private = match &rt.host.exts.visible {
            Some(v) => match v.get(&i) { Some(&p) => p, None => continue },
            None => true,
        };
        layer = rt.host.exts.imports.extend(layer, ImportSource::Image(i, private));
    }
    rt.host.exts.dependency_layer = layer;
    rt.host.exts.layers_ready = true;
    // The build's modules the current one imports, by the entries each exported when it ended.
    let mut layer = rt.host.exts.dependency_layer;
    for &(module, private) in rt.host.exts.project.iter() {
        layer = rt.host.exts.imports.extend(layer, ImportSource::Entries(module, private));
    }
    rt.host.exts.entries_layer = layer;
    // Without a module view every image is imported, in the images' order.
    if rt.host.exts.order.is_empty() {
        (rt.host.exts.scoped_dependency_layer, rt.host.exts.scoped_entries_layer) =
            (rt.host.exts.dependency_layer, rt.host.exts.entries_layer);
        return;
    }
    let current = rt.host.exts.main_module;
    let (mut dependency, mut entries) = (0, 0);
    for (module, private) in rt.host.exts.order.clone().iter().copied() {
        let ls = &mut rt.host.exts.imports;
        if let Some(&i) = rt.host.exts.artifacts.module_names.images[module.0 as usize].as_ref() {
            let source = ImportSource::Image(i, private);
            let d = dependency;
            dependency = ls.extend(d, source);
            entries = if entries == d { dependency } else { ls.extend(entries, source) };
            continue;
        }
        if Some(&module) != current.as_ref() { entries = rt.host.exts.imports.extend(entries, ImportSource::Entries(module, private)); }
    }
    (rt.host.exts.scoped_dependency_layer, rt.host.exts.scoped_entries_layer) = (dependency, entries);
}

/// The entries build module `module` exports to extension `name` at the private level or the exported one
/// (borrowed), with `is_cold` and interned `ext_id` already resolved by the caller.
fn module_entries_fast<C: Core>(
    rt: &mut Rt<H<C>>, module: ModuleId, private: bool, name: &str, is_cold: bool, ext_id: &mut Option<u16>,
) -> Ref<'static> {
    let level = OLeanLevel::declaration(private);
    if is_cold
        && let Some(es) = module_cold_entries_opt_fast(rt, module, level, name, ext_id)
    {
        return es.unwrap_or_else(empty_array);
    }
    if rt.host.exts.artifacts.module_entries.get(&module).is_none() {
        ensure_module_entries_by_id(rt, module);
        if ext_id.is_none() {
            *ext_id = rt.host.exts.artifacts.ext_names.get(name);
        }
    }
    if let Some(id) = *ext_id
        && let Some(es) = rt.host.exts.artifacts.module_entries.get(&module)
            .and_then(|parts| lookup_entry_part(&parts[level as usize], id))
    {
        return es;
    }
    if name == "Lean.IR.declMapExt"
        && let Some(es) = module_ir_entries_by_id(rt, module, name)
    {
        return es;
    }
    empty_array()
}

fn non_empty_array(o: Ref<'_>) -> bool {
    !o.same(empty_array()) && o.array_size() > 0
}

/// Ensure the per-view inverted index of non-empty non-cold build-module entries is built for the active view.
fn ensure_project_ext_index<C: Core>(rt: &mut Rt<H<C>>) {
    let valid = rt.host.exts.project_ext_index.as_ref().is_some_and(|idx| {
        crate::shared::Shared::ptr_eq(&idx.project, &rt.host.exts.project)
            && idx.main_module == rt.host.exts.main_module
            && idx.entries_revision == rt.host.exts.artifacts.entries_revision
    });
    if valid {
        return;
    }
    let project = rt.host.exts.project.clone();
    let main_module = rt.host.exts.main_module;
    let entries_revision = rt.host.exts.artifacts.entries_revision;
    let mut by_ext: Vec<Vec<(ModuleId, Ref<'static>)>> = rt.host.exts.project_ext_index.take()
        .map(|mut old| {
            for v in &mut old.by_ext {
                v.clear();
            }
            old.by_ext
        })
        .unwrap_or_default();
    let ext_len = rt.host.exts.artifacts.ext_names.len();
    if by_ext.len() < ext_len {
        by_ext.resize_with(ext_len, Vec::new);
    }
    for &(m, private) in project.iter() {
        if Some(m) == main_module {
            continue;
        }
        let level = OLeanLevel::declaration(private) as usize;
        let parts = if let Some(parts) = rt.host.exts.artifacts.module_entries.get(&m) {
            Some(parts)
        } else {
            ensure_module_entries_by_id(rt, m);
            let new_len = rt.host.exts.artifacts.ext_names.len();
            if by_ext.len() < new_len {
                by_ext.resize_with(new_len, Vec::new);
            }
            rt.host.exts.artifacts.module_entries.get(&m)
        };
        if let Some(parts) = parts {
            for &(ext_id, arr) in parts[level].iter() {
                let arr = arr.get();
                debug_assert!(non_empty_array(arr));
                by_ext[ext_id as usize].push((m, arr));
            }
        }
    }
    rt.host.exts.project_ext_index = Some(ProjectExtIndex { project, main_module, entries_revision, by_ext });
}

/// Whether any imported build module in the current view exports non-empty entries for extension `name`.
fn has_project_entries<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> bool {
    let is_cold = is_cold_entry_ext(name);
    if !is_cold && name != "Lean.IR.declMapExt" {
        ensure_project_ext_index(rt);
        let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(name) else {
            return false;
        };
        return rt.host.exts.project_ext_index.as_ref()
            .and_then(|idx| idx.by_ext.get(ext_id as usize))
            .is_some_and(|v| !v.is_empty());
    }
    let project = rt.host.exts.project.clone();
    let main_module = rt.host.exts.main_module;
    let mut ext_id = rt.host.exts.artifacts.ext_names.get(name);
    for &(m, private) in project.iter() {
        if Some(m) == main_module {
            continue;
        }
        if non_empty_array(module_entries_fast(rt, m, private, name, is_cold, &mut ext_id)) {
            return true;
        }
    }
    false
}

/// Collect the sparse non-empty `(ModuleId, entries)` pairs for extension `name` across the current view's
/// imported build modules, in import order.
fn collect_project_entries<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> Vec<(ModuleId, Ref<'static>)> {
    let is_cold = is_cold_entry_ext(name);
    if !is_cold && name != "Lean.IR.declMapExt" {
        ensure_project_ext_index(rt);
        let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(name) else {
            return Vec::new();
        };
        return rt.host.exts.project_ext_index.as_ref()
            .and_then(|idx| idx.by_ext.get(ext_id as usize))
            .cloned()
            .unwrap_or_default();
    }
    let project = rt.host.exts.project.clone();
    let main_module = rt.host.exts.main_module;
    let mut ext_id = rt.host.exts.artifacts.ext_names.get(name);
    let mut out = Vec::new();
    for &(m, private) in project.iter() {
        let es = module_entries_fast(rt, m, private, name, is_cold, &mut ext_id);
        if non_empty_array(es) {
            out.push((m, es));
        }
    }
    out
}

/// The entries build module `module` exports to extension `name` at the private level or the exported one
/// (borrowed).
fn module_entries<C: Core>(rt: &mut Rt<H<C>>, module: ModuleId, private: bool, name: &str) -> Ref<'static> {
    let is_cold = is_cold_entry_ext(name);
    let mut ext_id = rt.host.exts.artifacts.ext_names.get(name);
    module_entries_fast(rt, module, private, name, is_cold, &mut ext_id)
}

lean_rt::prim! {
    /// `false`: kernel diagnostics are off.
    fn kernel_diag[C: Core](rt: H<C>, _env: Ref) -> u8 {
        Ok(0)
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.whnf (env) (lctx) (e)` (`lean_kernel_whnf`): the kernel's weak head normal form of `e` in the
    /// local context `lctx`, or its exception.
    pub(super) fn kernel_whnf[C: Core](rt: H<C>) for lean_rt::overrides::KernelWhnf => (env, lctx, e) -> Obj<lean::Except<Any, lean::Expr>> {
        result_as(kernel_query(rt, Env::of(env.borrow())?, lctx.borrow(), &[e.borrow().erase()], crate::kernel::Op::Whnf)?)
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.isDefEq (env) (lctx) (a) (b)` (`lean_kernel_is_def_eq`): whether the kernel finds `a` and `b`
    /// definitionally equal in the local context `lctx`, or its exception.
    pub(super) fn kernel_is_def_eq[C: Core](rt: H<C>) for lean_rt::overrides::KernelIsDefEq => (env, lctx, a, b) -> Obj<lean::Except<Any, Any>> {
        result_as(kernel_query(rt, Env::of(env.borrow())?, lctx.borrow(), &[a.borrow().erase(), b.borrow().erase()], crate::kernel::Op::IsDefEq)?)
    }
}

enum KernelRefusal {
    Engine(crate::meta::Ex),
    WideProjection(crate::expr::Expr),
}

fn kernel_refusal<C: Core>(rt: &mut Rt<H<C>>, lctx: Ref<'_, lean::LocalContext>, refusal: KernelRefusal) -> R<Obj> {
    let ex = match refusal {
        KernelRefusal::Engine(e) => {
            let text = super::messages::ex_text(rt, &e);
            let report = rt.elab().m.take_kernel_report();
            super::kernel_exception::exception_object(rt, report.as_ref(), &text)?
        }
        KernelRefusal::WideProjection(e) => {
            let projection = super::handles::term(&mut rt.host, e);
            super::kernel_exception::invalid_projection(rt, lctx, projection)?
        }
    };
    Ok(Obj::ctor(0, [ex], 0))
}

/// Expose a projection under head beta/zeta and annotations without evaluating its operand.
fn expose_query_head<C: Core>(m: &mut C, mut e: crate::expr::Expr) -> crate::meta::R<crate::expr::Expr> {
    use crate::expr::E;
    loop {
        if !m.tick() {
            return Err(m.limit_error("type checker: whnf"));
        }
        let (head, args) = m.st_ref().app_args(e);
        let next = if args.is_empty() {
            match m.st_ref().get(head) {
                E::Let(_, _, value, body, _) => m.st().instantiate1(body, value),
                E::MData(_, body) => body,
                _ => e,
            }
        } else {
            m.st().beta_zeta(head, &args)
        };
        if next == e {
            return Ok(e);
        }
        e = next;
    }
}

/// Indices outside the kernel's field-index type cannot reduce or typecheck. Handle
/// syntactically stuck heads and structural equality before sending queries to the kernel.
fn query_projection<C: Core>(m: &mut C, terms: &mut [crate::expr::Expr], op: crate::kernel::Op) -> Option<Result<crate::kernel::Answer, KernelRefusal>> {
    use crate::expr::{E, ProjIndex};
    use crate::kernel::{Answer, Op};
    if !terms.iter().any(|&e| m.st_ref().ex.has_wide_projection(e)) {
        return None;
    }
    let same = |m: &C, terms: &[crate::expr::Expr]| {
        matches!(terms, &[a, b] if crate::meta::alpha_eq(m.st_ref(), a, b, &mut FxHashSet::default()))
    };
    if matches!(op, Op::IsDefEq) && same(m, terms) {
        return Some(Ok(Answer::IsDefEq(true)));
    }
    for term in terms.iter_mut() {
        match expose_query_head(m, *term) {
            Ok(e) => *term = e,
            Err(e) => return Some(Err(KernelRefusal::Engine(e))),
        }
    }
    let first = terms.iter().find_map(|&e| m.st_ref().wide_projection(e))?;
    Some(match op {
        Op::Whnf if matches!(m.st_ref().get(m.st_ref().app_fn(terms[0])), E::Proj(_, ProjIndex::Big(_), _)) => {
            Ok(Answer::Whnf(terms[0]))
        }
        Op::Whnf if matches!(m.st_ref().get(terms[0]), E::Lam(..) | E::Pi(..)) => Ok(Answer::Whnf(terms[0])),
        Op::IsDefEq if same(m, terms) => Ok(Answer::IsDefEq(true)),
        _ => Err(KernelRefusal::WideProjection(first)),
    })
}

/// A query takes its environment as a value. Even two environments that
/// contain the same names can select different installations of those names.
fn with_kernel_environment<C: Core, T>(
    rt: &mut Rt<H<C>>, env: Env<'_>, query: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<T> {
    if !env.engine() { return query(rt); }
    realize::with_environment(rt, env, |rt| {
        let view = hidden_constants(rt, env.epoch());
        let outer = rt.elab().m.replace_branch_view(view);
        let result = super::proof_worker::Owners::submit_prefix(rt).and_then(|()| query(rt));
        super::leave_caller(rt, outer);
        result
    })
}

fn kernel_query<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, lctx: Ref<'_, lean::LocalContext>, args: &[Ref<'_>], op: crate::kernel::Op) -> R<Obj> {
    drop(rt.elab().m.take_kernel_report());
    let saved = rt.elab().m.lctx();
    let result = with_kernel_environment(rt, env, |rt| {
        let ctx = super::state::to_ctx_typed(rt, lctx)?;
        rt.elab().m.set_lctx(ctx);
        let terms = args[..op.arity()].iter().map(|&t| super::handles::to_expr(&mut rt.host, t)).collect::<R<Vec<_>>>()?;
        let mut terms: Vec<_> = terms.into_iter().map(|e| super::boundary::in_context(rt, e)).collect();
        if let Some(result) = query_projection(&mut rt.elab().m, &mut terms, op) {
            return Ok(result);
        }
        Ok(rt.elab().m.kernel_query(&terms, op).map_err(KernelRefusal::Engine))
    });
    rt.elab().m.set_lctx(saved);
    Ok(match result? {
        Ok(crate::kernel::Answer::Whnf(e)) => Obj::ctor(1, [expr(&mut rt.host, e).erase()], 0),
        Ok(crate::kernel::Answer::IsDefEq(b)) => Obj::ctor(1, [Obj::scalar(usize::from(b))], 0),
        Ok(crate::kernel::Answer::Checked) => return trap("kernel query: `Kernel.check` is `kernel_check`"),
        Err(e) => return kernel_refusal(rt, lctx, e),
    })
}

lean_rt::prim! {
    /// `Kernel.check (env) (lctx) (e)`: the kernel's full check of `e`, with its type or the kernel's exception as a pure
    /// `Except` result.
    pub(super) fn kernel_check[C: Core](rt: H<C>) for lean_rt::overrides::KernelCheck => (env, lctx, e) -> Obj<lean::Except<Any, lean::Expr>> {
        result_as(kernel_check_in(rt, Env::of(env.borrow())?, lctx.borrow(), e.borrow().erase())?)
    }
}

fn kernel_check_in<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, lctx: Ref<'_, lean::LocalContext>, term: Ref<'_>) -> R<Obj> {
    drop(rt.elab().m.take_kernel_report());
    let saved = rt.elab().m.lctx();
    let result = with_kernel_environment(rt, env, |rt| {
        let ctx = super::state::to_ctx_typed(rt, lctx)?;
        rt.elab().m.set_lctx(ctx);
        let e = super::handles::to_expr(&mut rt.host, term)?;
        // The term's free variable names, as the local context's declarations (`boundary::in_context`).
        let e = super::boundary::in_context(rt, e);
        let mut roots = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = roots.pop() {
            if !seen.insert(x) { continue }
            use crate::expr::E;
            match rt.elab().m.st_ref().get(x) {
                E::Const(n, _) | E::Proj(n, _, _) if hidden(rt, env, n) => return trap("kernel check: constant outside the supplied environment"),
                E::Proj(_, crate::expr::ProjIndex::Big(_), _) => return Ok(Err(KernelRefusal::WideProjection(x))),
                E::App(f, a) => roots.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => roots.extend([t, b]),
                E::Let(_, t, v, b, _) => roots.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => roots.push(x),
                E::FVar(i) => {
                    let Some(i) = rt.elab().m.local_fvar(ctx, i) else { continue };
                    let d = rt.elab().m.fdecl(i).clone();
                    roots.push(d.ty);
                    roots.extend(d.val);
                }
                _ => {}
            }
        }
        Ok(rt.elab().m.check_with_kernel(e).map_err(KernelRefusal::Engine))
    });
    rt.elab().m.set_lctx(saved);
    if rt.trace_frames {
        eprintln!("[kernel] check {}", if result.is_ok() { "passed" } else { "rejected" });
    }
    Ok(match result? {
        Ok(ty) => Obj::ctor(1, [expr(&mut rt.host, ty).erase()], 0),
        Err(e) => return kernel_refusal(rt, lctx, e),
    })
}

// `replayConsts (dest oldEnv newEnv) (skipExisting) (world) : BaseIO Environment` (a `BaseIO` result, so not an
// `EST.Out`): `dest` at a new constants epoch that sees what `newEnv` sees and `oldEnv` does not, as Aesop's proof
// extraction carries the constants a rule application added (a realization among them) to the final environment.
lean_rt::prim! {
    fn replay_consts[C: Core](rt: H<C>, dest: Obj, old_env: Obj, new_env: Obj, _skip_existing: u8, _w: Erased) -> Obj {
        let checked_env = Env::of(dest.borrow())?;
        let (old, new) = (old_env.borrow(), new_env.borrow());
        let exts = &rt.host.exts;
        let (dest_epoch, old_epoch, new_epoch) = (checked_env.epoch(), Env::of(old)?.epoch(), Env::of(new)?.epoch());
        // An environment sees what its ancestors see.
        if exts.sees_epoch(old_epoch, new_epoch) || exts.sees_epoch(dest_epoch, new_epoch) {
            return Ok(dest);
        }
        let (old, new) = (Env::of(old)?.constants(), Env::of(new)?.constants());
        let bindings = &constants_ref(new).bindings;
        let mut names: Vec<(usize, Name)> = bindings.iter()
            .filter(|&(&n, _)| exts.hidden_at(old, Name(n)))
            .filter_map(|(&n, b)| b.seen_by(&exts.epochs, new_epoch).map(|b| (b.epoch, Name(n)))).collect();
        if names.is_empty() {
            return Ok(dest);
        }
        names.sort_unstable();
        let names: Vec<Name> = names.into_iter().map(|(_, n)| n).collect();
        let module = rt.elab().module;
        let installations = installed(rt, names.iter().copied());
        let epoch = rt.host.exts.enter_constants_epoch(module, dest_epoch, &installations);
        // `replayKernel` runs each extension's `replay?` on the copied constants: the records of the realizations
        // among them are the result's (a map declaration extension's entries for those names, `congrKindsExt`'s
        // among them), at its epoch, which sees none of the layers holding them (`dest` does not see `new_env`).
        let realized: Vec<Name> = names.iter().copied()
            .filter(|n| rt.elab().command.realized_by.get(n).is_some_and(|r| !r.records.is_empty())).collect();
        if !realized.is_empty() {
            let entered = super::layers::enter(rt);
            for n in realized {
                rt.elab().copy_realization_records(n);
            }
            if let Some(layer) = super::layers::leave(rt, entered) {
                bind_record_layer_at(rt, layer, epoch);
            }
        }
        let out = with_epoch(rt, checked_env, epoch);
        let replays = capture_realization_ext_replays(rt, old_env.borrow(), new_env.borrow())?;
        if !replays.is_empty() {
            return apply_realization_ext_replays(rt, out, &names, &replays);
        }
        Ok(out)
    }
}

/// Captured Lean `EnvExtension.replay?` delta for an extension modified during a realization or replay.
#[derive(Clone)]
pub(super) struct RealizationExtReplay {
    ext: Obj,
    replay: Obj,
    old_state: Obj,
    new_state: Obj,
}

fn env_extensions_array<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj> {
    let f = match rt.host.exts.env_exts_ref_fn {
        Some(f) => f,
        None => {
            let f = super::fun(rt, "_private.Lean.Environment.0.Lean.EnvExtension.envExtensionsRef");
            rt.host.exts.env_exts_ref_fn = Some(f);
            f
        }
    };
    let fun: lean_rt::typed::Fun<(), Obj<lean_rt::view::StRef<Any>>> = rt.typed_fn(f);
    let r = rt.call_fn(fun, ())?;
    Ok(r.borrow().get_owned())
}

fn capture_realization_ext_replays<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env1: Ref<'_>) -> R<Vec<RealizationExtReplay>> {
    let checked0 = Env::of(env0)?;
    let checked1 = Env::of(env1)?;
    if lean_states(checked0.exts()) || lean_states(checked1.exts()) {
        return Ok(Vec::new());
    }
    let (v0, v1) = (exts_version(checked0.exts())?, exts_version(checked1.exts())?);
    if v1 == v0 || v1 == 0 || v1 & (1 << 63) != 0 {
        return Ok(Vec::new());
    }
    let idxs: Vec<usize> = rt.host.exts.versions[v1 - 1].keys().copied()
        .filter(|&i| realize::version_state(rt, v1, i) != realize::version_state(rt, v0, i))
        .collect();
    if idxs.is_empty() {
        return Ok(Vec::new());
    }
    let all_exts = env_extensions_array(rt)?;
    let all_len = all_exts.borrow().array_size();
    let mut targets: Vec<(Obj, Obj)> = Vec::new();
    for i in idxs {
        if i >= all_len { continue; }
        let ext = all_exts.borrow().array_get(i);
        let replay_opt = ext.field(3);
        if replay_opt.is_scalar() { continue; }
        targets.push((ext.to_owned(), replay_opt.field(0).to_owned()));
    }
    if targets.is_empty() {
        return Ok(Vec::new());
    }
    sync_version(rt, v0)?;
    sync_version(rt, v1)?;
    let mut out = Vec::with_capacity(targets.len());
    for (ext, replay) in targets {
        let old_state = env_state(rt, ext.borrow(), v0, checked0)?.into_obj();
        let new_state = env_state(rt, ext.borrow(), v1, checked1)?.into_obj();
        out.push(RealizationExtReplay { ext, replay, old_state, new_state });
    }
    Ok(out)
}

fn apply_realization_ext_replays<C: Core>(
    rt: &mut Rt<H<C>>, mut env: Obj, made: &[Name], replays: &[RealizationExtReplay],
) -> R<Obj> {
    if replays.is_empty() {
        return Ok(env);
    }
    let mut consts_list = Obj::scalar(0);
    for &c in made.iter().rev() {
        let cn = super::syntax::lean_name_owned(&mut rt.host, c).erase();
        consts_list = Obj::ctor(1, [cn, consts_list], 0);
    }
    for r in replays {
        let checked = Env::of(env.borrow())?;
        if lean_states(checked.exts()) {
            break;
        }
        let v = exts_version(checked.exts())?;
        sync_version(rt, v)?;
        let cur = env_state(rt, r.ext.borrow(), v, checked)?.into_obj();
        let next = rt.apply_obj(
            r.replay.clone(),
            [r.old_state.clone(), r.new_state.clone(), consts_list.clone(), cur],
        )?;
        let checked = Env::of(env.borrow())?;
        let new_exts = set_owned_version(rt, checked.exts().to_owned(), r.ext.borrow(), next)?;
        let owner = rt.tasks.owner_id();
        env = with_env_kernel(&mut rt.host.exts, owner, env.borrow(), |k| replace_field(k, 3, new_exts));
    }
    Ok(env)
}

/// The index of an `EnvExtension` (borrowed).
#[inline(always)]
fn ext_idx(ext: Ref<'_>) -> usize {
    ext.field(0).unbox()
}

#[inline(always)]
pub(crate) fn exts_version(exts: Ref<'_>) -> R<usize> {
    match exts.external::<Version>() {
        Some(v) => Ok(v.get().index),
        None => trap("extension states that are not the engine's"),
    }
}

/// The live module and frozen contexts publish their roots at the source.
/// Only numbered versions have a separate table to revisit on publication.
pub(super) fn published_extension(ext: Ref<'_>) -> bool {
    exts_version(ext).is_ok_and(|v| v == 0 || v & realize::FROZEN != 0)
}

/// The extensions of `indices` whose states environments `env0` and `env` (both borrowed) may read differently, decided
/// without building any (`state_of`'s cases). Both read one state when they read the same version at the same epoch,
/// or, for ordinary versions over the module's live states, when the versions hold the same state of the extension or
/// neither holds one of its own. Lean's own states, a frozen or checked version, the language server's frozen
/// versions, a realization's scope and retired records seen at another epoch count as different.
pub(super) fn differing_extension_states<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>, indices: &[usize]) -> R<Vec<usize>> {
    let checked = Env::of(env0)?;
    let (exts0, exts) = (checked.exts(), env.exts());
    if lean_states(exts0) || lean_states(exts) { return Ok(indices.to_vec()); }
    let (v0, v) = (exts_version(exts0)?, exts_version(exts)?);
    // The states can differ by retired records only if one environment sees a record the other does not: whether a
    // record is still kept (some environment, an info tree's or a message's, holds its epoch) must not decide it.
    let (e0, e1) = (checked.epoch(), env.epoch());
    let exts_ = &rt.host.exts;
    let same_epoch = e0 == e1 || exts_.retired.iter().all(|r| exts_.sees_epoch(e0, r.epoch) == exts_.sees_epoch(e1, r.epoch));
    if v == v0 && same_epoch { return Ok(Vec::new()); }
    sync_version(rt, v0)?;
    sync_version(rt, v)?;
    let special = |rt: &Rt<H<C>>, version: usize| version & (1 << 63) != 0
        || rt.host.exts.checked_views.contains_key(&version)
        || rt.host.exts.frozen_lsp_versions.contains(&version)
        || realize::extension_scope(rt, version) != 0;
    if !same_epoch || special(rt, v0) || special(rt, v) { return Ok(indices.to_vec()); }
    // A version holds the states set in it; one it does not hold, it reads from the module's live states (version 0).
    let at = |rt: &Rt<H<C>>, version: usize, index: usize| realize::version_state(rt, version, index)
        .or_else(|| rt.host.exts.base.get(&index).cloned());
    Ok(indices.iter().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect())
}

/// The `Lean.Parser.parserExtension` entries (`addSyntaxNodeKind`, `addToken`, etc.) a Lean command added between
/// `env0` and `env`, in insertion order, with their scope kind.
pub(in crate::elab) fn added_parser_entries<C: Core>(
    rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>, idx: usize,
) -> R<Vec<(crate::parse::state::Entry, crate::parse::module::Kind)>> {
    use crate::parse::{engine::Behavior, module::Kind, state::Entry};
    use lean_rt::views as lean;
    let checked0 = Env::of(env0)?;
    let (v0, v1) = (exts_version(checked0.exts())?, exts_version(env.exts())?);
    if v1 == v0 || v1 == 0 || v1 & (1 << 63) != 0 {
        return Ok(Vec::new());
    }
    let at = |rt: &Rt<H<C>>, v: usize| realize::version_state(rt, v, idx).or_else(|| rt.host.exts.base.get(&idx).cloned());
    let Some(s1) = at(rt, v1) else { return Ok(Vec::new()) };
    let s0 = at(rt, v0);
    type PS = lean::PersistentEnvExtensionState<lean::ScopedEntry<lean::ParserOLeanEntry>, lean::ScopedStateStack<lean::ParserOLeanEntry, Any, Any>>;
    let ps1: Ref<'_, PS> = s1.ref_handle().downcast().map_err(Trap)?;
    let stop = match &s0 {
        Some(s) => {
            let ps0: Ref<'_, PS> = s.ref_handle().downcast().map_err(Trap)?;
            Some(ps0.state().new_entries().addr())
        }
        None => None,
    };
    let mut raw = Vec::new();
    let mut cur = ps1.state().new_entries();
    while let Some((head, tail)) = cur.uncons() {
        if stop == Some(cur.addr()) {
            break;
        }
        raw.push(head);
        cur = tail;
    }
    raw.reverse();
    let mut out = Vec::with_capacity(raw.len());
    for e in raw {
        let (kind, entry_obj) = match e.view() {
            lean::ScopedEntryView::Global(g) => (Kind::Global, g.field0()),
            lean::ScopedEntryView::Scoped(s) => (Kind::Scoped(super::syntax::native_name_ref(&mut rt.host, s.field0())), s.field1()),
        };
        let entry = match entry_obj.view() {
            lean::ParserOLeanEntryView::Token(t) => Entry::Token(t.val().as_str().into()),
            lean::ParserOLeanEntryView::Kind(k) => Entry::Kind(super::syntax::native_name_ref(&mut rt.host, k.val())),
            lean::ParserOLeanEntryView::Category(c) => Entry::Category {
                cat: super::syntax::native_name_ref(&mut rt.host, c.cat_name()),
                decl: super::syntax::native_name_ref(&mut rt.host, c.decl_name()),
                behavior: match c.behavior() {
                    0 => Behavior::Default,
                    1 => Behavior::Symbol,
                    2 => Behavior::Both,
                    b => return Err(Trap(format!("a parser category's behavior {b}"))),
                },
            },
            lean::ParserOLeanEntryView::Parser(p) => Entry::Parser {
                cat: super::syntax::native_name_ref(&mut rt.host, p.cat_name()),
                decl: super::syntax::native_name_ref(&mut rt.host, p.decl_name()),
                prio: p.prio().small().ok_or_else(|| Trap("a parser's priority out of range".into()))? as u32,
            },
        };
        out.push((entry, kind));
    }
    Ok(out)
}

/// The extension states of the four elaborator-attribute extensions (`termElabAttribute`, `macroAttribute`,
/// `commandElabAttribute`, `tacticElabAttribute`) in `env_obj` when it is an ordinary version with no retired records.
/// Returns `None` for non-ordinary/frozen/scoped environments so callers fall back to a per-conversion cache.
pub(super) fn elaborator_exts_key<C: Core>(rt: &mut Rt<H<C>>, env_obj: Ref<'_>) -> R<Option<[Option<State>; 4]>> {
    const NAMES: [&str; 4] = [
        "Lean.Elab.Term.termElabAttribute",
        "Lean.Elab.macroAttribute",
        "Lean.Elab.Command.commandElabAttribute",
        "Lean.Elab.Tactic.tacticElabAttribute",
    ];
    let indices = match rt.host.info_elab_ext_indices {
        Some(ix) => ix,
        None => {
            let r = lean_rt::calls::pexts_ref(rt)?;
            let pexts = r.borrow().get_owned().erase();
            let pexts = pexts.borrow();
            let mut found = [None; 4];
            for k in 0..pexts.array_size() {
                let p = pexts.array_get(k);
                let name = name_text(p.field(1));
                for (slot, target) in found.iter_mut().zip(NAMES.iter()) {
                    if slot.is_none() && name == *target {
                        *slot = Some(ext_idx(p.field(0)));
                    }
                }
            }
            let [Some(a), Some(b), Some(c), Some(d)] = found else { return Ok(None); };
            let ix = [a, b, c, d];
            rt.host.info_elab_ext_indices = Some(ix);
            ix
        }
    };
    let env = Env::resolve(rt, env_obj)?;
    let exts = env.exts();
    if lean_states(exts) || !rt.host.exts.retired.is_empty() {
        return Ok(None);
    }
    let v = exts_version(exts)?;
    if v & (1 << 63) != 0
        || rt.host.exts.checked_views.contains_key(&v)
        || rt.host.exts.frozen_lsp_versions.contains(&v)
        || realize::extension_scope(rt, v) != 0
    {
        return Ok(None);
    }
    sync_version(rt, v)?;
    let at = |index: usize| realize::version_state(rt, v, index)
        .or_else(|| rt.host.exts.base.get(&index).cloned());
    Ok(Some([at(indices[0]), at(indices[1]), at(indices[2]), at(indices[3])]))
}

/// Extension changes of a checked computation. Slot numbers name values
/// in the result graph. The original environment stays on the command
/// thread and need not be sent back with the changes.
pub(super) struct CheckedChanges(Vec<(usize, usize, bool)>);

impl CheckedChanges {
    pub(super) fn capture<C: Core>(
        rt: &mut Rt<H<C>>, before: Ref<'_>, after: Ref<'_>, roots: &mut reader::Roots,
    ) -> R<Self> {
        let v0 = exts_version(Env::of(before)?.exts())?;
        let v = exts_version(Env::of(after)?.exts())?;
        let mut edits = Vec::new();
        if v != v0 {
            sync_version(rt, v0)?;
            sync_version(rt, v)?;
            for (i, state) in realize::version_states(rt, v) {
                if realize::version_state(rt, v0, i).as_ref() != Some(&state) {
                    edits.push((i, roots.add(state.ref_handle()), rt.host.exts.checked_extensions.contains(&i)));
                }
            }
        }
        Ok(Self(edits))
    }

    pub(super) fn applies_to<C: Core>(&self, rt: &Rt<H<C>>, base: &ExtensionStates) -> bool {
        let current = &rt.host.exts.base;
        current.ptr_eq(base) || self.0.iter().all(|(i, _, _)| current.get(i) == base.get(i))
    }

    /// Build the same extension version the computation would have
    /// produced locally. Record extraction and lifetime promotion have
    /// one implementation for both paths.
    pub(super) fn apply<C: Core>(
        self, rt: &mut Rt<H<C>>, before: &State, values: &[Obj],
    ) -> R<State> {
        if self.0.is_empty() { return Ok(before.clone()); }
        let v = exts_version(Env::of(before.ref_handle())?.exts())?;
        sync_version(rt, v)?;
        let mut states = realize::version_states(rt, v);
        for (i, slot, checked) in self.0 {
            if checked { rt.host.exts.checked_extensions.insert(i); }
            states.insert(i, State::of(values[slot].borrow()));
        }
        let scope = realize::extension_scope(rt, v);
        let extension = rt.host.exts.push_version(states, scope);
        let after = with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), before.ref_handle(), |kernel| {
            replace_field(kernel, 3, extension)
        });
        Ok(State::from(after))
    }
}

/// The persistent extensions (their names, as strings and owned Lean names) whose states environment `env` has
/// changed from those of `env0` (both borrowed).
pub(in crate::elab) fn changed_extensions<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>) -> R<Vec<(String, State, usize)>> {
    changed_extensions_with(rt, env0, env, realize::version_state)
}

/// Extension state differences between `env0` and `env` for a calling-environment overlay.
pub(super) struct OverlayDiff {
    /// Whether both environments are ordinary versions at the same epoch (so `env`'s per-extension states uniquely
    /// determine their diffs against `env0`).
    pub ordinary: bool,
    /// Whether any retired records exist in the module.
    pub has_retired: bool,
    /// Persistent extension indices whose state in `env` differs from `env0`, paired with `env`'s state.
    pub changed: Vec<(usize, Option<State>)>,
    /// Simp-set extension indices whose state may differ from `env0`, paired with `env`'s state when `ordinary`.
    pub compare: Vec<(usize, Option<State>)>,
}

/// Incrementally synchronize `map` (`ext_idx -> (name_text, name_obj)`) with `persistentEnvExtensionsRef`.
/// Returns `true` if new persistent extensions were registered since `*len`.
pub(super) fn sync_pext_names<C: Core>(
    rt: &mut Rt<H<C>>, len: &mut usize, map: &mut FxHashMap<usize, (String, State)>,
) -> R<bool> {
    let r = lean_rt::calls::pexts_ref(rt)?;
    let pexts = r.borrow().get_owned().erase();
    let pexts = pexts.borrow();
    let n = pexts.array_size();
    if n == *len {
        return Ok(false);
    }
    if n < *len {
        map.clear();
        *len = 0;
    }
    for k in *len..n {
        let p = pexts.array_get(k);
        let i = ext_idx(p.field(0));
        let name = p.field(1);
        map.insert(i, (name_text(name), State::of(name)));
    }
    *len = n;
    Ok(true)
}

/// Extension state differences between `env0` and `env` for a calling-environment overlay, without scanning `pexts`.
impl Exts {
    #[inline(always)]
    pub(super) fn has_retired(&self) -> bool { !self.retired.is_empty() }
    #[inline(always)]
    pub(super) fn has_forwarded(&self) -> bool { self.forwarded_prefix.is_some() }

    /// Whether `checked` has the same extension states (and epoch, when retired records exist) that
    /// `env::environment(rt, module)` would construct when `self.envs` has no cached entry for `module`.
    #[inline]
    pub(super) fn matches_module_base(&self, checked: Env<'_>) -> bool {
        if self.forwarded_prefix.is_some() || self.realizations.active != 0 {
            return false;
        }
        let same_exts = match &self.forwarded_exts {
            Some(fexts) => checked.exts().same(fexts.ref_handle()),
            None => exts_version(checked.exts()).ok() == Some(0),
        };
        same_exts && (self.retired.is_empty() || checked.epoch() == self.current_epoch)
    }
}

pub(super) fn overlay_diff<C: Core>(
    rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>, simp_indices: &[usize],
) -> R<OverlayDiff> {
    let checked0 = Env::of(env0)?;
    let (exts0, exts) = (checked0.exts(), env.exts());
    let (v0, v) = (exts_version(exts0)?, exts_version(exts)?);
    let changed = if v == v0 || v == 0 || v & (1 << 63) != 0 {
        Vec::new()
    } else {
        let at_overlay = |rt: &Rt<H<C>>, version: usize, index: usize| {
            if version == 0 {
                rt.host.exts.base.get(&index).cloned()
            } else {
                realize::version_state(rt, version, index)
            }
        };
        let mut out = Vec::new();
        for &i in rt.host.exts.versions[v - 1].keys() {
            let sv = at_overlay(rt, v, i);
            if sv != at_overlay(rt, v0, i) {
                out.push((i, sv));
            }
        }
        out
    };
    let has_retired = !rt.host.exts.retired.is_empty();
    if lean_states(exts0) || lean_states(exts) {
        return Ok(OverlayDiff {
            ordinary: false,
            has_retired,
            changed,
            compare: simp_indices.iter().copied().map(|i| (i, None)).collect(),
        });
    }
    let same_epoch = !has_retired || checked0.epoch() == env.epoch();
    if v == v0 && same_epoch {
        return Ok(OverlayDiff { ordinary: true, has_retired, changed, compare: Vec::new() });
    }
    sync_version(rt, v0)?;
    sync_version(rt, v)?;
    let special = |rt: &Rt<H<C>>, version: usize| version & (1 << 63) != 0
        || rt.host.exts.checked_views.contains_key(&version)
        || rt.host.exts.frozen_lsp_versions.contains(&version)
        || realize::extension_scope(rt, version) != 0;
    if !same_epoch || special(rt, v0) || special(rt, v) {
        return Ok(OverlayDiff {
            ordinary: false,
            has_retired,
            changed,
            compare: simp_indices.iter().copied().map(|i| (i, None)).collect(),
        });
    }
    let at = |rt: &Rt<H<C>>, version: usize, index: usize| realize::version_state(rt, version, index)
        .or_else(|| rt.host.exts.base.get(&index).cloned());
    let mut compare = Vec::new();
    for &i in simp_indices {
        let in_v = v != 0 && rt.host.exts.versions[v - 1].contains_key(&i);
        let in_v0 = v0 != 0 && rt.host.exts.versions[v0 - 1].contains_key(&i);
        if !in_v && !in_v0 {
            continue;
        }
        let sv = at(rt, v, i);
        if sv != at(rt, v0, i) {
            compare.push((i, sv));
        }
    }
    Ok(OverlayDiff { ordinary: true, has_retired, changed, compare })
}

fn changed_extensions_with<C: Core>(
    rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>, at: impl Fn(&Rt<H<C>>, usize, usize) -> Option<State>,
) -> R<Vec<(String, State, usize)>> {
    let (v0, v) = (exts_version(Env::of(env0).map(|e| e.exts())?)?, exts_version(env.exts())?);
    if v == v0 || v == 0 || v & (1 << 63) != 0 {
        return Ok(Vec::new());
    }
    let idxs: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect();
    if idxs.is_empty() { return Ok(Vec::new()); }
    let r = lean_rt::calls::pexts_ref(rt)?;
    let pexts = r.borrow().get_owned().erase();
    let mut out = Vec::new();
    for k in 0..pexts.borrow().array_size() {
        let p = pexts.borrow().array_get(k);
        let i = ext_idx(p.field(0));
        if idxs.contains(&i) {
            let n = p.field(1);
            out.push((name_text(n), State::of(n), i));
        }
    }
    Ok(out)
}

/// The extensions without a persistent part whose states differ between environments `env0` and `env` (borrowed).
pub fn changed_plain_extensions<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Env<'_>) -> R<Vec<usize>> {
    let (v0, v) = (exts_version(Env::of(env0).map(|e| e.exts())?)?, exts_version(env.exts())?);
    if v == v0 || v == 0 || v & (1 << 63) != 0 {
        return Ok(Vec::new());
    }
    let at = |rt: &Rt<H<C>>, v: usize, i: usize| realize::version_state(rt, v, i);
    let idxs: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect();
    let mut out = Vec::new();
    for i in idxs {
        if persistent_ext(rt, i)?.is_none() {
            out.push(i);
        }
    }
    Ok(out)
}

/// Whether two candidate environments `env1` and `env2` (both evolved from `env0` with no native constants added)
/// have structurally identical kernel fields and extension states (both persistent and plain, including completed
/// async checked extensions). Fails closed (`false`) if constants changed or extension versions are non-ordinary.
pub(super) fn environments_equivalent<C: Core>(
    rt: &mut Rt<H<C>>, env0: Ref<'_>, env1: Env<'_>, env2: Env<'_>,
) -> R<bool> {
    let c1 = completed_environment(rt, env0, env1)?;
    let c2 = completed_environment(rt, env0, env2)?;
    let e0 = Env::of(env0)?;
    let e1 = Env::of(c1.borrow())?;
    let e2 = Env::of(c2.borrow())?;
    let same_engine_consts = |e: Env<'_>| {
        if e.constants().same(e0.constants()) {
            return true;
        }
        if !e.engine() || !e0.engine() || e.scope() != e0.scope() {
            return false;
        }
        let epochs = &rt.host.exts.epochs;
        if e.epoch() != e0.epoch() {
            let bindings_unchanged = rt.host.exts.added_at.iter().all(|(_, b)| {
                match (b.seen_by(epochs, e0.epoch()), b.seen_by(epochs, e.epoch())) {
                    (None, None) => true,
                    (Some(a), Some(c)) => a.epoch == c.epoch && a.installation == c.installation,
                    _ => false,
                }
            });
            if !bindings_unchanged {
                return false;
            }
            let new_layers_visible = rt.host.exts.record_layers.bound.iter().any(|b| {
                b.epoch > e0.epoch() && epochs.sees(e.epoch(), b.epoch)
            });
            if new_layers_visible {
                return false;
            }
        }
        true
    };
    let extra_eq = |a: &Option<ExtraConsts>, b: &Option<ExtraConsts>| match (a, b) {
        (None, None) => true,
        (Some(ea), Some(eb)) => ea.len() == eb.len() && ea.iter().all(|(k, va)| {
            eb.get(k).is_some_and(|vb| match (&va.0, &vb.0) {
                (None, None) => true,
                (Some(oa), Some(ob)) => oa.borrow().structurally_equal(ob.borrow()),
                _ => false,
            })
        }),
        _ => false,
    };
    if !same_engine_consts(e1)
        || !same_engine_consts(e2)
        || (e1.engine()
            && e2.engine()
            && !extra_eq(&constants_ref(e1.constants()).extra, &constants_ref(e2.constants()).extra))
    {
        return Ok(false);
    }
    for f in 1..8 {
        if f == 3 {
            continue;
        }
        if !e1.kernel.field(f).structurally_equal(e2.kernel.field(f)) {
            return Ok(false);
        }
    }
    let (v1, v2) = (exts_version(e1.exts())?, exts_version(e2.exts())?);
    if v1 == v2 {
        return Ok(true);
    }
    if v1 == 0 || v2 == 0 || (v1 & (1 << 63)) != 0 || (v2 & (1 << 63)) != 0 {
        return Ok(false);
    }
    sync_version(rt, v1)?;
    sync_version(rt, v2)?;
    let mut keys: Vec<usize> = rt.host.exts.versions[v1 - 1].keys().copied().collect();
    for &k in rt.host.exts.versions[v2 - 1].keys() {
        if !keys.contains(&k) {
            keys.push(k);
        }
    }
    for k in keys {
        match (realize::version_state(rt, v1, k), realize::version_state(rt, v2, k)) {
            (None, None) => {}
            (Some(s1), Some(s2)) if s1.ref_handle().structurally_equal(s2.ref_handle()) => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The index of Lean's `auxLemmasExt`.
fn aux_lemmas_ext_index<C: Core>(rt: &mut Rt<H<C>>) -> R<usize> {
    let ext = lean_rt::calls::aux_lemmas_ext(rt)?;
    Ok(ext_idx(ext.borrow().erase()))
}

/// `auxLemmasExt`'s module state at the start of a forked proof body ([`crate::elab::Elab::aux_lemma_cache_mark`]).
pub(crate) struct AuxLemmaMark {
    index: usize,
    state: Option<State>,
}

impl<C: Core> crate::elab::Elab<C> {
    /// The module's `auxLemmasExt` state as a forked proof body starts, which the body's end restores
    /// ([`Self::restore_aux_lemma_cache`]).
    pub(in crate::elab) fn aux_lemma_cache_mark(&mut self) -> Option<AuxLemmaMark> {
        if !super::Meta::<C>::loaded() { return None; }
        let mut meta = super::Meta::enter(self)?;
        let rt = &mut meta.rt;
        let index = aux_lemmas_ext_index(rt).unwrap_or_else(|e| panic!("meta layer: auxLemmasExt: {e:?}"));
        Some(AuxLemmaMark { index, state: rt.host.exts.base.get(&index).cloned() })
    }
    /// Lean's `auxLemmasExt` as it was at `mark`: what Lean code added to it in a forked proof body stays on the
    /// body's branch (`asyncMode := .local`), as the native elaborator's own auxiliary lemmas do.
    pub(in crate::elab) fn restore_aux_lemma_cache(&mut self, mark: AuxLemmaMark) {
        let Some(mut meta) = super::Meta::enter(self) else { return };
        let rt = &mut meta.rt;
        let result = match mark.state {
            Some(state) => install_state(rt, mark.index, state, "proof branch").map(drop),
            None => {
                rt.host.exts.base.remove(&mark.index);
                Ok(())
            }
        };
        drop(meta);
        result.unwrap_or_else(|e| panic!("meta layer: restoring auxLemmasExt: {e:?}"))
    }
    /// Enter the auxiliary lemma `name` the native elaborator made into the `auxLemmasExt` of the environment Lean
    /// code sees (the caller's in a Lean callback), so that Lean's `mkAuxLemma` finds it as it finds its own.
    pub(in crate::elab) fn share_aux_lemma(&mut self, name: Name, lparams: &[Name], ty: crate::expr::Expr, private: bool, defeq: bool) {
        if !super::Meta::<C>::loaded() { return; }
        let Some(mut meta) = super::Meta::enter(self) else { return };
        let rt = &mut meta.rt;
        let result = (|| -> R<()> {
            let module = rt.elab().module;
            let env = match rt.host.core_state() {
                Some(cell) => cell.borrow().with_value(rt, |st| State::of(st.env())),
                None => environment(rt, module)?,
            };
            let idx = aux_lemmas_ext_index(rt)?;
            let n = super::syntax::lean_name_owned(&mut rt.host, name);
            let ps: Vec<_> = lparams.iter().map(|&p| super::syntax::lean_name_owned(&mut rt.host, p)).collect();
            let ps = Obj::<lean_rt::view::List<lean::Name>>::list_of(ps.into_iter());
            let ty = super::handles::term(&mut rt.host, ty);
            let env1 = lean_rt::calls::add_cached_aux_lemma(rt, env.into_obj(), n, ps, ty, private, defeq)?;
            carry(rt, Env::of(env1.borrow())?, &[idx])
        })();
        drop(meta);
        result.unwrap_or_else(|e| panic!("meta layer: auxLemmasExt entry: {e:?}"))
    }

    /// Look up a lemma created by Lean code in its current environment's `auxLemmasExt`.
    pub(in crate::elab) fn interpreted_aux_lemma(&mut self, ty: crate::expr::Expr, private: bool, defeq: bool) -> Option<Name> {
        if !super::Meta::<C>::loaded() { return None; }
        let mut meta = super::Meta::enter(self)?;
        let rt = &mut meta.rt;
        let result = (|| -> R<Option<Name>> {
            let ext = lean_rt::calls::aux_lemmas_ext(rt)?;
            let module = rt.elab().module;
            let env = environment(rt, module)?;
            let Some(state) = built_state(rt, ext.borrow().erase(), Env::of(env.ref_handle())?)? else { return Ok(None) };
            let ty = super::handles::term(&mut rt.host, ty);
            let state = state.ref_handle().downcast().map_err(Trap)?;
            let name = lean_rt::calls::cached_aux_lemma(rt, state, ty, private, defeq)?;
            let n = super::syntax::native_name_ref(&mut rt.host, name.borrow());
            Ok((n != Name::ANON).then_some(n))
        })();
        drop(meta);
        result.unwrap_or_else(|e| panic!("meta layer: lookup in auxLemmasExt: {e:?}"))
    }
}

pub(super) fn built_state_stamp<C: Core>(rt: &Rt<H<C>>, env: Ref<'_>) -> R<BuiltStateStamp> {
    let v = exts_version(Env::of(env)?.exts())?;
    let exts = &rt.host.exts;
    Ok(BuiltStateStamp {
        base: exts.base.clone(),
        version: realize::version_states(rt, v),
        scope_log: Shared::identity(&exts.scope_log),
        applied: Shared::identity(&exts.applied),
        record_revision: super::record_revision(),
        import_states_len: exts.import_states.len(),
        active_realization: exts.realizations.active,
    })
}

pub(super) fn same_built_state<C: Core>(rt: &Rt<H<C>>, env: Ref<'_>, stamp: &BuiltStateStamp) -> R<bool> {
    let exts = &rt.host.exts;
    if !exts.base.ptr_eq(&stamp.base)
        || !stamp.scope_log.is(&exts.scope_log)
        || !stamp.applied.is(&exts.applied)
        || stamp.record_revision != super::record_revision()
        || stamp.import_states_len != exts.import_states.len()
        || exts.realizations.active != stamp.active_realization
    {
        return Ok(false);
    }
    let v = exts_version(Env::of(env)?.exts())?;
    Ok(realize::same_version_states(rt, v, &stamp.version))
}

/// `BuiltStateStamp` for an engine environment, or `None` for a pure Lean environment whose extension array is immutable.
pub(super) fn try_built_state_stamp<C: Core>(rt: &Rt<H<C>>, env: Ref<'_>) -> Option<BuiltStateStamp> {
    let checked = Env::resolve(rt, env).ok()?;
    let v = checked.exts().external::<Version>()?.get().index;
    let exts = &rt.host.exts;
    Some(BuiltStateStamp {
        base: exts.base.clone(),
        version: realize::version_states(rt, v),
        scope_log: Shared::identity(&exts.scope_log),
        applied: Shared::identity(&exts.applied),
        record_revision: super::record_revision(),
        import_states_len: exts.import_states.len(),
        active_realization: exts.realizations.active,
    })
}

/// Whether `env` still has the same built extension state as `stamp` (`None` matches pure Lean environments).
pub(super) fn same_built_state_opt<C: Core>(rt: &Rt<H<C>>, env: Ref<'_>, stamp: Option<&BuiltStateStamp>) -> bool {
    let Some(stamp) = stamp else { return true };
    let exts = &rt.host.exts;
    if !exts.base.ptr_eq(&stamp.base)
        || !stamp.scope_log.is(&exts.scope_log)
        || !stamp.applied.is(&exts.applied)
        || stamp.record_revision != super::record_revision()
        || stamp.import_states_len != exts.import_states.len()
        || exts.realizations.active != stamp.active_realization
    {
        return false;
    }
    let Ok(checked) = Env::resolve(rt, env) else { return false };
    let Some(v) = checked.exts().external::<Version>().map(|v| v.get().index) else { return false };
    realize::same_version_states(rt, v, &stamp.version)
}

/// The extension index of a `PersistentEnvExtension` (its embedded `EnvExtension` at field 0).
pub(super) fn persistent_ext_idx(ext: Ref<'_>) -> usize {
    ext_idx(ext.field(0))
}

/// Whether `env` belongs to the currently active realization scope (so `exts.base` / `exts.versions` belong to it).
pub(super) fn is_active_scope<C: Core>(rt: &Rt<H<C>>, env: Env<'_>) -> bool {
    env.scope() == 0 || env.scope() == rt.host.exts.realizations.active()
}

/// Fast read-only probe of extension `i`'s currently built state address in `env` without forcing records or scopes.
/// Returns `None` if not yet built or if pending records/scope catch-ups would change its state.
pub(super) fn built_state_snapshot<C: Core>(rt: &Rt<H<C>>, i: usize, env: Ref<'_>) -> R<Option<usize>> {
    let v = exts_version(Env::of(env)?.exts())?;
    let exts = &rt.host.exts;
    if !exts.frozen_lsp_versions.is_empty() && exts.frozen_lsp_versions.contains(&v) {
        if let Some(s) = exts.versions[v - 1].get(&i) {
            return Ok(Some(s.addr()));
        }
        return Ok(exts.import_states.get(&i).map(State::addr));
    }
    if v != 0 && let Some(s) = realize::version_state(rt, v, i) {
        return Ok(Some(s.addr()));
    }
    Ok(exts.base.get(&i).map(State::addr))
}

/// Whether every `(ext_idx, expected_addr)` still has the exact same built state in `env` and no pending records
/// or scope updates invalidate it.
pub(super) fn same_ext_states<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, stamp: &BuiltStateStamp, watched: &[(usize, Option<usize>)]) -> R<bool> {
    if same_built_state(rt, env, stamp)? {
        return Ok(true);
    }
    let exts = &rt.host.exts;
    if !stamp.scope_log.is(&exts.scope_log) || exts.realizations.active != stamp.active_realization {
        return Ok(false);
    }
    for &(i, expected) in watched {
        if built_state_snapshot(rt, i, env)? != expected {
            return Ok(false);
        }
        if expected.is_some() && pending_records(rt, i) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The state of extension `ext` (an `EnvExtension`, borrowed) in environment `env`, when it has been built.
pub(super) fn built_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>) -> R<Option<State>> {
    let version = exts_version(env.exts())?;
    if !rt.host.exts.frozen_lsp_versions.is_empty() && rt.host.exts.frozen_lsp_versions.contains(&version) {
        let i = ext_idx(ext);
        if let Some(s) = rt.host.exts.versions[version - 1].get(&i) {
            return Ok(Some(s.clone()));
        }
        if record_taker(rt, i)?.is_none() {
            return Ok(rt.host.exts.import_states.get(&i).cloned());
        }
    }
    sync_version(rt, version)?;
    if version != 0 && let Some(s) = realize::version_state(rt, version, ext_idx(ext)) {
        return Ok(Some(s));
    }
    realize::with_environment(rt, env, |rt| built_state_active(rt, ext, env))
}

/// The owned state of an environment extension in the caller's environment.
pub(super) fn built_state_view<C: Core>(rt: &mut Rt<H<C>>, ext: Ref, env: Ref) -> R<Option<Obj>> {
    Ok(built_state(rt, ext, Env::of(env)?)?.map(State::into_obj))
}

/// The built state of a `PersistentEnvExtension` in the caller's environment.
pub(super) fn built_persistent_state_view<C: Core>(rt: &mut Rt<H<C>>, ext: Ref, env: Ref) -> R<Option<Obj>> {
    let embedded = ext.field(0);
    built_state_view(rt, embedded, env)
}

fn built_state_active<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>) -> R<Option<State>> {
    let v = exts_version(env.exts())?;
    let i = ext_idx(ext);
    if let Some(s) = realize::version_state(rt, v, i)
    {
        return Ok(Some(s));
    }
    match rt.host.exts.base.get(&i).cloned() {
        Some(s) => {
            let s = if pending_records(rt, i) {
                import_work(rt, |rt| catch_up(rt, i, s))?
            } else { s };
            scope_catch_up(rt, i, s).map(Some)
        }
        None => Ok(None),
    }
}

fn ext_record_bucket_for<C: Core>(rt: &mut Rt<H<C>>, i: usize, p: Ref<'_>) -> u8 {
    if let Some(&b) = rt.host.exts.ext_record_buckets.get(&i) {
        return b;
    }
    let name = name_text(p.field(1));
    let b = super::records::ext_record_bucket(&name);
    rt.host.exts.ext_record_buckets.insert(i, b);
    b
}

/// Imported states need updating only when this module has appended source records targeting extension `i`.
fn pending_records<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> bool {
    let Some(&(ref p, taken)) = rt.host.exts.applied.get(&i) else { return false };
    if taken >= super::record_revision() {
        return false;
    }
    let bucket = if let Some(&b) = rt.host.exts.ext_record_buckets.get(&i) {
        b
    } else {
        let p = p.clone();
        ext_record_bucket_for(rt, i, p.ref_handle())
    };
    let module = rt.elab().module;
    if rt.host.exts.record_module.as_ref().is_none_or(|(name, _)| *name != module) {
        let name = rt.elab().m.st_ref().names.display(module);
        rt.host.exts.record_module = Some((module, name));
    }
    super::last_record_for_bucket(&rt.host.exts.record_module.as_ref().expect("current module").1, bucket) > taken
}

/// Cross the declaration-lifetime boundary when a state enters the module map.
fn install_state<C: Core>(rt: &mut Rt<H<C>>, index: usize, input: State, path: &'static str) -> R<State> {
    if rt.host.exts.base.get(&index).is_some_and(|s| *s == input) {
        return Ok(input);
    }
    let prior = rt.host.exts.base.get(&index).cloned();
    let previous = prior.as_ref().map_or(Ref::scalar(0), |s| s.ref_handle());
    let state = super::meters::publication(index, path, || realize::updated_state(rt, input.ref_handle(), previous),
        |r| r.as_ref().is_ok_and(|(o, _)| o.borrow().same(input.ref_handle())))?.0;
    let state = State::from(state);
    rt.host.exts.base.insert(index, state.clone());
    Ok(state)
}

/// The cached state `s` of extension `i` with the records the current module has added since it was built, each
/// entry added as Lean's `PersistentEnvExtension.addEntry` adds it. Runs after `pending_records`, which names the
/// current module's record log.
fn catch_up<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: State) -> R<State> {
    let taken = match rt.host.exts.applied.get(&i) {
        Some((_, taken)) => *taken,
        None => return Ok(s),
    };
    let bucket = match rt.host.exts.ext_record_buckets.get(&i).copied() {
        Some(b) => b,
        None => {
            let p = rt.host.exts.applied[&i].0.clone();
            ext_record_bucket_for(rt, i, p.ref_handle())
        }
    };
    let mod_name = &rt.host.exts.record_module.as_ref().expect("current module").1;
    if super::last_record_for_bucket(mod_name, bucket) <= taken {
        return Ok(s);
    }
    let bucket_bit = 1u64 << bucket;
    let recs = super::records_after(mod_name, taken);
    let p = rt.host.exts.applied[&i].0.clone();
    let Some(last) = recs.last().map(|r| r.id as usize) else { return Ok(s) };
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    // The state before the first record of a layer Lean code can still drop.
    let settled = rt.host.exts.settled_record_layer;
    if !rt.host.exts.layered_bases.contains_key(&i) && recs.iter().any(|r| r.layer > settled && (super::records::record_bucket_mask(&r.record) & bucket_bit) != 0) {
        let seen = rt.host.exts.scope_seen.get(&i).copied().unwrap_or(0);
        rt.host.exts.layered_bases.insert(i, (s.clone(), taken, seen));
    }
    let st = add_record_entries(rt, &p, s.ref_handle().field(1).to_owned(), env_root.ref_handle(), &recs, Some(bucket_bit))?;
    let out = if st.borrow().same(s.ref_handle().field(1)) {
        s
    } else {
        let state = State::from(Obj::ctor(0, [s.ref_handle().field(0).to_owned(), st], 0));
        install_state(rt, i, state, "catch_up")?
    };
    rt.host.exts.applied.insert(i, (p, last));
    Ok(out)
}

/// The state `st` (owned) of the persistent extension `p` with the entries of the records `recs` for it added, each as
/// Lean's `PersistentEnvExtension.addEntry` adds it, the records' entries encoded in `env` when not cached.
fn add_record_entries<'r, C: Core>(rt: &mut Rt<H<C>>, p: &State, mut st: Obj, env: Ref<'_>, recs: impl IntoIterator<Item = &'r std::sync::Arc<super::Logged>>, bucket_bit: Option<u64>) -> R<Obj> {
    let add = p.ref_handle().field(3).to_owned();
    let ext_name_ref = p.ref_handle().field(1);
    let mut ext_name_lazy: Option<String> = None;
    for rec in recs {
        if let Some(bit) = bucket_bit
            && (super::records::record_bucket_mask(&rec.record) & bit) == 0
        {
            continue;
        }
        if bucket_bit.is_none()
            && rt.host.exts.journal_payloads.get(rec).is_none()
            && !rt.host.exts.record_entries.contains_key(&rec.id)
        {
            let ext_name = ext_name_lazy.get_or_insert_with(|| name_text(ext_name_ref));
            if !super::records::record_could_target(&rec.record, ext_name) {
                continue;
            }
        }
        let es = record_entries(rt, env, rec)?;
        for e in entries_of(es.ref_handle(), ext_name_ref) {
            st = rt.apply_obj(add.clone(), [st, e.to_owned()])?;
        }
    }
    Ok(st)
}

/// The key of the Lean name `n` (borrowed), valid while `n` lives.
fn name_key(n: Ref<'_>) -> NameKey {
    NameKey::of(n.downcast::<lean::Name>().expect("a name"))
}

/// Version `v`, an environment whose Lean code changed the states of some extensions, with the module's records logged
/// since it last took them: its own states of the extensions that take the module's records add their entries in
/// place, as the module's states do (`catch_up`). Native work that Lean code runs adds its records to the environment
/// the Lean code goes on with, as Lean's `modifyEnv` does. Every read of a version's states and every version made
/// from one takes them first, so a version holds each record once; a version takes only its own context's records.
fn sync_version<C: Core>(rt: &mut Rt<H<C>>, v: usize) -> R<()> {
    if v == 0 || v & (1 << 63) != 0 { return Ok(()); }
    let now = super::record_revision();
    let since = rt.host.exts.version_records[v - 1].earliest;
    if since >= now || rt.host.exts.version_scopes[v - 1] != rt.host.exts.realizations.active() { return Ok(()); }
    // The entries' constructors may read this version again.
    let marks = std::mem::replace(&mut rt.host.exts.version_records[v - 1], Marks::through(now));
    let mut undo = VersionUndo { version: v, marks: marks.clone(), states: Vec::new(), through: now };
    // The states of the extensions that take the module's records, each from the revision it holds them through.
    let indices: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| marks.of(i) < now).collect();
    let mut held = Vec::new();
    let mut scoped = Vec::new();
    for i in indices {
        let Some((p, _)) = record_taker(rt, i)? else { continue };
        let mut through = marks.of(i);
        // A pinned state that is still the module's takes the records as the module's state: once, for every
        // diagnostic that pins it.
        let s = rt.host.exts.versions[v - 1][&i].clone();
        if marks.is_behind(i) && rt.host.exts.base.get(&i).is_some_and(|b| *b == s)
            && rt.host.exts.applied.get(&i).is_some_and(|&(_, taken)| taken == through) && pending_records(rt, i) {
            let caught_up = import_work(rt, |rt| catch_up(rt, i, s))?;
            undo.replaced(&rt.host.exts.versions[v - 1], i);
            rt.host.exts.versions[v - 1].insert(i, caught_up);
            through = rt.host.exts.applied[&i].1;
        } else if marks.is_behind(i) && let Some(c) = rt.host.exts.pinned_catch_ups.get(&i)
            && c.caught_up == s && c.applied == Some(through) {
            // A pinned state with the scope changes it lacked, as the module's states took them: once, for every
            // diagnostic that pins it.
            if let Some((with_records, last)) = c.with_records.clone() {
                undo.replaced(&rt.host.exts.versions[v - 1], i);
                rt.host.exts.versions[v - 1].insert(i, with_records);
                through = last;
            }
            scoped.push((i, s));
        }
        if through < now { held.push((i, p, through)); }
    }
    let keep_scoped = |rt: &mut Rt<H<C>>, scoped: Vec<(usize, State)>| for (i, s) in scoped {
        let caught_up = rt.host.exts.versions[v - 1][&i].clone();
        if let Some(c) = rt.host.exts.pinned_catch_ups.get_mut(&i) && c.caught_up == s { c.with_records = Some((caught_up, now)); }
    };
    if held.is_empty() {
        keep_scoped(rt, scoped);
        undo.keep(&mut rt.host.exts);
        return Ok(());
    }
    let module = rt.elab().module;
    let mod_name = rt.elab().m.st_ref().names.display(module);
    let held_buckets: Vec<u8> = held.iter().map(|(i, p, _)| ext_record_bucket_for(rt, *i, p.ref_handle())).collect();
    let any_pending = held.iter().zip(&held_buckets).any(|((_, _, through), &b)| {
        super::last_record_for_bucket(&mod_name, b) > *through
    });
    if !any_pending {
        keep_scoped(rt, scoped);
        undo.keep(&mut rt.host.exts);
        return Ok(());
    }
    let from = held.iter().map(|h| h.2).min().expect("an extension behind");
    let recs = super::records_after(&mod_name, from);
    let env_root = environment(rt, module)?;
    for rec in &recs {
        let mask = super::records::record_bucket_mask(&rec.record);
        if !held.iter().zip(&held_buckets).any(|((_, _, through), &b)| {
            rec.id as usize > *through && (mask & (1u64 << b)) != 0
        }) {
            continue;
        }
        let es = record_entries(rt, env_root.ref_handle(), rec)?;
        for (i, p, through) in &held {
            if rec.id as usize <= *through { continue; }
            let entries = entries_of(es.ref_handle(), p.ref_handle().field(1));
            if entries.is_empty() { continue; }
            let s = rt.host.exts.versions[v - 1][i].clone();
            let add = p.ref_handle().field(3).to_owned();
            let mut st = s.ref_handle().field(1).to_owned();
            for e in entries {
                st = rt.apply_obj(add.clone(), [st, e.to_owned()])?;
            }
            let s = realize::version_state_value(rt, v, Obj::ctor(0, [s.ref_handle().field(0).to_owned(), st], 0))?;
            undo.replaced(&rt.host.exts.versions[v - 1], *i);
            rt.host.exts.versions[v - 1].insert(*i, s);
        }
    }
    keep_scoped(rt, scoped);
    undo.keep(&mut rt.host.exts);
    Ok(())
}

impl VersionUndo {
    /// Keep extension `i`'s state in `states` before its first replacement.
    fn replaced(&mut self, states: &ExtensionStates, i: usize) {
        if !self.states.iter().any(|&(j, _)| j == i) {
            self.states.push((i, states[&i].clone()));
        }
    }

    fn keep(self, exts: &mut Exts) {
        if !self.states.is_empty() { exts.version_undo.push(self); }
    }
}

/// Native backtracking removed the module's records from `from_id` on: the versions that took them in place go back to
/// their states before, and take the records still logged again when next read.
pub(super) fn rewind_versions(exts: &mut Exts, from_id: usize) {
    while exts.version_undo.last().is_some_and(|u| u.through >= from_id) {
        let u = exts.version_undo.pop().expect("an undo entry");
        for (i, s) in u.states {
            exts.versions[u.version - 1].insert(i, s);
        }
        exts.version_records[u.version - 1] = u.marks;
    }
}

/// Extension `i`'s `PersistentEnvExtension` and name when its states take the module's records (`decoded`).
/// The descriptor (borrowed) lives as long as the cache, which holds it: the registry of persistent extensions can
/// replace and release it.
fn record_taker<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<(State, std::rc::Rc<str>)>> {
    if let Some(known) = rt.host.exts.record_takers.get(&i) { return Ok(known.clone()); }
    let taker = match persistent_ext(rt, i)? {
        Some(p) => {
            let name = name_text(p.ref_handle().field(1));
            (super::file_build() && decoded(rt, &name)?).then(|| (p, std::rc::Rc::<str>::from(name)))
        }
        None => None,
    };
    rt.host.exts.record_takers.insert(i, taker.clone());
    Ok(taker)
}

/// The text of the Lean name `n` (borrowed).
fn name_text(n: Ref<'_>) -> String {
    lean_rt::name::to_string(n.downcast::<lean::Name>().expect("a name"))
}

/// The entries (borrowed) of the extension named `name` (borrowed) among the `RecordEntry`s `es` (borrowed; an
/// extension's name and its entry), as the extension's state adds them.
fn entries_of<'a>(es: Ref<'a>, name: Ref<'_>) -> Vec<Ref<'a>> {
    let Ok(name) = name.downcast::<lean::Name>() else { return Vec::new(); };
    (0..es.array_size()).map(|k| es.array_get(k))
        .filter(|r| r.field(0).downcast::<lean::Name>().is_ok_and(|n| lean_rt::name::eq(n, name)))
        .map(|r| r.field(1))
        .collect()
}

/// The logged record's encoded entries, from the journal or the module's cache.
fn cached_record_entries(exts: &Exts, rec: &super::Logged) -> Option<State> {
    exts.journal_payloads.get(rec).or_else(|| exts.record_entries.get(&rec.id)).cloned()
}

/// The logged record's entries (owned), encoding them in `env` when the cache has none.
fn record_entries<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, rec: &super::Logged) -> R<State> {
    if let Some(es) = cached_record_entries(&rt.host.exts, rec) {
        return Ok(es);
    }
    let (es, made) = super::records::native(rt, env, &rec.record)?;
    let es = State::from(es.erase());
    if made {
        rt.host.exts.record_entries.insert(rec.id, es.clone());
    }
    Ok(es)
}

/// The extension versions of environment `env` (borrowed), its own and its checked one, with the module's records
/// logged so far (`sync_version`).
pub(super) fn synced_versions<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>) -> R<Vec<usize>> {
    let checked = checked_exts(rt, env.get())?;
    let mut versions = vec![exts_version(env.exts())?, exts_version(checked.borrow())?];
    versions.retain(|&v| v != 0 && v & (1 << 63) == 0);
    versions.dedup();
    for &v in &versions { sync_version(rt, v)?; }
    Ok(versions)
}

/// The versions `synced_versions` gave hold the records logged since: their entries are the Lean code's own, which
/// it made in them before its records were logged (`take_up_before_native`).
pub(super) fn hold_logged<C: Core>(rt: &mut Rt<H<C>>, versions: &[usize]) {
    let now = super::record_revision();
    for &v in versions { rt.host.exts.version_records[v - 1] = Marks::through(now); }
}

/// The module's entries after the live log prefix through `since`, and the subset held by `env`.
pub(super) fn recent_entries<C: Core>(rt: &mut Rt<H<C>>, since: usize, start: &State, env: Env<'_>) -> R<(State, State)> {
    let module = rt.elab().module;
    let name = rt.elab().m.st_ref().names.display(module).to_string();

    // Decoding a native entry may need a proof synthesized after the frame began.
    let env_root = environment(rt, module)?;
    // Match the selection that reading each environment's extension states makes. A nested callback can
    // publish a layer that the finishing environment sees but the starting environment does not.
    // `retired_view` appends every visible retired entry after the live log, even entries retired by earlier
    // commands. Include that entire suffix when separating the new log entries from the shared prefix.
    let base = Env::of(start.ref_handle())?;
    super::layers::select_for_read(rt, base).map_err(Trap)?;
    let seen = base.epoch();
    let exts = &rt.host.exts;
    let retired = exts.retired.iter()
        .filter(|r| exts.sees_epoch(seen, r.epoch))
        .map(|r| r.record.clone());
    let recs: Vec<std::sync::Arc<super::Logged>> = super::records_after(&name, since).into_iter().chain(retired).collect();
    super::layers::select_for_read(rt, env).map_err(Trap)?;
    let (mut all, mut held) = (Vec::new(), Vec::new());
    if !recs.is_empty() {
        let holds = holds_records(rt, env, &name, since)?;
        for rec in &recs {
            let es = record_entries(rt, env_root.ref_handle(), rec)?;
            for k in 0..es.ref_handle().array_size() {
                let e = es.ref_handle().array_get(k);
                all.push(e.to_owned());
                // Revision marks only describe records taken up since the frame began.
                // Older retired entries belong to the view, outside the live revision history.
                if rec.id as usize > since && holds(rec.id, e) {
                    held.push(e.to_owned());
                }
            }
        }
    }
    Ok((State::from(Obj::array(all.into_iter())), State::from(Obj::array(held.into_iter()))))
}

/// Which `RecordEntry`s of module `module`'s records logged after revision `since` environment `env` (borrowed) holds,
/// by record id and entry (borrowed): a version of the running context holds those through the revisions of its
/// states (`sync_version`), and a frozen environment of another context (a message's, a saved branch's) those of that
/// context's log when it was frozen.
fn holds_records<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, module: &str, since: usize) -> R<impl Fn(u64, Ref<'_>) -> bool + use<C>> {
    let v = exts_version(env.exts())?;
    let frozen = v & realize::FROZEN != 0 && v & !realize::FROZEN != rt.host.exts.realizations.active();
    let ids: Option<rustc_hash::FxHashSet<u64>> = frozen.then(|| realize::context_record_ids(rt, v & !realize::FROZEN, module, since));
    let marks = if v == 0 || v & realize::FROZEN != 0 { Marks::through(usize::MAX) } else {
        sync_version(rt, v)?;
        rt.host.exts.version_records[v - 1].clone()
    };
    // The extensions whose states hold the module's records through a revision of their own, by name.
    let mut behind = FxHashMap::default();
    for (&i, &through) in marks.behind.iter().flat_map(|b| b.iter()) {
        if let Some((_, name)) = record_taker(rt, i)? { behind.insert(name, through); }
    }
    Ok(move |id: u64, e: Ref<'_>| match &ids {
        Some(ids) => ids.contains(&id),
        None if behind.is_empty() => id as usize <= marks.all,
        None => id as usize <= behind.get(name_text(e.field(0)).as_str()).copied().unwrap_or(marks.all),
    })
}

/// A saved journal owns the Lean objects that cannot be reconstructed from a native record.
pub(super) fn retain_record_entries<C: Core>(rt: &mut Rt<H<C>>, record: &std::sync::Arc<super::Logged>, entries: Obj<lean_rt::view::Array<Any>>) -> R<()> {
    let lasting = State::from(realize::owned(rt, entries.borrow().erase())?);
    rt.host.exts.journal_payloads.keep(record, lasting);
    Ok(())
}

/// Forget the cached entries of the records of the modules that ended.
fn forget_record_entries<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.exts.record_entries.clear();
}

/// Whether the entries of extension `name` come from records for the build's own modules.
pub(super) fn decoded<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> R<bool> {
    if rt.host.exts.decoded.is_none() {
        let out = lean_rt::calls::decoded_extensions(rt, Erased)?;
        let arr = super::io_value(rt, out, "the decoded extensions")?;
        let names = arr.borrow().iter().map(|n| name_text(n.erase())).collect();
        rt.host.exts.decoded = Some(names);
    }
    Ok(rt.host.exts.decoded.as_ref().expect("the decoded extensions").contains(name))
}

fn state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, version: usize) -> R<State> {
    state_of(rt, ext, version).map(|(s, _)| s)
}

/// [`state`], with whether the version holds a state of its own for the extension (a frozen version holds all of its
/// context's) rather than the module's.
fn state_of<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, version: usize) -> R<(State, bool)> {
    let _meter = super::meters::enter(super::meters::Kind::ExtensionBuild);
    if !rt.host.exts.checked_views.is_empty() && let Some(&viewed) = rt.host.exts.checked_views.get(&version) {
        let i = ext_idx(ext);
        if rt.host.exts.checked_extensions.contains(&i) {
            return state_of(rt, ext, viewed);
        }
        return import_state(rt, ext).map(|s| (s, true));
    }
    if !rt.host.exts.frozen_lsp_versions.is_empty() && rt.host.exts.frozen_lsp_versions.contains(&version) {
        let i = ext_idx(ext);
        if let Some(s) = rt.host.exts.versions[version - 1].get(&i) {
            return Ok((s.clone(), true));
        }
        if record_taker(rt, i)?.is_none() {
            return import_state(rt, ext).map(|s| (s, true));
        }
    }
    sync_version(rt, version)?;
    let i = ext_idx(ext);
    let scope = realize::extension_scope(rt, version);
    let frozen = version & (1 << 63) != 0;
    // Saved state roots are immutable and already own their handles. Reading one needs no fresh meta state.
    if version != 0 && (!frozen || rt.host.exts.realizations.active() != scope)
        && let Some(s) = realize::version_state(rt, version, i) {
        return Ok((s, true));
    }
    // An active context reads its live base, including retired records
    // visible at this environment's epoch. A different context owns
    // its frozen view, independent of the caller's retired records.
    if scope != 0 && rt.host.exts.realizations.active() != scope {
        return realize::context_state(rt, scope, i, |rt| state(rt, ext, 0)).map(|s| (s, frozen));
    }
    let s = match rt.host.exts.base.get(&i) {
        Some(s) => s.clone(),
        None => {
            // The cache holds a reference: Lean code sees the state shared, so it never updates it in place.
            let state = import_built(rt, ext, i)?;
            rt.host.exts.base.insert(i, state.clone());
            state
        }
    };
    // The current module's records made since the state was built, or all of them for a state built now.
    let s = if pending_records(rt, i) {
        import_work(rt, |rt| catch_up(rt, i, s))?
    } else { s };
    scope_catch_up(rt, i, s).map(|s| (s, false))
}

/// What a persistent extension's imported state depends on besides the extension: the module, the modules it sees and
/// imports, and the import layers its entries fold over.
struct ImportView {
    module: Name,
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    order: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    main_module: Option<ModuleId>,
    layers: [usize; 4],
}

impl ImportView {
    fn current<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        ensure_import_layers(rt);
        let module = rt.elab().module;
        let exts = &rt.host.exts;
        Self { module, project: exts.project.clone(), order: exts.order.clone(), visible: exts.visible.clone(), main_module: exts.main_module,
            layers: [exts.dependency_layer, exts.entries_layer, exts.scoped_dependency_layer, exts.scoped_entries_layer] }
    }

    fn same(&self, other: &Self) -> bool {
        let visible = match (&self.visible, &other.visible) {
            (Some(a), Some(b)) => crate::shared::Shared::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        self.module == other.module && crate::shared::Shared::ptr_eq(&self.project, &other.project)
            && crate::shared::Shared::ptr_eq(&self.order, &other.order) && visible && self.main_module == other.main_module
            && self.layers == other.layers
    }
}

/// The published imported states of [`ImportView`] `view`, by extension, with the extension's descriptor when the
/// extension takes the module's records.
struct ImportBuilt {
    view: ImportView,
    states: FxHashMap<usize, (State, Option<State>)>,
}

const MAX_IMPORT_BUILT_VIEWS: usize = 8;

fn touch_import_built(views: &mut Vec<ImportBuilt>, pos: usize) {
    if pos + 1 < views.len() {
        let entry = views.remove(pos);
        views.push(entry);
    }
}

fn ensure_import_built(views: &mut Vec<ImportBuilt>, view: ImportView) -> &mut ImportBuilt {
    if let Some(pos) = views.iter().position(|built| built.view.same(&view)) {
        touch_import_built(views, pos);
    } else {
        if views.len() >= MAX_IMPORT_BUILT_VIEWS {
            views.remove(0);
        }
        views.push(ImportBuilt { view, states: FxHashMap::default() });
    }
    views.last_mut().expect("the shared imported states")
}

/// Extension `ext` (index `i`)'s imported state, published ([`build_state`]), for the active context to take the
/// module's records and scope changes into. A file build's persistent extension's is a function of the import view, so
/// the module's realization contexts with the same view share it: each still takes the records from the first, as
/// `build_state` marks them.
fn import_built<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, i: usize) -> R<State> {
    let shared = super::file_build() && realize::extensions_loaded(rt);
    let view = shared.then(|| ImportView::current(rt));
    if let Some(view) = &view
        && let Some(pos) = rt.host.exts.import_built.iter().position(|built| built.view.same(view))
    {
        if let Some((state, taker)) = rt.host.exts.import_built[pos].states.get(&i).cloned() {
            touch_import_built(&mut rt.host.exts.import_built, pos);
            if let Some(p) = taker { rt.host.exts.applied.insert(i, (p, 0)); }
            return Ok(state);
        }
    }
    let built = super::meters::publication(i, "import", || import_work(rt, |rt| build_state(rt, ext)), |_| false)?;
    let state = super::meters::publication(i, "build", || import_work(rt, |rt| built.publish(rt, i)), |_| false)?;
    let Some(view) = view else { return Ok(state) };
    let Some(p) = persistent_ext(rt, i)? else { return Ok(state) };
    let taker = rt.host.exts.applied.get(&i).filter(|(q, taken)| *q == p && *taken == 0).map(|_| p);
    let exts = &mut rt.host.exts;
    ensure_import_built(&mut exts.import_built, view).states.insert(i, (state.clone(), taker));
    Ok(state)
}

/// Extension `ext`'s state at import, before the module changed it.
fn import_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>) -> R<State> {
    let i = ext_idx(ext);
    if let Some(s) = rt.host.exts.import_states.get(&i) {
        return Ok(s.clone());
    }
    if super::file_build() && realize::extensions_loaded(rt) {
        let view = ImportView::current(rt);
        if let Some(pos) = rt.host.exts.import_built.iter().position(|built| built.view.same(&view))
            && let Some((state, _)) = rt.host.exts.import_built[pos].states.get(&i).cloned()
        {
            touch_import_built(&mut rt.host.exts.import_built, pos);
            rt.host.exts.import_states.insert(i, state.clone());
            return Ok(state);
        }
    }
    let built = super::meters::publication(i, "import", || import_work(rt, |rt| build_state(rt, ext)), |_| false)?;
    let state = super::meters::publication(i, "build", || import_work(rt, |rt| built.publish(rt, i)), |_| false)?;
    rt.host.exts.import_states.insert(i, state.clone());
    Ok(state)
}

/// The module's environment as Lean's `Environment.checked` holds it, which a kernel exception carries
/// (`Kernel.Exception.toMessageData` reads it through `ofKernelEnv`): the kernel's constants, the extensions Lean code
/// changes with a `sync` or `async` mode (`modifyCheckedAsync`) as the module has them, the others as imported
/// (`mainOnly` and `local` changes reach only `base`).
pub(super) fn checked_environment<C: Core>(rt: &mut Rt<H<C>>) -> R<State> {
    let module = rt.elab().module;
    let env = environment(rt, module)?;
    let viewed = exts_version(Env::of(env.ref_handle()).map(|e| e.exts())?)?;
    let view = rt.host.exts.push_version(ExtensionStates::default(), 0);
    let index = exts_version(view.borrow())?;
    rt.host.exts.checked_views.insert(index, viewed);
    Ok(State::from(with_env_kernel(&mut rt.host.exts, rt.tasks.owner_id(), env.ref_handle(), |kernel| replace_field(kernel, 3, view))))
}

/// Work that Lean's import does before any command runs, here when a command first reads an extension's state:
/// neither the module's instructions nor the command's count.
pub(in crate::elab::lean_meta) fn import_work<C: Core, T>(rt: &mut Rt<H<C>>, work: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let mark = rt.elab().m.import_work_begin();
    let (r, d) = crate::instr::excluding(|| work(rt));
    rt.host.exts.excluded += d;
    rt.elab().m.import_work_end(mark);
    r
}

/// Call a polymorphic Lean helper on `values`, its last parameters: erased type parameters precede them.
pub(in crate::elab::lean_meta) fn helper_obj<C: Core>(rt: &mut Rt<H<C>>, f: u32, values: impl IntoIterator<Item = Obj>) -> R<Obj> {
    rt.call_objs(f, values.into_iter().collect())
}

fn ensure_scoped_descrs<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    if rt.host.exts.scoped_descrs.is_none() {
        let r = lean_rt::calls::scoped_exts_ref(rt)?;
        let registered = r.borrow().get_owned().erase();
        let mut descrs = FxHashMap::default();
        let (mut inst_decode, mut simp_decode) = (None, None);
        let (mut macro_decode, mut tactic_decode) = (None, None);
        let (mut macro_add, mut tactic_add) = (None, None);
        for k in 0..registered.borrow().array_size() {
            let scoped = registered.borrow().array_get(k);
            let descr = scoped.field(0);
            let ext = scoped.field(1);
            if let Ok(ext_name) = ext.field(1).downcast::<lean_rt::views::Name>() {
                let ext_name = lean_rt::name::to_string(ext_name);
                if ext_name == "Lean.Meta.instanceExtension" {
                    inst_decode = Some(descr.field(2).addr());
                } else if ext_name == "Lean.Meta.simpExtension" {
                    simp_decode = Some(descr.field(2).addr());
                } else if ext_name == "Lean.Elab.macroAttribute" {
                    macro_decode = descr.field(2).closure_info().map(|(f, _, _)| f);
                    macro_add = descr.field(5).closure_info().and_then(|(f, ar, fx)| (ar == 2 && fx == 0).then_some(f));
                } else if ext_name == "Lean.Elab.Tactic.tacticElabAttribute" {
                    tactic_decode = descr.field(2).closure_info().map(|(f, _, _)| f);
                    tactic_add = descr.field(5).closure_info().and_then(|(f, ar, fx)| (ar == 2 && fx == 0).then_some(f));
                }
            }
            descrs.insert(ext_idx(ext.field(0)), (State::of(descr), State::of(scoped)));
        }
        if inst_decode.is_some() && inst_decode == simp_decode {
            rt.host.exts.simple_scoped_decode = inst_decode;
        }
        if macro_decode.is_some() && macro_decode == tactic_decode {
            rt.host.exts.keyed_decls_decode_fn = macro_decode;
        }
        if macro_add.is_some() && macro_add == tactic_add {
            rt.host.exts.keyed_decls_add_fn = macro_add;
        }
        rt.host.exts.scoped_descrs = Some(descrs);
    }
    Ok(())
}

fn scoped_descr<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<State>> {
    ensure_scoped_descrs(rt)?;
    Ok(rt.host.exts.scoped_descrs.as_ref().expect("scoped descriptors").get(&i).map(|(d, _)| d.clone()))
}

fn scoped_ext<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<State>> {
    ensure_scoped_descrs(rt)?;
    Ok(rt.host.exts.scoped_descrs.as_ref().expect("scoped descriptors").get(&i).map(|(_, e)| e.clone()))
}

/// The partial application of `ScopedEnvExtension.addImportedGlobals`: three erased type arguments,
/// then its own initializer, decoder and insertion function. Other callbacks, including those for
/// module summaries, must see the entire ordered array through the registered `addImportedFn`.
fn scoped_globals<'a, C: Core>(rt: &Rt<H<C>>, descr: Ref<'a>) -> Option<[Ref<'a>; 3]> {
    let globals = descr.field(9);
    let (f, 9, 6) = globals.closure_info()? else { return None };
    if f != rt.find_str("Lean.ScopedEnvExtension.addImportedGlobals._boxed").expect("scoped global fold") {
        return None;
    }
    let [_, _, _, initial, decode, add] = globals.children_slice() else { return None };
    Some([*initial, *decode, *add])
}

/// Whether `decode` is a pure 4-argument `ImportM` identity `(state, alpha, ctx, world) -> EStateM.Result.ok alpha`,
/// verified directly from its Lean IR (handling both direct lambdas and `._boxed` / `_redArg` wrappers).
fn is_identity_import_m_decode<C: Core>(rt: &Rt<H<C>>, decode: Ref<'_>) -> bool {
    let Some((f, ar, fx)) = decode.closure_info() else { return false };
    if ar.saturating_sub(fx) != 4 {
        return false;
    }
    fn_returns_ok_param(rt, f, ar as usize, fx as usize + 1, 2)
}

fn fn_returns_ok_param<C: Core>(rt: &Rt<H<C>>, f: u32, ar: usize, alpha_pos: usize, depth: u8) -> bool {
    use lean_rt::views::{IrArgView, IrExprView, IrFnBodyView};
    let ir_var = |n: Ref<'_, lean_rt::view::Nat>| n.small().and_then(|k| u32::try_from(k).ok());
    let ir_arg_var = |a: Ref<'_, lean::IrArg>| match a.view() {
        IrArgView::Var(v) => ir_var(v.id_()),
        IrArgView::Erased => None,
    };

    let idx = f as usize;
    if idx >= rt.fns.len() {
        return false;
    }
    let func = &rt.fns[idx];
    if func.host || !matches!(func.kind, lean_rt::interp::Kind::Ir) {
        return false;
    }
    let Some(head) = func.head.as_ref() else { return false };
    if head.is_extern() || head.params_len() != ar || !head.ret_is_obj() {
        return false;
    }
    let Some((alpha_var, alpha_ty, _)) = head.param_info(alpha_pos) else { return false };
    if !alpha_ty.is_obj() {
        return false;
    }
    let Some(mut body) = head.fdecl_body_no_learn() else { return false };
    let mut ok_var: Option<u32> = None;
    for _ in 0..32 {
        match body.view() {
            IrFnBodyView::Inc(x) => body = x.b(),
            IrFnBodyView::Dec(x) => body = x.b(),
            IrFnBodyView::Del(x) => body = x.b(),
            IrFnBodyView::Vdecl(x) => {
                if ok_var.is_some() {
                    return false;
                }
                let Some(dst) = ir_var(x.x()) else { return false };
                if dst == alpha_var {
                    return false;
                }
                match x.e().view() {
                    IrExprView::Ctor(c) => {
                        let info = c.i();
                        if ir_var(info.cidx()) != Some(0)
                            || ir_var(info.size()) != Some(1)
                            || ir_var(info.usize()) != Some(0)
                            || ir_var(info.ssize()) != Some(0)
                        {
                            return false;
                        }
                        let ys = c.ys();
                        let len = ys.len();
                        let valid_ok = (len == 1 || (len == 2 && matches!(ys.get(1).map(|a| a.view()), Some(IrArgView::Erased))))
                            && ys.get(0).and_then(ir_arg_var) == Some(alpha_var);
                        if !valid_ok {
                            return false;
                        }
                        ok_var = Some(dst);
                        body = x.b();
                    }
                    IrExprView::Fap(call) if depth > 0 => {
                        let Some(callee) = rt.find_name(call.c()) else { return false };
                        let ys = call.ys();
                        let len = ys.len();
                        let mut alpha_idx = None;
                        for (k, arg) in ys.iter().enumerate() {
                            match arg.view() {
                                IrArgView::Erased => {}
                                IrArgView::Var(v) => {
                                    let Some(var) = ir_var(v.id_()) else { return false };
                                    if !(0..ar).any(|j| head.param_info(j).is_some_and(|(px, _, _)| px == var)) {
                                        return false;
                                    }
                                    if var == alpha_var && alpha_idx.is_none() {
                                        alpha_idx = Some(k);
                                    }
                                }
                            }
                        }
                        let Some(k) = alpha_idx else { return false };
                        if !fn_returns_ok_param(rt, callee, len, k, depth - 1) {
                            return false;
                        }
                        ok_var = Some(dst);
                        body = x.b();
                    }
                    _ => return false,
                }
            }
            IrFnBodyView::Ret(ret) => {
                return ok_var.is_some_and(|v| ir_arg_var(ret.x()) == Some(v));
            }
            _ => return false,
        }
    }
    false
}

/// A scoped extension's prefix fold starts at the initializer captured by `importGlobals`.
fn ensure_scoped_imports<C: Core>(rt: &mut Rt<H<C>>, i: usize, p: Ref<'_>, descr: Ref<'_>) -> R<()> {
    if rt.host.exts.scoped_imports.contains_key(&i) {
        return Ok(());
    }
    let [initial, decode, add] = scoped_globals(rt, descr).expect("a scoped global fold");
    const PARSER: &str = "Lean.Parser.parserExtension";
    if rt.host.exts.parser_ext_idx.is_none() && name_text(p.field(1)) == PARSER
        && lean_rt::name::eq_any(p.field(1), Obj::<lean::Name>::of_str(PARSER).borrow().erase())
    {
        rt.host.exts.parser_ext_idx = Some(i);
    }
    if rt.host.exts.parser_ext_idx == Some(i) {
        let insert = rt.find_str("Lean.Parser.ParserExtension.addEntryImpl").expect("parser entry insertion");
        let decoder = rt.find_str("_private.Lean.Parser.Extension.0.Lean.Parser.ParserExtension.OLeanEntry.toEntry._boxed")
            .expect("parser entry decoder");
        assert_eq!(add.closure_info(), Some((insert, 2, 0)), "parser insertion layout");
        assert_eq!(decode.closure_info(), Some((decoder, 4, 0)), "parser decoder layout");
        if rt.host.exts.parser_lazy_fns.is_none() {
            rt.host.exts.parser_lazy_fns = super::parser_ext::LazyParserFns::lookup(rt);
        }
    }
    let mut init_descr = descr.copy_ctor();
    init_descr.set(1, initial.to_owned());
    let out = lean_rt::calls::scoped_env_extension_mk_initial(rt, Erased, Erased, Erased, init_descr, Erased)?;
    let template = State::from(super::io_value(rt, out, "scoped extension initial state")?);
    let t = template.ref_handle();
    let (state, scoped) = (State::of(t.field(0).field(0).field(0)), State::of(t.field(1)));
    let active = State::of(t.field(0).field(0).field(1));
    let pure_closures = realize::is_immutable_graph(rt, state.ref_handle())
        && realize::is_immutable_graph(rt, scoped.ref_handle())
        && realize::is_immutable_graph(rt, active.ref_handle())
        && realize::is_immutable_graph(rt, add)
        && realize::is_immutable_graph(rt, descr.field(6));
    if pure_closures && !lean_rt::obj::global_has_impure() {
        realize::certify_pure_root(rt, state.ref_handle());
        realize::certify_pure_root(rt, scoped.ref_handle());
    }
    let of_olean = descr.field(2);
    let is_parser = rt.host.exts.parser_ext_idx == Some(i);
    let is_keyed = of_olean.closure_info().is_some_and(|(f, _, _)| Some(f) == rt.host.exts.keyed_decls_decode_fn);
    let identity_global_decode = if is_parser || (is_keyed && decode.same(of_olean)) {
        Some(false)
    } else if rt.host.exts.simple_scoped_decode == Some(decode.addr()) {
        Some(true)
    } else {
        None
    };
    let identity_scoped_decode = if rt.host.exts.simple_scoped_decode == Some(of_olean.addr()) {
        Some(true)
    } else if is_parser || is_keyed {
        Some(false)
    } else {
        None
    };
    let direct_add_fn = add.closure_info()
        .and_then(|(f, ar, fx)| (ar == 2 && fx == 0).then(|| rt.obj2_fn(f)).flatten());
    let insert = rt.find_str("Lean.ScopedEnvExtension.ScopedEntries.insert").expect("scoped entry insertion");
    let mut states = FxHashMap::default();
    states.insert(0, ScopedPrefix { global: state, scoped, deferred: State::from(Obj::scalar(0)) });
    rt.host.exts.scoped_imports.insert(i, ScopedImports {
        global_decode: State::of(decode), global_add: State::of(add), template, insert, pure_closures,
        identity_global_decode, identity_scoped_decode, direct_add_fn,
        states, parser_prefixes: FxHashMap::default(), finalized: FxHashMap::default(), published_layer: None, lifetime: lifetimes::ScopedPlan::default(),
    });
    if !crate::build::recovery::in_lane() {
        lifetimes::plan_scoped(rt, i, p)?;
    }

    Ok(())
}

/// Lean's `ScopedEnvExtension.addImportedFn`: fold globals, decode the scoped entries against that
/// completed accumulator, then finalize. A prefix can share the raw scoped entries across import views.
fn scoped_state<C: Core>(rt: &mut Rt<H<C>>, p: Ref<'_>, descr: Ref<'_>, ctx: Ref<'_>, target: usize, mut image: impl FnMut(&mut Rt<H<C>>, usize, bool) -> R<Ref<'static>>) -> R<(State, ImportPurity)> {
    let i = ext_idx(p.field(0));
    if let Some(state) = rt.host.exts.dependency_state_get((target, i)) {
        let purity = if realize::is_certified(rt, state.ref_handle()) { ImportPurity::Pure } else { ImportPurity::Unknown };
        return Ok((state, purity));
    }
    ensure_scoped_imports(rt, i, p, descr)?;
    let in_lane = rt.host.exts.lane_mode || crate::build::recovery::in_lane();
    let single_use = in_lane || rt.host.exts.single_module_mode;
    // A module without entries of the extension leaves its state as it is: states are kept by the sequence of the
    // sources with entries (an entry key), which layer chains differing only in other modules share.
    let key = {
        let mut chain = Vec::new();
        let mut layer = target;
        while layer != 0 && rt.host.exts.cached_entry_key(i, layer).is_none() {
            chain.push(layer);
            layer = rt.host.exts.imports.node(layer).parent();
        }
        let mut key = if layer == 0 { 0 } else { rt.host.exts.cached_entry_key(i, layer).expect("a cached import prefix") };
        enum SparseEntries {
            AllEmpty,
            Small(Vec<(ModuleId, Ref<'static>)>),
            Map(FxHashMap<ModuleId, Ref<'static>>),
            Slow,
        }
        let mut ext_name_cache: Option<(String, bool, Option<u16>, SparseEntries)> = None;
        for layer in chain.into_iter().rev() {
            let source = rt.host.exts.imports.node(layer).source();
            let entries = match &source {
                ImportSource::Image(m, private) => {
                    let arr = image(rt, *m, *private)?;
                    non_empty_array(arr).then_some(arr)
                }
                ImportSource::Entries(m, private) => {
                    let (name, is_cold, ext_id, sparse) = ext_name_cache.get_or_insert_with(|| {
                        let name = name_text(p.field(1));
                        let is_cold = is_cold_entry_ext(&name);
                        let ext_id = rt.host.exts.artifacts.ext_names.get(&name);
                        let sparse = if !is_cold && name != "Lean.IR.declMapExt" {
                            ensure_project_ext_index(rt);
                            let eid = ext_id.or_else(|| rt.host.exts.artifacts.ext_names.get(&name));
                            match eid.and_then(|id| rt.host.exts.project_ext_index.as_ref()?.by_ext.get(id as usize)) {
                                Some(v) if v.is_empty() => SparseEntries::AllEmpty,
                                Some(v) if v.len() <= 8 => SparseEntries::Small(v.clone()),
                                Some(v) => SparseEntries::Map(v.iter().copied().collect()),
                                None => SparseEntries::AllEmpty,
                            }
                        } else {
                            SparseEntries::Slow
                        };
                        (name, is_cold, ext_id, sparse)
                    });
                    // The project index contains only nonempty arrays. Their addresses are
                    // enough to reuse a fold without paging in each array's header.
                    match sparse {
                        SparseEntries::AllEmpty => None,
                        SparseEntries::Small(v) => v.iter().find_map(|&(id, arr)| (id == *m).then_some(arr)),
                        SparseEntries::Map(map) => map.get(m).copied(),
                        SparseEntries::Slow => {
                            let arr = module_entries_fast(rt, *m, *private, name, *is_cold, ext_id);
                            non_empty_array(arr).then_some(arr)
                        }
                    }
                }
            };
            if let Some(entries) = entries {
                key = rt.host.exts.nonempty_entry_key(i, key, entries, !matches!(source, ImportSource::Image(..)));
            }
            if !single_use || layer == target {
                rt.host.exts.cache_entry_key(i, layer, key);
            }
            if !single_use {
                rt.host.exts.plan_project_key(i, layer, key, layer == target);
            }
        }
        key
    };
    if let Some(state) = rt.host.exts.lane_scoped_finalized.get(&(i, key))
        .or_else(|| rt.host.exts.scoped_imports[&i].finalized.get(&key)).cloned()
    {
        rt.host.exts.dependency_state_insert((target, i), state.clone());
        let purity = if realize::is_certified(rt, state.ref_handle()) { ImportPurity::Pure } else { ImportPurity::Unknown };
        return Ok((state, purity));
    }
    if rt.host.exts.parser_ext_idx == Some(i)
        && let Some(lazy_fns) = rt.host.exts.parser_lazy_fns
        && let Some(res) = scoped_parser_state(rt, i, descr, ctx, target, key, in_lane, single_use, lazy_fns)?
    {
        return Ok(res);
    }
    // Keep completed views and the planned branch points, including build-module boundaries. Without a build plan, checkpoint every
    // 32nd non-empty source. Intermediate folds can update exclusive accumulators as Lean's addImportedFn does.
    let mut pending = Vec::new();
    let mut prefix = key;
    let imports = &rt.host.exts.scoped_imports[&i];
    while !imports.states.contains_key(&prefix) {
        pending.push(prefix);
        prefix = rt.host.exts.entry_source(prefix).0;
    }
    let saved = &imports.states[&prefix];
    let mut state = saved.global.clone().into_obj();
    let mut scoped = saved.scoped.clone().into_obj();
    let mut deferred = saved.deferred.clone().into_obj().downcast::<lean_rt::view::List<Any>>().map_err(Trap)?;
    let (template, insert, pure_closures) = (imports.template.clone(), imports.insert, imports.pure_closures);
    let (mut identity_global_decode, mut identity_scoped_decode, direct_add_fn) =
        (imports.identity_global_decode, imports.identity_scoped_decode, imports.direct_add_fn);
    let decode = imports.global_decode.clone().into_obj();
    let add = imports.global_add.clone().into_obj();
    let of_olean = descr.field(2);
    let keyed = of_olean.closure_info().is_some_and(|(f, _, _)| Some(f) == rt.host.exts.keyed_decls_decode_fn);
    let is_keyed_decode = keyed && decode.borrow().same(of_olean);
    let direct_add = add.borrow().closure_info().and_then(|(f, ar, fx)| (ar == 2 && fx == 0).then_some(f));
    let is_keyed_add = direct_add.is_some() && direct_add == rt.host.exts.keyed_decls_add_fn;
    let mut pure = !lean_rt::obj::global_has_impure()
        && pure_closures
        && realize::is_certified(rt, state.borrow())
        && realize::is_certified(rt, scoped.borrow())
        && realize::is_certified(rt, deferred.borrow().erase());
    let mut epoch = lean_rt::obj::impure_epoch();
    let is_parser_ext = rt.host.exts.parser_ext_idx == Some(i);
    // Lazy imported parsers use aliases and category membership in compileParserDescrCore.
    // Aliases are fixed at initialization. Only category declarations change membership.
    // Share that view so thunks don't retain each intermediate version of the parser tables.
    let mut parser = is_parser_ext
        .then(|| (state.clone(), super::parser_ext::SeenTokens::default()));
    for next in pending.into_iter().rev() {
        let (_, entries, depth) = rt.host.exts.entry_source(next);
        if pure && !realize::is_certified(rt, entries) {
            pure = false;
        }
        for k in 0..entries.array_size() {
            let entry = entries.array_get(k);
            if entry.obj_tag() != 0 {
                let identity = *identity_scoped_decode.get_or_insert_with(|| {
                    let is_id = is_identity_import_m_decode(rt, of_olean);
                    if let Some(imp) = rt.host.exts.scoped_imports.get_mut(&i) {
                        imp.identity_scoped_decode = Some(is_id);
                    }
                    is_id
                });
                let alpha = entry.field(1);
                // Keep insertion order even when only some keyed entries have been decoded.
                // A cache miss can fail, so run it only after the global fold succeeds.
                let ready = if !deferred.borrow().is_scalar() {
                    None
                } else if identity {
                    Some(alpha.to_owned())
                } else if keyed {
                    rt.host.exts.cached_keyed_decodes.get(&(i, alpha.addr())).cloned().map(State::into_obj)
                } else {
                    None
                };
                if let Some(beta) = ready {
                    if pure && !identity && !realize::is_certified(rt, beta.borrow()) { pure = false; }
                    scoped = match maps::scoped_entries_insert(scoped, entry.field(0).to_owned(), beta) {
                        Ok(next) => next,
                        Err((s, ns, b)) => helper_obj(rt, insert, [s, ns, b])?,
                    };
                } else {
                    deferred = Obj::<lean_rt::view::List<Any>>::cons(entry.to_owned(), deferred);
                }
                continue;
            }
            let alpha = entry.field(0);
            if let Some((view, seen)) = parser.as_mut() {
                if alpha.obj_tag() < 3 {
                    state = super::parser_ext::add_parser_entry_direct(rt, &add, state, alpha, seen)?;
                    if alpha.obj_tag() == 2 { *view = state.clone(); }
                    continue;
                }
                let out = rt.with_imported_thunks(|rt| {
                    rt.apply_obj(decode.clone(), [view.clone(), alpha.to_owned(), ctx.to_owned(), Obj::scalar(0)])
                })?;
                let beta = est_value_obj(rt, out, "scoped imported entry")?;
                state = super::parser_ext::add_parser_entry_direct(rt, &add, state, beta.borrow(), seen)?;
                pure = false;
                continue;
            }
            let global_identity = *identity_global_decode.get_or_insert_with(|| {
                let is_id = is_identity_import_m_decode(rt, decode.borrow());
                if let Some(imp) = rt.host.exts.scoped_imports.get_mut(&i) {
                    imp.identity_global_decode = Some(is_id);
                }
                is_id
            });
            if global_identity {
                rt.host.exts.lazy_tries.folding = true;
                let added = if is_keyed_add {
                    super::keyed_decls::add_entry_direct(rt, &add, state, alpha.to_owned())
                } else if let Some(add_fn) = direct_add_fn {
                    rt.call_obj2_ref(add_fn, state, alpha)
                } else if let Some(f) = direct_add {
                    rt.call_objs(f, vec![state, alpha.to_owned()])
                } else {
                    rt.apply_obj(add.clone(), [state, alpha.to_owned()])
                };
                rt.host.exts.lazy_tries.folding = false;
                state = added?;
                continue;
            }
            let beta = if is_keyed_decode
                && let Some(cached) = rt.host.exts.cached_keyed_decodes.get(&(i, alpha.addr())).cloned()
            {
                if pure && !realize::is_certified(rt, cached.ref_handle()) {
                    pure = false;
                }
                cached.into_obj()
            } else {
                // A verified decode may advance the epoch, but it does not certify the preceding insertion.
                if pure && lean_rt::obj::impure_epoch() != epoch { pure = false; }
                let out = rt.apply_obj(decode.clone(), [state.clone(), alpha.to_owned(), ctx.to_owned(), Obj::scalar(0)])?;
                let decoded = est_value_obj(rt, out, "scoped imported entry")?;
                if !single_use && is_keyed_decode && realize::is_certified(rt, alpha) {
                    decoded.borrow().lasting();
                    if let Ok(published) = realize::imported_state(rt, decoded.borrow(), Ref::scalar(0)) {
                        published.borrow().lasting();
                        rt.host.exts.cached_keyed_decodes.insert((i, alpha.addr()), State::from(published.clone()));
                        if pure {
                            epoch = lean_rt::obj::impure_epoch();
                        }
                        published
                    } else {
                        if pure {
                            if !realize::is_immutable_graph(rt, decoded.borrow()) {
                                pure = false;
                            }
                            epoch = lean_rt::obj::impure_epoch();
                        }
                        decoded
                    }
                } else {
                    if pure {
                        if !realize::is_immutable_graph(rt, decoded.borrow()) {
                            pure = false;
                        }
                        epoch = lean_rt::obj::impure_epoch();
                    }
                    decoded
                }
            };
            rt.host.exts.lazy_tries.folding = true;
            let added = if is_keyed_add {
                super::keyed_decls::add_entry_direct(rt, &add, state, beta)
            } else if let Some(add_fn) = direct_add_fn {
                rt.call_obj2(add_fn, state, beta)
            } else if let Some(f) = direct_add {
                rt.call_objs(f, vec![state, beta])
            } else {
                rt.apply_obj(add.clone(), [state, beta])
            };
            rt.host.exts.lazy_tries.folding = false;
            state = added?;
        }
        if pure && lean_rt::obj::impure_epoch() != epoch {
            pure = false;
        }
        if !is_parser_ext && !single_use && (next == key || rt.host.exts.scoped_imports[&i].lifetime.checkpoint(next, depth)) {
            super::simp::trie::lazy::seal(rt)?;
            if pure && !lean_rt::obj::global_has_impure() {
                realize::certify_pure_root(rt, state.borrow());
                realize::certify_pure_root(rt, scoped.borrow());
                realize::certify_pure_root(rt, deferred.borrow().erase());
            }
            let saved = ScopedPrefix {
                global: State::of(state.borrow()),
                scoped: State::of(scoped.borrow()),
                deferred: State::of(deferred.borrow().erase()),
            };
            rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").states.insert(next, saved);
        }
    }
    super::simp::trie::lazy::seal(rt)?;
    let entries: Vec<_> = deferred.borrow().iter().collect();
    for entry in entries.into_iter().rev() {
        let alpha = entry.field(1);
        let beta = if keyed && let Some(cached) = rt.host.exts.cached_keyed_decodes.get(&(i, alpha.addr())).cloned() {
            if pure && !realize::is_certified(rt, cached.ref_handle()) { pure = false; }
            cached.into_obj()
        } else {
            // A successful decode only certifies its own output. Check the preceding insertion first.
            if pure && lean_rt::obj::impure_epoch() != epoch { pure = false; }
            let decode = |rt: &mut Rt<H<C>>| {
                rt.apply_obj(of_olean.to_owned(), [state.clone(), alpha.to_owned(), ctx.to_owned(), Obj::scalar(0)])
            };
            let out = if is_parser_ext { rt.with_imported_thunks(decode) } else { decode(rt) }?;
            let decoded = est_value_obj(rt, out, "scoped imported entry")?;
            if pure {
                pure = realize::is_immutable_graph(rt, decoded.borrow());
                epoch = lean_rt::obj::impure_epoch();
            }
            decoded
        };
        scoped = match maps::scoped_entries_insert(scoped, entry.field(0).to_owned(), beta) {
            Ok(next) => next,
            Err((s, ns, b)) => helper_obj(rt, insert, [s, ns, b])?,
        };
    }
    let finalize = descr.field(6).to_owned();
    let active = template.ref_handle().field(0).field(0).field(1).downcast::<lean::TreeImpl<lean::Name, Any>>().map_err(Trap)?.to_owned();
    let finalized: Obj = rt.apply_obj(finalize, [state])?;
    if pure && (lean_rt::obj::impure_epoch() != epoch || lean_rt::obj::global_has_impure()) {
        pure = false;
    }
    let stack = Obj::<lean::ScopedState<Any>>::new(finalized.clone(), active, true, false, Obj::array_of(std::iter::empty())).erase();
    let state_stack = Obj::ctor(1, [stack.clone(), Obj::scalar(0)], 0);
    let state = State::from(Obj::ctor(0, [state_stack.clone(), scoped.clone(), Obj::scalar(0)], 0));
    if pure {
        realize::certify_pure_root(rt, finalized.borrow());
        realize::certify_pure_root(rt, stack.borrow());
        realize::certify_pure_root(rt, state_stack.borrow());
        realize::certify_pure_root(rt, scoped.borrow());
    }
    if !is_parser_ext {
        if in_lane {
            rt.host.exts.lane_scoped_finalized.insert((i, key), state.clone());
        } else {
            rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").finalized.insert(key, state.clone());
        }
        rt.host.exts.dependency_state_insert((target, i), state.clone());
    }
    if single_use && lean_rt::obj::release_unused_small_objects() != 0 {
        crate::elab::return_freed_memory();
    }
    Ok((state, if pure { ImportPurity::Pure } else { ImportPurity::Unknown }))
}

/// Whether an entry array is certified pure immutable (either already certified or a persistent
/// compacted build-module section verified once and memoized into `Objects::persistent`).
#[inline]
fn entries_certified<C: Core>(rt: &mut Rt<H<C>>, entries: Ref<'_>) -> bool {
    realize::is_certified(rt, entries)
        || (entries.is_persistent() && realize::is_immutable_graph(rt, entries))
}

/// Fast, sound `Lean.Parser.parserExtension` import fold: materializes pure zygote/checkpoint
/// [`super::parser_ext::ParserPrefix`]es with the caller's real `(ImportM.Context.env, opts, aliases)`,
/// builds lazy parser thunks directly in Rust (`ESCAPED_CONTEXT` when `ctx` is already escaped-safe),
/// keeps `state` exclusive via a pure category-only view, and never shares thunk-containing states
/// across distinct modules. Returns `Ok(None)` on malformed entries so `scoped_state` falls back to Lean IR.
#[allow(clippy::too_many_arguments)]
fn scoped_parser_state<C: Core>(
    rt: &mut Rt<H<C>>,
    i: usize,
    descr: Ref<'_>,
    ctx: Ref<'_>,
    target: usize,
    key: usize,
    in_lane: bool,
    single_use: bool,
    lazy_fns: super::parser_ext::LazyParserFns,
) -> R<Option<(State, ImportPurity)>> {
    let mut pending = Vec::new();
    let mut prefix = key;
    {
        let imports = &rt.host.exts.scoped_imports[&i];
        while !imports.parser_prefixes.contains_key(&prefix)
            && !imports.states.contains_key(&prefix)
        {
            pending.push(prefix);
            prefix = rt.host.exts.entry_source(prefix).0;
        }
    }
    let (template, insert, pure_closures, add) = {
        let imports = &rt.host.exts.scoped_imports[&i];
        (
            imports.template.clone(),
            imports.insert,
            imports.pure_closures,
            imports.global_add.clone().into_obj(),
        )
    };
    let initial_state = rt.host.exts.scoped_imports[&i].states[&0].global.ref_handle()
        .downcast::<lean::ParserExtensionState>().map_err(Trap)?.to_owned();
    let initial_scoped = rt.host.exts.scoped_imports[&i].states[&0].scoped.clone().into_obj();
    let aliases = initial_state.borrow().aliases().to_owned();

    // Publish/escape `ctx = (env_root, opts)` once before creating any lazy parser thunks.
    let (ctx_pub, ctx_stable, ctx_escaped) = realize::imported_state_checked_escaped(rt, ctx, Ref::scalar(0))?;
    let ctx_ok = ctx_stable || ctx_escaped.is_escaped();
    let ctx_has_refs = !ctx_stable && ctx_escaped == super::handles::EscapedKind::WithRefs;
    let env_pub = ctx_pub.borrow().field(0);
    let opts_pub = ctx_pub.borrow().field(1);
    let cur_ctx = *realize::cell_context(rt);

    let mut all_pure = !lean_rt::obj::global_has_impure() && pure_closures;
    let mut escaped_safe = all_pure && ctx_ok;
    let mut has_thunks = false;
    let mut escaped_deferred_parsers: Vec<Obj> = Vec::new();
    let mut escaped_thunk_addrs: Vec<usize> = Vec::new();

    let use_builder = !pending.is_empty() && !single_use;
    let (state, cat_view, deferred) = if use_builder {
        // Extend a pure `ParserPrefixBuilder` through `pending`, checkpointing pure `ParserPrefix`es
        // (never leaking `ctx.env` across modules!), then materialize the final `ParserPrefix` at `key` once.
        let (mut builder, mut prefix_pure) = if let Some(saved) = rt.host.exts.scoped_imports[&i].parser_prefixes.get(&prefix) {
            (super::parser_ext::ParserPrefixBuilder::from_prefix(saved), saved.pure)
        } else if prefix == 0 {
            let p = realize::is_certified(rt, initial_state.borrow().erase());
            (super::parser_ext::ParserPrefixBuilder::from_initial(initial_state.borrow()), p)
        } else {
            let (saved_global, saved_deferred) = {
                let saved = &rt.host.exts.scoped_imports[&i].states[&prefix];
                (saved.global.clone(), saved.deferred.clone())
            };
            let g = saved_global.ref_handle().downcast::<lean::ParserExtensionState>().map_err(Trap)?;
            let p = realize::is_certified(rt, saved_global.ref_handle())
                && realize::is_certified(rt, saved_deferred.ref_handle());
            (super::parser_ext::ParserPrefixBuilder::from_initial(g), p)
        };
        for next in pending.into_iter().rev() {
            let (_, entries, depth) = rt.host.exts.entry_source(next);
            if prefix_pure && !entries_certified(rt, entries) {
                prefix_pure = false;
            }
            if !builder.push_entries(entries)? {
                return Ok(None);
            }
            if next == key || rt.host.exts.scoped_imports[&i].lifetime.checkpoint(next, depth) {
                let snap = builder.snapshot(prefix_pure);
                if snap.parsers.is_empty() {
                    let global_st = Obj::<lean::ParserExtensionState>::new(
                        snap.tokens.clone(),
                        snap.kinds.clone(),
                        snap.categories_base.clone(),
                        aliases.clone(),
                    ).erase();
                    if prefix_pure && !lean_rt::obj::global_has_impure() {
                        if all_pure {
                            realize::certify_pure_root(rt, global_st.borrow());
                        }
                        realize::certify_pure_root(rt, snap.deferred.borrow().erase());
                    }
                    let sp = ScopedPrefix {
                        global: State::from(global_st),
                        scoped: State::of(initial_scoped.borrow()),
                        deferred: State::of(snap.deferred.borrow().erase()),
                    };
                    rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").states.insert(next, sp);
                }
                rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").parser_prefixes.insert(next, snap);
            }
        }
        let final_prefix = &rt.host.exts.scoped_imports[&i].parser_prefixes[&key];
        all_pure &= final_prefix.pure;
        escaped_safe &= final_prefix.pure;
        if !final_prefix.parsers.is_empty() {
            has_thunks = true;
        }
        let cell_ctx = if escaped_safe { lean_rt::obj::ESCAPED_CONTEXT } else { cur_ctx };
        let collect = escaped_safe;
        final_prefix.materialize(
            lazy_fns,
            env_pub,
            opts_pub,
            aliases.borrow(),
            cell_ctx,
            |addr| { if collect { escaped_thunk_addrs.push(addr); } },
        )?
    } else if let Some(materialized) = rt.host.exts.scoped_imports[&i].parser_prefixes.get(&prefix).map(|saved_prefix| {
        all_pure &= saved_prefix.pure;
        escaped_safe &= saved_prefix.pure;
        if !saved_prefix.parsers.is_empty() {
            has_thunks = true;
        }
        let cell_ctx = if escaped_safe { lean_rt::obj::ESCAPED_CONTEXT } else { cur_ctx };
        let collect = escaped_safe;
        saved_prefix.materialize(
            lazy_fns,
            env_pub,
            opts_pub,
            aliases.borrow(),
            cell_ctx,
            |addr| { if collect { escaped_thunk_addrs.push(addr); } },
        )
    }) {
        let (mut state, mut cat_view, mut deferred) = materialized?;
        if !pending.is_empty() {
            let mut seen = super::parser_ext::SeenTokens::default();
            for next in pending.into_iter().rev() {
                let (_, entries, _) = rt.host.exts.entry_source(next);
                if !entries_certified(rt, entries) {
                    all_pure = false;
                    escaped_safe = false;
                }
                let cell_ctx = if escaped_safe { lean_rt::obj::ESCAPED_CONTEXT } else { cur_ctx };
                for k in 0..entries.array_size() {
                    let entry = entries.array_get(k);
                    if entry.obj_tag() != 0 {
                        deferred = Obj::<lean_rt::view::List<Any>>::cons(entry.to_owned(), deferred);
                        continue;
                    }
                    let alpha = entry.field(0);
                    let tag = alpha.obj_tag();
                    if tag < 3 {
                        let res = super::parser_ext::add_entry_core(
                            state,
                            alpha.downcast::<lean::ParserExtensionEntry>().map_err(Trap)?,
                            Some(&mut seen),
                        )?;
                        state = match res {
                            Ok(next_st) => next_st,
                            Err(_) => return Ok(None),
                        };
                        if tag == 2 {
                            let c = alpha.downcast::<lean::ParserOLeanEntry>().map_err(Trap)?;
                            if let lean::ParserOLeanEntryView::Category(cat) = c.view() {
                                let (next_cv, _) = super::parser_ext::insert_empty_category(
                                    cat_view,
                                    cat.cat_name(),
                                    cat.decl_name(),
                                    cat.behavior(),
                                );
                                cat_view = next_cv;
                            }
                        }
                        continue;
                    }
                    let p_entry = alpha.downcast::<lean::ParserOLeanEntry>().map_err(Trap)?;
                    let lean::ParserOLeanEntryView::Parser(pe) = p_entry.view() else { unreachable!() };
                    let (parser, thunk_addr) = super::parser_ext::mk_lazy_imported_parser(
                        lazy_fns,
                        env_pub,
                        opts_pub,
                        aliases.borrow().erase(),
                        cat_view.borrow().erase(),
                        pe.decl_name().erase(),
                        pe.first_tokens().erase(),
                        cell_ctx,
                    );
                    if escaped_safe {
                        escaped_thunk_addrs.push(thunk_addr);
                    }
                    let res = super::parser_ext::add_parser_direct(
                        state,
                        pe.cat_name(),
                        pe.decl_name(),
                        pe.leading(),
                        parser,
                        pe.first_tokens(),
                        pe.prio(),
                    )?;
                    state = match res {
                        Ok(next_st) => next_st,
                        Err(_) => return Ok(None),
                    };
                    has_thunks = true;
                }
            }
        }
        (state, cat_view, deferred)
    } else {
        let (saved_global, saved_scoped, saved_deferred) = {
            let saved = &rt.host.exts.scoped_imports[&i].states[&prefix];
            (saved.global.clone(), saved.scoped.clone(), saved.deferred.clone())
        };
        let base_ok = realize::is_certified(rt, saved_global.ref_handle())
            && realize::is_certified(rt, saved_scoped.ref_handle())
            && realize::is_certified(rt, saved_deferred.ref_handle());
        all_pure &= base_ok;
        escaped_safe &= base_ok;
        let mut state = saved_global.into_obj()
            .downcast::<lean::ParserExtensionState>().map_err(Trap)?;
        let mut cat_view = state.borrow().categories().to_owned();
        let mut deferred = saved_deferred.into_obj()
            .downcast::<lean_rt::view::List<Any>>().map_err(Trap)?;
        let mut seen = super::parser_ext::SeenTokens::default();
        for next in pending.into_iter().rev() {
            let (_, entries, _) = rt.host.exts.entry_source(next);
            if !entries_certified(rt, entries) {
                all_pure = false;
                escaped_safe = false;
            }
            let cell_ctx = if escaped_safe { lean_rt::obj::ESCAPED_CONTEXT } else { cur_ctx };
            for k in 0..entries.array_size() {
                let entry = entries.array_get(k);
                if entry.obj_tag() != 0 {
                    deferred = Obj::<lean_rt::view::List<Any>>::cons(entry.to_owned(), deferred);
                    continue;
                }
                let alpha = entry.field(0);
                let tag = alpha.obj_tag();
                if tag < 3 {
                    let res = super::parser_ext::add_entry_core(
                        state,
                        alpha.downcast::<lean::ParserExtensionEntry>().map_err(Trap)?,
                        Some(&mut seen),
                    )?;
                    state = match res {
                        Ok(next_st) => next_st,
                        Err(_) => return Ok(None),
                    };
                    if tag == 2 {
                        let c = alpha.downcast::<lean::ParserOLeanEntry>().map_err(Trap)?;
                        if let lean::ParserOLeanEntryView::Category(cat) = c.view() {
                            let (next_cv, _) = super::parser_ext::insert_empty_category(
                                cat_view,
                                cat.cat_name(),
                                cat.decl_name(),
                                cat.behavior(),
                            );
                            cat_view = next_cv;
                        }
                    }
                    continue;
                }
                let p_entry = alpha.downcast::<lean::ParserOLeanEntry>().map_err(Trap)?;
                let lean::ParserOLeanEntryView::Parser(pe) = p_entry.view() else { unreachable!() };
                let (parser, thunk_addr) = super::parser_ext::mk_lazy_imported_parser(
                    lazy_fns,
                    env_pub,
                    opts_pub,
                    aliases.borrow().erase(),
                    cat_view.borrow().erase(),
                    pe.decl_name().erase(),
                    pe.first_tokens().erase(),
                    cell_ctx,
                );
                if escaped_safe {
                    escaped_thunk_addrs.push(thunk_addr);
                }
                let res = super::parser_ext::add_parser_direct(
                    state,
                    pe.cat_name(),
                    pe.decl_name(),
                    pe.leading(),
                    parser,
                    pe.first_tokens(),
                    pe.prio(),
                )?;
                state = match res {
                    Ok(next_st) => next_st,
                    Err(_) => return Ok(None),
                };
                has_thunks = true;
            }
        }
        (state, cat_view, deferred)
    };
    let _ = add;
    let mut scoped = initial_scoped;
    let deferred_entries: Vec<_> = deferred.borrow().iter().collect();
    for entry in deferred_entries.into_iter().rev() {
        let alpha = entry.field(1);
        let beta = if alpha.obj_tag() < 3 {
            alpha.to_owned()
        } else {
            let p_entry = alpha.downcast::<lean::ParserOLeanEntry>().map_err(Trap)?;
            let lean::ParserOLeanEntryView::Parser(pe) = p_entry.view() else { unreachable!() };
            let cell_ctx = if escaped_safe { lean_rt::obj::ESCAPED_CONTEXT } else { cur_ctx };
            let (parser, thunk_addr) = super::parser_ext::mk_lazy_imported_parser(
                lazy_fns,
                env_pub,
                opts_pub,
                aliases.borrow().erase(),
                cat_view.borrow().erase(),
                pe.decl_name().erase(),
                pe.first_tokens().erase(),
                cell_ctx,
            );
            has_thunks = true;
            if escaped_safe {
                escaped_thunk_addrs.push(thunk_addr);
                escaped_deferred_parsers.push(parser.clone());
            }
            Obj::<lean::ParserExtensionEntry>::parser(
                pe.cat_name().to_owned(),
                pe.decl_name().to_owned(),
                pe.leading(),
                parser,
                pe.prio().to_owned(),
            ).erase()
        };
        let ep = lean_rt::obj::impure_epoch();
        scoped = match maps::scoped_entries_insert(scoped, entry.field(0).to_owned(), beta) {
            Ok(next) => next,
            Err((s, ns, b)) => helper_obj(rt, insert, [s, ns, b])?,
        };
        if lean_rt::obj::impure_epoch() != ep {
            all_pure = false;
            escaped_safe = false;
        }
    }
    let finalize = descr.field(6).to_owned();
    let active = template.ref_handle().field(0).field(0).field(1).downcast::<lean::TreeImpl<lean::Name, Any>>().map_err(Trap)?.to_owned();
    let ep = lean_rt::obj::impure_epoch();
    let finalized: Obj = rt.apply_obj(finalize, [state.erase()])?;
    if lean_rt::obj::impure_epoch() != ep || lean_rt::obj::global_has_impure() {
        all_pure = false;
        escaped_safe = false;
    }
    let stack = Obj::<lean::ScopedState<Any>>::new(finalized.clone(), active, true, false, Obj::array_of(std::iter::empty())).erase();
    let state_stack = Obj::ctor(1, [stack.clone(), Obj::scalar(0)], 0);
    let out_state = State::from(Obj::ctor(0, [state_stack.clone(), scoped.clone(), Obj::scalar(0)], 0));
    let purity = if !has_thunks && all_pure {
        realize::certify_pure_root(rt, finalized.borrow());
        realize::certify_pure_root(rt, stack.borrow());
        realize::certify_pure_root(rt, state_stack.borrow());
        realize::certify_pure_root(rt, scoped.borrow());
        ImportPurity::Pure
    } else if escaped_safe {
        // Track every created thunk cell address before certifying roots into `Objects::escaped` /
        // `Objects::escaped_with_refs` so `copy_cell` invalidates the appropriate escaped set if any
        // tracked cell ever receives a non-escaped-safe write.
        let finalized_cats = finalized.borrow().downcast::<lean::ParserExtensionState>().ok().map(|s| s.categories());
        let mut verify_roots: Vec<Ref<'_>> = Vec::new();
        if realize::verify_pure_publish() {
            if let Some(cats) = finalized_cats {
                verify_roots.push(cats.erase());
            }
            verify_roots.extend(escaped_deferred_parsers.iter().map(Obj::borrow));
        }
        if ctx_has_refs {
            for addr in escaped_thunk_addrs {
                realize::note_escaped_ref_cell(rt, addr);
            }
            realize::certify_escaped_batch::<C, true>(rt, &verify_roots, |on_node| {
                if let Some(cats) = finalized_cats {
                    super::parser_ext::for_each_fresh_table_root(cats, on_node);
                }
                for root in &escaped_deferred_parsers {
                    let _ = on_node(root.borrow());
                }
            });
            ImportPurity::EscapedWithRefs
        } else {
            for addr in escaped_thunk_addrs {
                realize::note_escaped_cell(rt, addr);
            }
            // Certify live materialized/pending `ParserCategory`, `PrattParsingTables`, `TreeImpl.inner`,
            // token/fallback `List` heads, and scoped `Entry.parser`s into `Objects::escaped` so
            // subsequent `open scoped` `TreeImpl` rotations stop in O(1).
            realize::certify_escaped_batch::<C, false>(rt, &verify_roots, |on_node| {
                if let Some(cats) = finalized_cats {
                    super::parser_ext::for_each_fresh_table_root(cats, on_node);
                }
                for root in &escaped_deferred_parsers {
                    let _ = on_node(root.borrow());
                }
            });
            ImportPurity::Escaped
        }
    } else {
        ImportPurity::Unknown
    };
    // Only cache finalized states across modules when they hold zero environment-bound thunks.
    if !has_thunks {
        if in_lane {
            rt.host.exts.lane_scoped_finalized.insert((i, key), out_state.clone());
        } else {
            rt.host.exts.scoped_imports.get_mut(&i).expect("scoped imports").finalized.insert(key, out_state.clone());
        }
        rt.host.exts.dependency_state_insert((target, i), out_state.clone());
    }
    if single_use && lean_rt::obj::release_unused_small_objects() != 0 {
        crate::elab::return_freed_memory();
    }
    Ok(Some((out_state, purity)))
}

/// The state extension `ext` has in the environment, as Lean's import makes it: for a persistent extension
/// (one in `persistentEnvExtensionsRef`), its `addImportedFn` on the entries of every imported module; for
/// another, its initial state.

/// Incrementally fold a `source_map` extension (`classExtension`, `Match.Extension`) over `dependency_layer`
/// collapsed by non-empty image entry arrays (`nonempty_entry_key`), so lanes reuse zygote checkpoints across views
/// that only differ in images without entries for this extension.
fn source_map_dep_state<C: Core>(
    rt: &mut Rt<H<C>>, p: Ref<'_>, i: usize, name: &str, image_table: &ImageEntryTable, ctx: Ref<'_>,
) -> R<State> {
    let in_lane = rt.host.exts.lane_mode || crate::build::recovery::in_lane();
    let single_use = in_lane || rt.host.exts.single_module_mode;
    let dep_layer = rt.host.exts.dependency_layer;
    let mut chain = Vec::new();
    let mut layer = dep_layer;
    while layer != 0 && rt.host.exts.cached_entry_key(i, layer).is_none() {
        chain.push(layer);
        layer = rt.host.exts.imports.node(layer).parent();
    }
    let mut key = if layer == 0 { 0 } else { rt.host.exts.cached_entry_key(i, layer).expect("cached dep key") };
    for l in chain.into_iter().rev() {
        let ImportSource::Image(m, private) = rt.host.exts.imports.node(l).source() else {
            unreachable!("dependency_layer holds only images");
        };
        let entries = image_table.get(m, private).unwrap_or_else(Persistent::empty_array).get();
        if non_empty_array(entries) {
            key = rt.host.exts.nonempty_entry_key(i, key, entries, false);
        }
        if !single_use || l == dep_layer {
            rt.host.exts.cache_entry_key(i, l, key);
        }
    }
    if let Some(s) = rt.host.exts.source_map_states.get(&(i, key))
        .or_else(|| in_lane.then(|| rt.host.exts.lane_source_map_states.get(&(i, key))).flatten())
    {
        return Ok(s.clone());
    }
    let mut pending = Vec::new();
    let mut prefix = key;
    while prefix != 0
        && !rt.host.exts.source_map_states.contains_key(&(i, prefix))
        && (!in_lane || !rt.host.exts.lane_source_map_states.contains_key(&(i, prefix)))
    {
        pending.push(prefix);
        prefix = rt.host.exts.entry_source(prefix).0;
    }
    let kind = maps::source_map_kind(name);
    if prefix == 0
        && let Some(k) = kind
    {
        let arrays: Vec<Ref<'static>> = pending.iter().rev().map(|&next| rt.host.exts.entry_source(next).1).collect();
        let Some(built) = maps::build_source_map_imported(k, &arrays) else {
            return Err(Trap(format!("unexpected imported entry shape for {name}")));
        };
        let pure = !lean_rt::obj::global_has_impure()
            && arrays.iter().all(|&arr| realize::is_certified(rt, arr));
        let st = State::from(built);
        if !single_use {
            st.ref_handle().lasting();
            let published = if pure {
                realize::certify_pure_root(rt, st.ref_handle());
                st
            } else {
                let published = State::from(realize::imported_state(rt, st.ref_handle(), Ref::scalar(0))?);
                published.ref_handle().lasting();
                published
            };
            rt.host.exts.source_map_states.insert((i, key), published.clone());
            return Ok(published);
        }
        if pure {
            realize::certify_pure_root(rt, st.ref_handle());
        }
        if in_lane {
            rt.host.exts.lane_source_map_states.insert((i, key), st.clone());
        } else {
            rt.host.exts.source_map_states.insert((i, key), st.clone());
        }
        return Ok(st);
    }
    let mut st = if let Some(s) = rt.host.exts.source_map_states.get(&(i, prefix))
        .or_else(|| in_lane.then(|| rt.host.exts.lane_source_map_states.get(&(i, prefix))).flatten())
    {
        s.clone()
    } else {
        // prefix == 0 (only reached when `kind` is `None`): empty stage-2 state via `addImportedFn #[], ctx`.
        let add_imp = p.field(2).to_owned();
        let empty = Persistent::empty_array().get().to_owned();
        let out = rt.apply_obj(add_imp, [empty, ctx.to_owned(), Obj::scalar(0)])?;
        let base = State::from(est_value_obj(rt, out, name)?);
        if !single_use {
            base.ref_handle().lasting();
            let pub_base = State::from(realize::imported_state(rt, base.ref_handle(), Ref::scalar(0))?);
            pub_base.ref_handle().lasting();
            rt.host.exts.source_map_states.insert((i, 0), pub_base.clone());
            pub_base
        } else if !in_lane {
            let pub_base = State::from(realize::imported_state(rt, base.ref_handle(), Ref::scalar(0))?);
            rt.host.exts.source_map_states.insert((i, 0), pub_base.clone());
            pub_base
        } else {
            let pub_base = State::from(realize::imported_state(rt, base.ref_handle(), Ref::scalar(0))?);
            rt.host.exts.lane_source_map_states.insert((i, 0), pub_base.clone());
            pub_base
        }
    };
    let mut add_entry: Option<Obj> = None;
    let mut checked_add_entry_imm = false;
    let mut pure = !lean_rt::obj::global_has_impure()
        && realize::is_certified(rt, st.ref_handle());
    let epoch = lean_rt::obj::impure_epoch();
    for next in pending.into_iter().rev() {
        let (_, entries, _) = rt.host.exts.entry_source(next);
        if pure && !realize::is_certified(rt, entries) {
            pure = false;
        }
        st = if let Some(k) = kind {
            match maps::fold_source_map_entries(k, st.into_obj(), entries) {
                Ok(out) => State::from(out),
                Err(_) => return Err(Trap(format!("unexpected state or entry shape for {name}"))),
            }
        } else {
            let f = add_entry.get_or_insert_with(|| p.field(3).to_owned());
            if pure && !checked_add_entry_imm {
                checked_add_entry_imm = true;
                if !realize::is_immutable_graph(rt, f.borrow()) {
                    pure = false;
                }
            }
            let mut cur = st.into_obj();
            for k in 0..entries.array_size() {
                let e = entries.array_get(k).to_owned();
                cur = rt.apply_obj(f.clone(), [cur, e])?;
            }
            State::from(cur)
        };
        if pure && lean_rt::obj::impure_epoch() != epoch {
            pure = false;
        }
        if !single_use && next == key {
            st.ref_handle().lasting();
            let published = if pure && !lean_rt::obj::global_has_impure() {
                realize::certify_pure_root(rt, st.ref_handle());
                st
            } else {
                let published = State::from(realize::imported_state(rt, st.ref_handle(), Ref::scalar(0))?);
                published.ref_handle().lasting();
                published
            };
            rt.host.exts.source_map_states.insert((i, next), published.clone());
            st = published;
        } else if single_use && !in_lane && next == key {
            if pure && !lean_rt::obj::global_has_impure() {
                realize::certify_pure_root(rt, st.ref_handle());
            }
            rt.host.exts.source_map_states.insert((i, next), st.clone());
        } else if in_lane && next == key {
            if pure && !lean_rt::obj::global_has_impure() {
                realize::certify_pure_root(rt, st.ref_handle());
            }
            rt.host.exts.lane_source_map_states.insert((i, next), st.clone());
        }
    }
    Ok(st)
}

/// If `descr` is a `registerSimpleScopedEnvExtensionWithSummaries` descriptor backed by
/// `SimpModuleSummary.addImported` or `InstanceModuleSummary.addImported` (and its companion
/// `.moduleSummary` extension is registered), return `(kind, summary_name, initial, fns)`.
fn summary_scoped_info<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    descr: Ref<'a>,
) -> R<Option<(super::simp::trie::summary::SummaryKind, String, Ref<'a>, super::simp::trie::summary::SummaryMergeFns)>> {
    use super::simp::trie::summary::{SummaryKind, SummaryMergeFns};
    if rt.host.exts.simple_scoped_decode != Some(descr.field(2).addr()) {
        return Ok(None);
    }
    let fns = match rt.host.exts.summary_merge_fns {
        Some(f) => f,
        None => {
            let Some(f) = SummaryMergeFns::lookup(rt) else {
                return Ok(None);
            };
            rt.host.exts.summary_merge_fns = Some(f);
            f
        }
    };
    let globals = descr.field(9);
    let Some((gf, 6, 3)) = globals.closure_info() else {
        return Ok(None);
    };
    if gf != fns.with_summaries_lam {
        return Ok(None);
    }
    let [summary_name_ref, add_imported, initial] = globals.children_slice() else {
        return Ok(None);
    };
    let kind = match add_imported.closure_info() {
        Some((af, 4, 0)) if af == fns.simp_add_imported || af == fns.simp_add_imported_boxed => SummaryKind::Simp,
        Some((af, 4, 0)) if af == fns.inst_add_imported || af == fns.inst_add_imported_boxed => SummaryKind::Instance,
        _ => return Ok(None),
    };
    let summary_name = name_text(*summary_name_ref);
    let count = registered_extensions(rt)?;
    if rt.host.exts.registered_ext_names_cache.0 != count {
        let names = extension_names(rt)?.into_values().collect();
        rt.host.exts.registered_ext_names_cache = (count, names);
    }
    if !rt.host.exts.registered_ext_names_cache.1.contains(&summary_name) {
        return Ok(None);
    }
    Ok(Some((kind, summary_name, *initial, fns)))
}

/// Try to build a `registerSimpleScopedEnvExtensionWithSummaries` extension's imported state
/// (`SimpModuleSummary` or `InstanceModuleSummary`) directly in Rust, avoiding per-module
/// `getModuleEntries` loops, Lean `DiscrTree.ofModuleRoots`/`groupByKey` folds, and unescaped
/// `mergeGroup` thunk publication walks.
fn summary_scoped_state<C: Core>(
    rt: &mut Rt<H<C>>,
    i: usize,
    descr: Ref<'_>,
    module: Name,
    ext_name: &str,
    env_root: Ref<'_>,
    image_table: &ImageEntryTable,
    module_arrays_empty: bool,
) -> R<Option<(State, ImportPurity)>> {
    use super::simp::trie::summary::build_summary_scoped_state;
    if !super::file_build() {
        return Ok(None);
    }
    let Some((kind, summary_name, initial, fns)) = summary_scoped_info(rt, descr)? else {
        return Ok(None);
    };
    let env_view = Env::of(env_root)?;
    if !env_view.engine() {
        return Ok(None);
    }
    let consts = imported_projection(env_view).into_obj();
    let summary_table = image_entry_table(rt, &summary_name)?;
    let has_ir_summary = rt.host.im.ir_entry_directory().is_ok_and(|d| d.contains_key(summary_name.as_str()));
    let has_ir_ext = rt.host.im.ir_entry_directory().is_ok_and(|d| d.contains_key(ext_name));

    let summary_build = if has_project_entries(rt, &summary_name) {
        collect_project_entries(rt, &summary_name)
    } else {
        Vec::new()
    };
    let ext_build = if module_arrays_empty {
        Vec::new()
    } else {
        collect_project_entries(rt, ext_name)
    };

    let (n_srcs, sum_img_at, ext_img_at, sum_build_at, ext_build_at, builds_no_data) = {
        let view = imported(rt, module)?;
        let n_srcs = view.srcs.len();
        let mut sum_img_at: Vec<(usize, usize, bool)> = Vec::new();
        if has_ir_summary {
            for &k in &view.images_without_data {
                if let Src::Image(img) = view.srcs[k].0 {
                    sum_img_at.push((k, img as usize, false));
                }
            }
        }
        for &img in summary_table.present() {
            if let Some(&k) = view.image_pos.get(&img) && view.srcs[k].1.is_some() {
                sum_img_at.push((k, img, true));
            }
        }
        let mut ext_img_at: Vec<(usize, usize, bool)> = Vec::new();
        if has_ir_ext {
            for &k in &view.images_without_data {
                if let Src::Image(img) = view.srcs[k].0 {
                    ext_img_at.push((k, img as usize, false));
                }
            }
        }
        for &img in image_table.present() {
            if let Some(&k) = view.image_pos.get(&img) && view.srcs[k].1.is_some() {
                ext_img_at.push((k, img, true));
            }
        }
        let sum_build_at: Vec<(usize, Ref<'static>)> = summary_build
            .into_iter()
            .filter_map(|(id, arr)| {
                let &k = view.build_pos.get(&id)?;
                view.srcs[k].1.is_some().then_some((k, arr))
            })
            .collect();
        let ext_build_at: Vec<(usize, Ref<'static>)> = ext_build
            .into_iter()
            .filter_map(|(id, arr)| {
                let &k = view.build_pos.get(&id)?;
                view.srcs[k].1.is_some().then_some((k, arr))
            })
            .collect();
        let builds_no_data = view.builds_without_data.clone();
        (n_srcs, sum_img_at, ext_img_at, sum_build_at, ext_build_at, builds_no_data)
    };

    let mut summary_entries: Vec<Option<Ref<'static>>> = vec![None; n_srcs];
    for (k, img, has_data) in sum_img_at {
        let arr = if has_data {
            visible_image_entries(rt, img, &summary_table).map(Persistent::get)
        } else {
            ir_entries(rt, img, &summary_name).map(Persistent::get)
        };
        if let Some(a) = arr && a.array_size() > 0 {
            summary_entries[k] = Some(a.array_get(0));
        }
    }
    for (k, arr) in sum_build_at {
        if arr.array_size() > 0 {
            summary_entries[k] = Some(arr.array_get(0));
        }
    }
    for &(k, id) in &builds_no_data {
        if let Some(arr) = module_ir_entries_by_id(rt, id, &summary_name) && arr.array_size() > 0 {
            summary_entries[k] = Some(arr.array_get(0));
        }
    }

    let mut ext_entries: Vec<Option<Ref<'static>>> = vec![None; n_srcs];
    for (k, img, has_data) in ext_img_at {
        let arr = if has_data {
            visible_image_entries(rt, img, image_table).map(Persistent::get)
        } else {
            ir_entries(rt, img, ext_name).map(Persistent::get)
        };
        if let Some(a) = arr && a.array_size() > 0 {
            ext_entries[k] = Some(a);
        }
    }
    for (k, arr) in ext_build_at {
        if arr.array_size() > 0 {
            ext_entries[k] = Some(arr);
        }
    }
    for &(k, id) in &builds_no_data {
        if let Some(arr) = module_ir_entries_by_id(rt, id, ext_name) && arr.array_size() > 0 {
            ext_entries[k] = Some(arr);
        }
    }

    let Some((state, escaped_ok)) = build_summary_scoped_state(
        rt,
        i,
        kind,
        descr,
        initial,
        consts,
        fns,
        &summary_entries,
        &ext_entries,
    )? else {
        return Ok(None);
    };
    // Always use `ImportPurity::Escaped` (module-scoped) rather than `Pure` because `ImportedDeclKeyedMap`
    // retains the module-scoped `ImportedConstsHandle`.
    let purity = if escaped_ok { ImportPurity::Escaped } else { ImportPurity::Unknown };
    Ok(Some((state, purity)))
}

/// Cached persistent-image prefix for `_private.Lean.Namespace.0.Lean.namespacesExt`.
/// Every entry in `seq` is the address of an immortal persistent image entry array (`is_persistent()`)
/// paired with its importing module's `isExported` visibility bit (`0 = .private`, `1 = .public`).
#[derive(Clone)]
struct NamespacesPrefix {
    seq: Vec<(usize, u8)>,
    num_buckets: usize,
    size: usize,
    smap: State,
    pure: bool,
}

const NAMESPACES_EXT: &str = "_private.Lean.Namespace.0.Lean.namespacesExt";
const MAX_NAMESPACES_CACHE: usize = 8;

/// An empty `Lean.PHashMap Name Any` (`PersistentHashMap.empty`).
fn empty_name_phm() -> Obj<lean::PersistentHashMap<lean::Name, Any>> {
    let entries = Obj::array_of(
        (0..32).map(|_| Obj::<lean::PhmEntry<lean::Name, Any, lean::PhmNode<lean::Name, Any>>>::null()),
    );
    Obj::<lean::PhmNode<lean::Name, Any>>::entries(entries)
}

/// Upgrade an existing `.private` (`0`) entry for `key` to `.public` (`1`) in place in an `AssocList`,
/// preserving bucket order (matching `Std.DHashMap.Internal.AssocList.Const.alter`).
fn assoc_upgrade_public(
    list: Obj<lean::AssocList<lean::Name, Any>>,
    key: Obj<lean::Name>,
) -> Obj<lean::AssocList<lean::Name, Any>> {
    match list.into_mut() {
        lean::AssocListMut::Nil => Obj::<lean::AssocList<lean::Name, Any>>::nil(),
        lean::AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                lean::AssocListView::Cons(v) => lean_rt::name::eq(v.key(), key.borrow()),
                lean::AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            if matched {
                c.set_key(key);
                c.set_value(Obj::scalar(1));
            } else {
                c.update_tail(|tail| assoc_upgrade_public(tail, key));
            }
            c.into_obj()
        }
    }
}

/// Apply one `(key, vis)` update matching `Lean.namespacesExt`'s `addImportedFn`
/// (`map.alter e fun | some .public => some .public | _ => some vis`, where `.private = 0`, `.public = 1`).
#[inline]
fn alter_namespace_bucket(
    buckets: &mut [Obj<lean::AssocList<lean::Name, Any>>],
    size: &mut usize,
    mask: usize,
    key: Ref<'_, lean::Name>,
    vis: u8,
) {
    let h = lean_rt::name::hash(key);
    let fold = h ^ (h >> 32);
    let idx = ((fold ^ (fold >> 16)) as usize) & mask;
    let slot = &mut buckets[idx];
    let mut cur = slot.borrow();
    let mut found_vis: Option<u8> = None;
    while let lean::AssocListView::Cons(c) = cur.view() {
        if lean_rt::name::eq(c.key(), key) {
            found_vis = Some(c.value().unbox() as u8);
            break;
        }
        cur = c.tail();
    }
    match found_vis {
        None => {
            let old = std::mem::replace(slot, Obj::<lean::AssocList<lean::Name, Any>>::nil());
            *slot = Obj::<lean::AssocList<lean::Name, Any>>::cons(key.to_owned(), Obj::scalar(vis as usize), old);
            *size += 1;
        }
        Some(1) => {}
        Some(_) if vis == 0 => {}
        Some(_) => {
            let old = std::mem::replace(slot, Obj::<lean::AssocList<lean::Name, Any>>::nil());
            *slot = assoc_upgrade_public(old, key.to_owned());
        }
    }
}

/// Fold a slice of `(entries_array, vis)` pairs into `buckets`/`size`. Returns `false` if any element
/// is not a `Lean.Name` so the caller can fall back to Lean IR.
fn fold_namespace_entries(
    buckets: &mut [Obj<lean::AssocList<lean::Name, Any>>],
    size: &mut usize,
    mask: usize,
    slice: &[(Ref<'_>, u8)],
) -> bool {
    for &(es, vis) in slice {
        let Ok(arr) = es.downcast::<lean_rt::view::Array<Any>>() else {
            return false;
        };
        for elem in arr.iter() {
            let Ok(name) = elem.downcast::<lean::Name>() else {
                return false;
            };
            alter_namespace_bucket(buckets, size, mask, name, vis);
        }
    }
    true
}

/// Build an `SMap Name Environment.Visibility` (`stage1 = false`, `map1 = DHashMap`, `map2 = empty PHM`).
fn finish_namespaces_smap(
    size: usize,
    buckets: Vec<Obj<lean::AssocList<lean::Name, Any>>>,
) -> Obj<lean::SMap<lean::Name, Any>> {
    let raw = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(
        Obj::small(size),
        Obj::array_of(buckets.into_iter()),
    );
    Obj::<lean::SMap<lean::Name, Any>>::new(false, raw, empty_name_phm())
}

const INDIRECT_MOD_USE_EXT: &str = "Lean.indirectModUseExt";

fn assoc_push_mod_idx(
    list: Obj<lean::AssocList<lean::Name, Any>>,
    key: Obj<lean::Name>,
    mod_idx: Obj,
) -> Obj<lean::AssocList<lean::Name, Any>> {
    match list.into_mut() {
        lean::AssocListMut::Nil => Obj::<lean::AssocList<lean::Name, Any>>::nil(),
        lean::AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                lean::AssocListView::Cons(v) => lean_rt::name::eq(v.key(), key.borrow()),
                lean::AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            if matched {
                c.set_key(key);
                c.update_value(|old| {
                    let arr = old.downcast::<lean_rt::view::Array<Any>>().expect("verified ModuleIdx array");
                    arr.push(mod_idx).erase()
                });
            } else {
                c.update_tail(|tail| assoc_push_mod_idx(tail, key, mod_idx));
            }
            c.into_obj()
        }
    }
}

fn expand_name_buckets(
    source: Vec<Obj<lean::AssocList<lean::Name, Any>>>,
) -> Vec<Obj<lean::AssocList<lean::Name, Any>>> {
    let new_len = source.len() * 2;
    let mask = new_len - 1;
    let mut target = vec![Obj::<lean::AssocList<lean::Name, Any>>::nil(); new_len];
    for mut es in source {
        while let lean::AssocListMut::Cons(mut c) = es.into_mut() {
            let tail = c.replace_tail(Obj::<lean::AssocList<lean::Name, Any>>::nil());
            let hash = match c.get().view() {
                lean::AssocListView::Cons(v) => lean_rt::name::hash(v.key()),
                lean::AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            let fold = hash ^ (hash >> 32);
            let idx = ((fold ^ (fold >> 16)) as usize) & mask;
            let old = std::mem::replace(&mut target[idx], Obj::<lean::AssocList<lean::Name, Any>>::nil());
            c.set_tail(old);
            target[idx] = c.into_obj();
            es = tail;
        }
    }
    target
}

/// Pure-Rust `addImportedFn` for `Lean.indirectModUseExt` (`Lean/ExtraModUses.lean`):
/// builds `SimplePersistentEnvExtensionState` `(List.nil, Std.HashMap Name (Array ModuleIdx))`
/// from `ordered : Array (Array IndirectModUse)`, matching `Std.HashMap.alter` bit-for-bit.
/// Returns `None` if `ordered` or any entry does not match the pinned-toolchain layout so the caller traps.
fn build_indirect_mod_use_state(ordered: Ref<'_>) -> Option<Obj> {
    let ordered_arr = ordered.downcast::<lean_rt::view::Array<Any>>().ok()?;
    let empty = Persistent::empty_array().get();
    // Std.DHashMap.emptyWithCapacity 8: (8 * 4 / 3).nextPowerOfTwo = 16 buckets.
    let mut buckets = vec![Obj::<lean::AssocList<lean::Name, Any>>::nil(); 16];
    let mut size: usize = 0;
    for (mod_idx, slot) in ordered_arr.iter().enumerate() {
        if slot.same(empty) {
            continue;
        }
        let entries = slot.downcast::<lean_rt::view::Array<Any>>().ok()?;
        if entries.len() == 0 {
            continue;
        }
        for entry in entries.iter() {
            let fields = entry.ctor_fields()?;
            if entry.tag() != 0 || !entry.scalars().is_empty() || fields.len() != 2 {
                return None;
            }
            let decl_name = fields[1].downcast::<lean::Name>().ok()?;
            let h = lean_rt::name::hash(decl_name);
            let fold = h ^ (h >> 32);
            let idx = ((fold ^ (fold >> 16)) as usize) & (buckets.len() - 1);
            let mut cur = buckets[idx].borrow();
            let mut found = false;
            while let lean::AssocListView::Cons(c) = cur.view() {
                if lean_rt::name::eq(c.key(), decl_name) {
                    found = true;
                    break;
                }
                cur = c.tail();
            }
            let mod_obj = Obj::small(mod_idx).erase();
            if found {
                let old = std::mem::replace(&mut buckets[idx], Obj::<lean::AssocList<lean::Name, Any>>::nil());
                buckets[idx] = assoc_push_mod_idx(old, decl_name.to_owned(), mod_obj);
            } else {
                let arr = Obj::<lean_rt::view::Array<Any>>::array_of([mod_obj].into_iter()).erase();
                let old = std::mem::replace(&mut buckets[idx], Obj::<lean::AssocList<lean::Name, Any>>::nil());
                buckets[idx] = Obj::<lean::AssocList<lean::Name, Any>>::cons(decl_name.to_owned(), arr, old);
                size += 1;
                if (size * 4) / 3 > buckets.len() {
                    buckets = expand_name_buckets(buckets);
                }
            }
        }
    }
    let raw = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(
        Obj::small(size),
        Obj::array_of(buckets.into_iter()),
    );
    Some(Obj::ctor(0, [Obj::scalar(0), raw.erase()], 0))
}

fn indirect_mod_use_ext_state<C: Core>(
    rt: &mut Rt<H<C>>,
    module: Name,
    i: usize,
    image_table: &ImageEntryTable,
    build: impl FnOnce(&mut Rt<H<C>>) -> Vec<(ModuleId, Ref<'static>)>,
) -> R<(Obj, ImportPurity)> {
    let key = (module.0, i);
    if let Some(st) = rt.host.exts.imported_states.get(&key).cloned() {
        let purity = if !lean_rt::obj::global_has_impure() && realize::is_certified(rt, st.ref_handle()) {
            ImportPurity::Pure
        } else {
            ImportPurity::Unknown
        };
        return Ok((st.into_obj(), purity));
    }
    let ordered = lean_entries(
        rt,
        module,
        i,
        EntrySource::Declarations,
        INDIRECT_MOD_USE_EXT,
        image_table.present(),
        |rt, m| Ok(visible_image_entries(rt, m, image_table)),
        build,
    )?;
    let Some(st) = build_indirect_mod_use_state(ordered.borrow()) else {
        return Err(Trap(format!("unexpected imported entry shape for {INDIRECT_MOD_USE_EXT}")));
    };
    let mut pure = !lean_rt::obj::global_has_impure();
    if pure {
        let empty = Persistent::empty_array().get();
        let ordered_arr = ordered.borrow().downcast::<lean_rt::view::Array<Any>>().map_err(Trap)?;
        for slot in ordered_arr.iter() {
            if !slot.same(empty) && slot.array_size() > 0 && !entries_certified(rt, slot) {
                pure = false;
                break;
            }
        }
    }
    let purity = if pure && !lean_rt::obj::global_has_impure() {
        realize::certify_pure_root(rt, st.borrow());
        ImportPurity::Pure
    } else {
        ImportPurity::Unknown
    };
    rt.host.exts.imported_states.insert(key, State::from(st.clone()));
    Ok((st, purity))
}

/// Fast, bit-for-bit exact Rust import fold for `_private.Lean.Namespace.0.Lean.namespacesExt`
/// (`Lean/Namespace.lean`), with persistent-image prefix caching across modules and `ImportPurity::Pure`.
/// Returns `Ok(None)` if any entry is malformed so `build_state` falls back to Lean IR.
fn namespaces_ext_state<C: Core>(
    rt: &mut Rt<H<C>>,
    module: Name,
    image_table: &ImageEntryTable,
    build: impl FnOnce(&mut Rt<H<C>>) -> Vec<(ModuleId, Ref<'static>)>,
) -> R<Option<(Obj, ImportPurity)>> {
    let build_entries = build(rt);
    let build_map: FxHashMap<ModuleId, Ref<'static>> = build_entries.into_iter().collect();
    let has_ir_ext = rt.host.im.ir_entry_directory().is_ok_and(|d| d.contains_key(NAMESPACES_EXT));
    let (n_srcs, srcs, modules_arr) = {
        let view = imported(rt, module)?;
        let header = view.header.ref_handle().downcast::<lean::EnvironmentHeader>().map_err(Trap)?;
        let mods = header.modules();
        let n = view.srcs.len().min(mods.len());
        (n, view.srcs.clone(), mods.to_owned())
    };
    let modules_ref = modules_arr.borrow();
    let empty = Persistent::empty_array().get();
    let mut non_empty: Vec<(Ref<'static>, u8)> = Vec::new();
    let mut total_capacity: usize = 0;
    for (k, &(src, level)) in srcs.iter().take(n_srcs).enumerate() {
        let es: Option<Ref<'static>> = match src {
            Src::Image(img) => {
                let img = img as usize;
                if level.is_some() {
                    visible_image_entries(rt, img, image_table).map(Persistent::get)
                } else if has_ir_ext {
                    ir_entries(rt, img, NAMESPACES_EXT).map(Persistent::get)
                } else {
                    None
                }
            }
            Src::Build(_, id) => {
                if level.is_some() {
                    build_map.get(&id).copied()
                } else {
                    module_ir_entries_by_id(rt, id, NAMESPACES_EXT)
                }
            }
        };
        if let Some(es) = es && !es.same(empty) {
            let len = es.array_size();
            if len > 0 {
                let vis = u8::from(modules_ref.get(k).expect("header module").to_import().is_exported());
                non_empty.push((es, vis));
                total_capacity += len;
            }
        }
    }
    let target_buckets = ((total_capacity * 4) / 3).next_power_of_two();
    let mask = target_buckets - 1;
    let img_prefix_len = non_empty.iter().take_while(|&&(es, _)| es.is_persistent()).count();

    let mut img_pure = !lean_rt::obj::global_has_impure();
    let mut all_pure = img_pure;
    for (idx, &(es, _)) in non_empty.iter().enumerate() {
        if !all_pure { break; }
        if !entries_certified(rt, es) {
            all_pure = false;
            if idx < img_prefix_len {
                img_pure = false;
            }
        }
    }

    let in_lane = rt.host.exts.lane_mode || crate::build::recovery::in_lane();

    // Look for the longest cached persistent-image prefix matching `target_buckets` and `non_empty`.
    let best: Option<NamespacesPrefix> = {
        let candidates = rt.host.exts.namespaces_cache.iter()
            .chain(in_lane.then(|| rt.host.exts.lane_namespaces_cache.iter()).into_iter().flatten());
        candidates
            .filter(|p| {
                p.num_buckets == target_buckets
                    && p.seq.len() <= non_empty.len()
                    && (p.seq.is_empty()
                        || (p.seq[p.seq.len() - 1]
                            == (non_empty[p.seq.len() - 1].0.addr(), non_empty[p.seq.len() - 1].1)))
                    && p.seq.iter().zip(non_empty.iter()).all(|(&(a, v), &(es, ev))| a == es.addr() && v == ev)
            })
            .max_by_key(|p| p.seq.len())
            .cloned()
    };

    if let Some(hit) = &best && hit.seq.len() == non_empty.len() {
        let purity = if hit.pure && all_pure && !lean_rt::obj::global_has_impure() {
            ImportPurity::Pure
        } else {
            ImportPurity::Unknown
        };
        return Ok(Some((hit.smap.clone().into_obj(), purity)));
    }

    let (mut buckets, mut size, start_idx) = match best {
        Some(hit) => {
            let smap_ref = hit.smap.ref_handle().downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
            let cloned: Vec<_> = smap_ref.field1().buckets().iter().map(|b| b.to_owned()).collect();
            (cloned, hit.size, hit.seq.len())
        }
        None => {
            (vec![Obj::<lean::AssocList<lean::Name, Any>>::nil(); target_buckets], 0usize, 0usize)
        }
    };

    // Advance through the persistent-image prefix first and snapshot it for sibling modules.
    if img_prefix_len > start_idx {
        if !fold_namespace_entries(&mut buckets, &mut size, mask, &non_empty[start_idx..img_prefix_len]) {
            return Ok(None);
        }
        let seq: Vec<(usize, u8)> = non_empty[..img_prefix_len].iter().map(|&(es, v)| (es.addr(), v)).collect();
        let prefix_size = size;
        let prefix_smap = if img_prefix_len == non_empty.len() {
            finish_namespaces_smap(prefix_size, buckets)
        } else if rt.host.exts.single_module_mode {
            if !fold_namespace_entries(&mut buckets, &mut size, mask, &non_empty[img_prefix_len..]) {
                return Ok(None);
            }
            let final_smap = finish_namespaces_smap(size, buckets);
            let purity = if all_pure && !lean_rt::obj::global_has_impure() { ImportPurity::Pure } else { ImportPurity::Unknown };
            return Ok(Some((final_smap.erase(), purity)));
        } else {
            let mut tail_buckets = buckets.clone();
            let snap = finish_namespaces_smap(prefix_size, buckets);
            if !fold_namespace_entries(&mut tail_buckets, &mut size, mask, &non_empty[img_prefix_len..]) {
                return Ok(None);
            }
            let final_smap = finish_namespaces_smap(size, tail_buckets);
            let snap_state = State::from(snap.erase());
            let entry = NamespacesPrefix {
                seq,
                num_buckets: target_buckets,
                size: prefix_size,
                smap: snap_state,
                pure: img_pure,
            };
            let cache = if in_lane { &mut rt.host.exts.lane_namespaces_cache } else { &mut rt.host.exts.namespaces_cache };
            if cache.len() >= MAX_NAMESPACES_CACHE {
                cache.remove(0);
            }
            cache.push(entry);
            let purity = if all_pure && !lean_rt::obj::global_has_impure() { ImportPurity::Pure } else { ImportPurity::Unknown };
            return Ok(Some((final_smap.erase(), purity)));
        };
        let snap_state = State::from(prefix_smap.clone().erase());
        let entry = NamespacesPrefix {
            seq,
            num_buckets: target_buckets,
            size: prefix_size,
            smap: snap_state,
            pure: img_pure,
        };
        let cache = if in_lane { &mut rt.host.exts.lane_namespaces_cache } else { &mut rt.host.exts.namespaces_cache };
        if cache.len() >= MAX_NAMESPACES_CACHE {
            cache.remove(0);
        }
        cache.push(entry);
        let purity = if all_pure && !lean_rt::obj::global_has_impure() { ImportPurity::Pure } else { ImportPurity::Unknown };
        return Ok(Some((prefix_smap.erase(), purity)));
    }

    if start_idx < non_empty.len()
        && !fold_namespace_entries(&mut buckets, &mut size, mask, &non_empty[start_idx..])
    {
        return Ok(None);
    }
    let smap = finish_namespaces_smap(size, buckets);
    let purity = if all_pure && !lean_rt::obj::global_has_impure() { ImportPurity::Pure } else { ImportPurity::Unknown };
    Ok(Some((smap.erase(), purity)))
}

fn cached_empty_import_state<C: Core>(
    rt: &mut Rt<H<C>>,
    i: usize,
    p: Ref<'_>,
    name: &str,
    ctx: Obj,
) -> R<State> {
    if let Some(cached) = rt.host.exts.empty_import_states.get(&i) {
        return Ok(cached.clone());
    }
    let add = p.field(2).to_owned();
    let empty = Persistent::empty_array().get().to_owned();
    let out = rt.apply_obj(add, [empty, ctx, Obj::scalar(0)])?;
    let st = State::from(est_value_obj(rt, out, &format!("the state of {name}"))?);
    if !rt.host.exts.lane_mode && !crate::build::recovery::in_lane() {
        st.ref_handle().lasting();
    }
    rt.host.exts.empty_import_states.insert(i, st.clone());
    Ok(st)
}

/// Fast path for `Lean.Compiler.LCNF.Specialize.specCacheExt` in file builds:
/// `exportEntriesFnEx?` only emits entries at `OLeanLevel.private` (`exported := #[], server := #[]`),
/// `addImportedFn` is `fun es => (mkStateFromImportedEntries addEntry {} es).switch` (which ignores empty
/// per-module arrays), and nothing reads `specCacheExt`'s `importedEntries` directly. Skipping non-private
/// imports avoids faulting deferred cold `.olean` / build cold sections, and passing only the non-empty
/// arrays in module order (or caching `addImportedFn #[]` when none exist) avoids building and folding the
/// dense `importedEntries` array across all imports.
fn spec_cache_ext_state<C: Core>(
    rt: &mut Rt<H<C>>,
    module: Name,
    i: usize,
    p: Ref<'_>,
    ctx: Obj,
) -> R<State> {
    let key = (module.0, i);
    if let Some(st) = rt.host.exts.imported_states.get(&key) {
        return Ok(st.clone());
    }
    let image_table = image_entry_table(rt, SPEC_CACHE_EXT)?;
    let has_ir_ext = rt.host.im.ir_entry_directory().is_ok_and(|d| d.contains_key(SPEC_CACHE_EXT));
    let project = rt.host.exts.project.clone();
    let empty = Persistent::empty_array().get();
    let (img_with_data, img_no_data, build_positions, builds_without_data): (
        Vec<(usize, usize)>,
        Vec<(usize, usize)>,
        Vec<(usize, ModuleId)>,
        Vec<(usize, ModuleId)>,
    ) = {
        let view = imported(rt, module)?;
        let mut img_with_data = Vec::new();
        for &m in image_table.present() {
            if let Some(&k) = view.image_pos.get(&m) && view.srcs[k].1.is_some() {
                img_with_data.push((k, m));
            }
        }
        let mut img_no_data = Vec::new();
        if has_ir_ext {
            for &k in &view.images_without_data {
                if let Src::Image(img) = view.srcs[k].0 {
                    img_no_data.push((k, img as usize));
                }
            }
        }
        let mut build_positions = Vec::new();
        for &(id, private) in project.iter() {
            if !private {
                continue;
            }
            if let Some(&k) = view.build_pos.get(&id) && view.srcs[k].1.is_some() {
                build_positions.push((k, id));
            }
        }
        (img_with_data, img_no_data, build_positions, view.builds_without_data.clone())
    };
    let mut non_empty: Vec<(usize, Obj)> = Vec::new();
    for (k, m) in img_with_data {
        let private = match &rt.host.exts.visible {
            None => true,
            Some(v) => matches!(v.get(&m), Some(&true)),
        };
        if private
            && let Some(field) = image_table.get(m, true)
            && !field.get().same(empty)
            && field.get().array_size() > 0
        {
            non_empty.push((k, field.get().to_owned()));
        }
    }
    for (k, img) in img_no_data {
        if let Some(field) = ir_entries(rt, img, SPEC_CACHE_EXT)
            && !field.get().same(empty)
            && field.get().array_size() > 0
        {
            non_empty.push((k, field.get().to_owned()));
        }
    }
    let is_cold = is_cold_entry_ext(SPEC_CACHE_EXT);
    let mut ext_id = rt.host.exts.artifacts.ext_names.get(SPEC_CACHE_EXT);
    for (k, id) in build_positions {
        let arr = module_entries_fast(rt, id, true, SPEC_CACHE_EXT, is_cold, &mut ext_id);
        if non_empty_array(arr) {
            non_empty.push((k, arr.to_owned()));
        }
    }
    for (k, id) in builds_without_data {
        if let Some(arr) = module_ir_entries_by_id(rt, id, SPEC_CACHE_EXT) && non_empty_array(arr) {
            non_empty.push((k, arr.to_owned()));
        }
    }
    if non_empty.is_empty() {
        return cached_empty_import_state(rt, i, p, SPEC_CACHE_EXT, ctx);
    }
    non_empty.sort_unstable_by_key(|&(k, _)| k);
    let ordered = Obj::array(non_empty.into_iter().map(|(_, a)| a));
    let add = p.field(2).to_owned();
    let out = rt.apply_obj(add, [ordered, ctx, Obj::scalar(0)])?;
    let st = State::from(est_value_obj(rt, out, &format!("the state of {SPEC_CACHE_EXT}"))?);
    rt.host.exts.imported_states.insert(key, st.clone());
    Ok(st)
}

fn build_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>) -> R<ImportState> {
    let i = ext_idx(ext);
    let p = persistent_ext(rt, i)?;
    // An environment imported without its extensions (`importModules` without `loadExts`): each persistent one's
    // initial state with its imported entries, as `setImportedEntries` leaves it before `finalizePersistentExtensions`.
    if let Some(p) = &p && !realize::extensions_loaded(rt) {
        let name = name_text(p.ref_handle().field(1));
        let module = rt.elab().module;
        let entries = header_entries(rt, module, &name, |main| main)?;
        let payload = imported_extension_state(rt, ext, entries)?;
        return Ok(ImportState { entries: None, payload, scoped_layer: None, is_scoped: false, previous: None, purity: ImportPurity::Unknown });
    }
    let Some(p) = p else {
        rt.host.exts.initial.insert(i);
        let out = rt.apply_obj(ext.field(1).to_owned(), [Obj::scalar(0)])?;
        let payload = State::from(est_value_obj(rt, out, "the initial state of an environment extension")?);
        return Ok(ImportState { entries: None, payload, scoped_layer: None, is_scoped: false, previous: None, purity: ImportPurity::Unknown });
    };
    let name = name_text(p.ref_handle().field(1));
    if rt.trace_frames {
        eprintln!("[ext] building {name} (extension {i})");
    }
    ensure_import_layers(rt);
    let module = rt.elab().module;
    let env_root = resolve_environment(rt, module)?;
    let opts = super::options::header(rt)?.erase();
    let ctx = Obj::ctor(0, [env_root.clone().into_obj(), opts], 0);
    // The current module's records of the extension are added as it makes them (`catch_up`).
    let from_records = super::file_build() && decoded(rt, &name)?;
    if super::file_build() && ignores_imported_entries(&name) {
        if from_records {
            rt.host.exts.applied.insert(i, (p.clone(), 0));
        }
        let payload = cached_empty_import_state(rt, i, p.ref_handle(), &name, ctx)?;
        return Ok(ImportState { entries: Some(State::of(empty_array())), payload, scoped_layer: None, is_scoped: false, previous: None, purity: ImportPurity::Unknown });
    }
    if super::file_build() && name == SPEC_CACHE_EXT {
        if from_records {
            rt.host.exts.applied.insert(i, (p.clone(), 0));
        }
        let payload = spec_cache_ext_state(rt, module, i, p.ref_handle(), ctx)?;
        return Ok(ImportState { entries: Some(State::of(empty_array())), payload, scoped_layer: None, is_scoped: false, previous: None, purity: ImportPurity::Unknown });
    }
    // A build module's entries are those it exported when it ended, as an image module's are its `.olean`'s.
    let exported = super::file_build();
    let scoped = scoped_descr(rt, i)?;
    let module_arrays_empty = !exported || !has_project_entries(rt, &name);
    let replay_map = matches!(name.as_str(), "Lean.Meta.congrKindsExt" | "Lean.Meta.funIndInfoExt" | "reducibilityCore"
        | "Lean.projectionFnInfoExt" | "_private.Lean.Structure.0.Lean.structureExt" | "Lean.Meta.Match.Extension.extension"
        | "Lean.auxRecExt" | "Lean.noConfusionExt" | "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"
        | "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"
        | "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt" | "Lean.noncomputableExt" | "Lean.Meta.matcherLikeExt"
        | "Lean.Meta.completionBlackListExt" | "Lean.classExtension" | "Lean.Elab.Structural.eqnInfoExt" | "Lean.Elab.WF.eqnInfoExt"
        | "Lean.Elab.PartialFixpoint.eqnInfoExt" | "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr");
    // In file builds, build modules have their own `ModuleIdx` in `EnvironmentHeader` and `importedEntries`, so
    // `MapDeclarationExtension`/`TagDeclarationExtension` extensions (`addImportedFn := fun _ => pure {}`) look up
    // imported entries via `getModuleEntries` as stock does. Only `classExtension` and `Match.Extension` fold
    // imported entries into their state in `addImportedFn`.
    let source_map = if super::file_build() {
        matches!(name.as_str(), "Lean.classExtension" | "Lean.Meta.Match.Extension.extension")
    } else {
        replay_map
    };
    let key = (rt.host.exts.dependency_layer, i);
    let image_table = image_entry_table(rt, &name)?;
    if from_records {
        rt.host.exts.applied.insert(i, (p.clone(), 0));
    }
    // Sparse non-empty build-module entries, fetched lazily only when `lean_entries` misses.
    let build = |rt: &mut Rt<H<C>>| -> Vec<(ModuleId, Ref<'static>)> {
        if module_arrays_empty { Vec::new() } else { collect_project_entries(rt, &name) }
    };
    let from_entries = exported && !module_arrays_empty;
    let fold = scoped.as_ref().filter(|d| scoped_globals(rt, d.ref_handle()).is_some());
    let scoped_layer = fold.is_some().then(|| {
        if from_entries { rt.host.exts.scoped_entries_layer } else { rt.host.exts.scoped_dependency_layer }
    });
    let mut previous_state: Option<State> = None;
    let (mut st, mut purity) = if let Some(descr) = fold {
        let target = scoped_layer.expect("scoped import layer");
        let empty = Persistent::empty_array().get();
        let (st, purity) = scoped_state(rt, p.ref_handle(), descr.ref_handle(), ctx.borrow(), target, |_, m, private| {
            Ok(image_table.get(m, private).map_or(empty, Persistent::get))
        })?;
        (st.into_obj(), purity)
    } else if !source_map {
        if let Some(descr) = &scoped
            && let Some((st, purity)) = summary_scoped_state(
                rt,
                i,
                descr.ref_handle(),
                module,
                &name,
                env_root.ref_handle(),
                &image_table,
                module_arrays_empty,
            )?
        {
            (st.into_obj(), purity)
        } else if name == NAMESPACES_EXT
            && let Some((st, purity)) = namespaces_ext_state(rt, module, &image_table, &build)?
        {
            (st, purity)
        } else if name == INDIRECT_MOD_USE_EXT {
            indirect_mod_use_ext_state(rt, module, i, &image_table, &build)?
        } else {
            // An arbitrary extension can depend on order and on empty modules' indices. Its imported state
            // uses the same module sequence as its importedEntries and the environment header.
            let key = (module.0, i);
            if !rt.host.exts.imported_states.contains_key(&key) {
                let add = p.ref_handle().field(2).to_owned();
                let ordered = lean_entries(rt, module, i, EntrySource::Declarations, &name, image_table.present(), |rt, m| Ok(visible_image_entries(rt, m, &image_table)), &build)?;
                let out = rt.apply_obj(add, [ordered, ctx.clone(), Obj::scalar(0)])?;
                let st = est_value_obj(rt, out, &format!("the state of {name}"))?;
                rt.host.exts.imported_states.insert(key, State::from(st));
            }
            (rt.host.exts.imported_states[&key].clone().into_obj(), ImportPurity::Unknown)
        }
    } else {
        if rt.host.exts.dependency_state_get(key).is_none() {
            let st = if super::file_build() {
                source_map_dep_state(rt, p.ref_handle(), i, &name, &image_table, ctx.borrow())?
            } else {
                // The fold reads a dense table by image index. Only its result is cached. The image
                // mappings and the closed empty-array literal own all the table's fields.
                let fields: Vec<_> = (0..rt.host.im.modules().len()).map(|m| {
                    LastingField::Persistent(visible_image_entries(rt, m, &image_table).unwrap_or_else(Persistent::empty_array))
                }).collect();
                let entries = OrderedEntries::new(fields, true);
                let add = p.ref_handle().field(2).to_owned();
                let out = rt.apply_obj(add, [entries.array.to_obj(), ctx.clone(), Obj::scalar(0)])?;
                State::from(est_value_obj(rt, out, &format!("the state of {name}"))?)
            };
            rt.host.exts.dependency_state_insert(key, st);
        }
        let mut target = if from_entries { rt.host.exts.entries_layer } else { rt.host.exts.dependency_layer };
        let mut pending = Vec::new();
        while rt.host.exts.dependency_state_get((target, i)).is_none() {
            pending.push(target);
            target = rt.host.exts.imports.node(target).parent();
        }
        let base_st = rt.host.exts.dependency_state_get((target, i)).expect("cached dependency state");
        previous_state = Some(base_st.clone());
        let mut st = base_st.into_obj();
        let in_lane = rt.host.exts.lane_mode || crate::build::recovery::in_lane();
        let single_use = in_lane || rt.host.exts.single_module_mode;
        let final_layer = pending.first().copied();
        let kind = maps::source_map_kind(&name);
        let mut add_entry: Option<Obj> = None;
        let mut checked_add_entry_imm = false;
        let steps: Vec<(Option<usize>, Ref<'static>)> = if in_lane && from_entries && target == rt.host.exts.dependency_layer {
            let pe = collect_project_entries(rt, &name);
            let mut v: Vec<(Option<usize>, Ref<'static>)> = pe.into_iter().map(|(_, es)| (None, es)).collect();
            if let Some(last) = v.last_mut() { last.0 = final_layer; }
            v
        } else {
            pending.into_iter().rev().map(|layer| {
                let ImportSource::Entries(module, private) = rt.host.exts.imports.node(layer).source() else { unreachable!("a build module's entries") };
                let es = module_entries(rt, module, private, &name);
                let save = (!single_use || Some(layer) == final_layer).then_some(layer);
                (save, es)
            }).collect()
        };
        let mut pure = !lean_rt::obj::global_has_impure()
            && realize::is_certified(rt, st.borrow());
        let epoch = lean_rt::obj::impure_epoch();
        for (save_layer, es) in steps {
            if pure && !realize::is_certified(rt, es) {
                pure = false;
            }
            st = if let Some(k) = kind {
                match maps::fold_source_map_entries(k, st, es) {
                    Ok(out) => out,
                    Err(_) => return Err(Trap(format!("unexpected state or entry shape for {name}"))),
                }
            } else {
                let f = add_entry.get_or_insert_with(|| p.ref_handle().field(3).to_owned());
                if pure && !checked_add_entry_imm {
                    checked_add_entry_imm = true;
                    if !realize::is_immutable_graph(rt, f.borrow()) {
                        pure = false;
                    }
                }
                let mut cur = st;
                for k in 0..es.array_size() {
                    cur = rt.apply_obj(f.clone(), [cur, es.array_get(k).to_owned()])?;
                }
                cur
            };
            if pure && lean_rt::obj::impure_epoch() != epoch {
                pure = false;
            }
            if let Some(layer) = save_layer {
                if pure && !lean_rt::obj::global_has_impure() {
                    realize::certify_pure_root(rt, st.borrow());
                }
                rt.host.exts.dependency_state_insert((layer, i), State::from(st.clone()));
            }
        }
        let purity = if pure && lean_rt::obj::impure_epoch() == epoch && !lean_rt::obj::global_has_impure() {
            ImportPurity::Pure
        } else {
            ImportPurity::Unknown
        };
        (st, purity)
    };
    // A declaration replay loads the current module's image, but its declarations are local to the
    // environment. Declaration extensions keep those entries in their state, rather than importedEntries.
    if !super::file_build() && replay_map {
        let current = rt.elab().m.st_ref().names.display(module);
        if let Some(&m) = rt.host.exts.module_indices.get(&current) {
            purity = ImportPurity::Unknown;
            rt.host.exts.replay_local.insert(i);
            // An image's entries are persistent.
            let entries = visible_image_entries(rt, m, &image_table).unwrap_or_else(Persistent::empty_array).get();
            let add = p.ref_handle().field(3).to_owned();
            for k in 0..entries.array_size() {
                let entry = entries.array_get(k);
                let tag = matches!(name.as_str(), "Lean.auxRecExt" | "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt"
                    | "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt" | "Lean.noncomputableExt" | "Lean.Meta.matcherLikeExt"
                    | "Lean.Meta.completionBlackListExt");
                let decl = if tag { entry } else { entry.field(0) };
                let decl = super::syntax::native_name_ref(&mut rt.host, decl);
                if rt.elab().m.is_hidden(decl) { continue; }
                st = rt.apply_obj(add.clone(), [st, entry.to_owned()])?;
            }
        }
    }
    if !super::file_build() && scoped.is_some() {
        purity = ImportPurity::Unknown;
        // Import folds stay shared; grind's derived view must not retain the replay's hidden theorem.
        // Discard this view at the declaration boundary, even when this target has no grind rules.
        let ext_name = p.ref_handle().field(1).downcast::<lean::Name>().map_err(Trap)?;
        let out = lean_rt::calls::grind_visible_state(rt, env_root.clone().into_obj(), ext_name, st, Erased)?;
        let pair = super::io_value(rt, out, "visible grind extension state")?;
        if pair.borrow().fst().unbox() != 0 { rt.host.exts.replay_local.insert(i); }
        st = pair.borrow().snd().to_owned();
    }
    // The states are shared across the build; the entries Lean code reads by `ModuleIdx` are in the module's order.
    let payload = State::from(st);
    let lean = State::from(lean_entries(rt, module, i, EntrySource::Declarations, &name, image_table.present(), |rt, m| Ok(visible_image_entries(rt, m, &image_table)), &build)?);
    if !rt.host.exts.ordered_entries[&(module.0, i, EntrySource::Declarations)].immutable {
        let whole = State::from(Obj::ctor(0, [lean.into_obj(), payload.into_obj()], 0));
        return Ok(ImportState { entries: None, payload: whole, scoped_layer: None, is_scoped: false, previous: None, purity: ImportPurity::Unknown });
    }
    Ok(ImportState { entries: Some(lean), payload, scoped_layer, is_scoped: scoped.is_some(), previous: previous_state, purity })
}

/// See the entries of the modules of `view` from now on, each module's private ones when its flag is set (the
/// engine's `module_view`, Lean's import rules), `order` being `view` in the order of the current module's imports.
/// Imported extension states and constants share their import layers; declaration-local extension versions and
/// temporary constants belong to this view.
/// An earlier module of the process stays bound only when the module loads it (`loads`), its constants being the
/// module's imports. Another one's constants are not in the module's environment: a binding of it would stand for the
/// module's own constant of the same name, which then has no epoch of its own.
pub fn enter_module_names<C: Core>(
    rt: &mut Rt<H<C>>,
    names: &crate::name::Names,
    view: &[(Name, bool)],
    order: &[(Name, bool)],
    loads: impl Fn(Name) -> bool,
) {
    module_indices(rt);
    let nlen = names.len();
    let valid = nlen >= rt.host.exts.name_cache_len
        && match &rt.host.exts.name_cache_anchor {
            None => true,
            Some((an, at)) => names.display(*an) == *at,
        };
    if !valid {
        rt.host.exts.image_by_name = Default::default();
        rt.host.exts.module_id_by_name = Default::default();
        rt.host.exts.name_cache_anchor = None;
    }
    rt.host.exts.name_cache_len = nlen;
    if rt.host.exts.name_cache_anchor.is_none()
        && let Some(&(first, _)) = view.first().or_else(|| order.first())
    {
        rt.host.exts.name_cache_anchor = Some((first, names.display(first)));
    }
    let mut visible = FxHashMap::with_capacity_and_hasher(view.len(), Default::default());
    let mut project = Vec::new();
    let mut missing = None;
    for &(n, private) in view {
        let img = match rt.host.exts.image_by_name.get(&n) {
            Some(&i) => i,
            None => {
                let text = names.display(n);
                let i = rt.host.exts.module_indices.get(&text).copied();
                let id = rt.host.exts.intern_module(&text);
                rt.host.exts.module_id_by_name.insert(n, id);
                rt.host.exts.image_by_name.insert(n, i);
                i
            }
        };
        if let Some(i) = img {
            visible.insert(i, private);
        } else {
            let id = match rt.host.exts.module_id_by_name.get(&n) {
                Some(&id) => id,
                None => {
                    let id = rt.host.exts.intern_module(&names.display(n));
                    rt.host.exts.module_id_by_name.insert(n, id);
                    id
                }
            };
            project.push((id, private));
            if !super::file_build() && missing.is_none() {
                missing = Some(format!("meta layer: module {} is not among LEAP_LEAN_IMPORTS's", names.display(n)));
            }
        }
    }
    let mut compact_order = Vec::with_capacity(order.len());
    for &(n, private) in order {
        let id = match rt.host.exts.module_id_by_name.get(&n) {
            Some(&id) => id,
            None => {
                let id = rt.host.exts.intern_module(&names.display(n));
                rt.host.exts.module_id_by_name.insert(n, id);
                id
            }
        };
        compact_order.push((id, private));
    }
    enter_module_resolved(rt, visible, project, missing, compact_order, loads);
}

/// Drop a terminal lane's logged records and cached `RecordEntry`s after writing its artifact
/// (matching what `install_module_entries` frees in non-terminal builds before `memory.end_module`).
pub fn finish_terminal_lane_write<C: Core>(rt: &mut Rt<H<C>>, module: &str) {
    super::drop_records(module);
    forget_record_entries(rt);
}

impl Exts {
    /// Import roots survive module changes. Their saved environments and their native
    /// indices must continue to refer to the same module data.
    fn forget_module_headers(&mut self) {
        self.headers.retain(|&module, _| self.realizations.is_import_root(Name(module)));
        self.imported_constant_map.get_mut().take();
        self.artifacts.owners_revision += 1;
    }
}

pub fn on_zygote_restore<C: Core>(rt: &mut Rt<H<C>>, module: &str, warmed_keyed: bool) {
    rt.host.exts.advance_import_plan(module);
    if !warmed_keyed {
        return;
    }
    rt.host.hs.release_conversions();
    rt.host.exts.epochs.begin_module();
    rt.host.overlays = Default::default();
    rt.host.exts.added_at.retain_modules(|_| false);
    rt.host.exts.preliminary_consts.clear();
    rt.host.exts.diagnostic_env = None;
    rt.host.exts.library_search = None;
    rt.host.exts.module_error = None;
    rt.host.grind_simprocs.clear();
    if super::file_build() { rt.host.exts.realizations.forget_imported(); }
    rt.host.exts.clear_envs();
    if super::file_build() {
        rt.host.exts.forget_module_headers();
    }
    rt.host.exts.module_constant_map = None;
    rt.host.exts.async_cache = Default::default();
    rt.host.exts.imported_states.clear();
    rt.host.exts.clear_decl_entries_cache();
    rt.host.exts.compiler_entries_mod = None;
    rt.host.exts.compiler_entries_cache.clear();
    rt.host.exts.ir_states.clear();
    rt.host.exts.import_states.clear();
    rt.host.exts.server_states.clear();
    rt.host.exts.main_module = None;
    rt.host.exts.order = Default::default();
    rt.host.exts.imported_order = None;
    rt.host.exts.visible_rank_cache = None;
    rt.host.exts.visible = None;
    rt.host.exts.project = Default::default();
    rt.host.exts.project_ext_index = None;
    rt.host.exts.layers_ready = false;
    forget_states(rt);
    rt.host.exts.forget_project_imports();
    rt.host.exts.ordered_entries.clear();
    if let Some(paths) = &mut rt.host.exts.imported_paths { paths.release_unused(); }
    rt.host.exts.forget_terms();
    rt.host.parsing.clear_input_cache();
    if super::file_build() {
        rt.host.hs.collect_lasting();
        rt.host.exts.finish_module();
    }
}

pub fn enter_module<C: Core>(rt: &mut Rt<H<C>>, view: &[(String, bool)], order: &[(String, bool)], loads: impl Fn(Name) -> bool) {
    let (visible, project, missing) = view_modules(rt, view);
    let compact_order: Vec<_> = order.iter().map(|(m, private)| (rt.host.exts.intern_module(m), *private)).collect();
    enter_module_resolved(rt, visible, project, missing, compact_order, loads);
}

/// Select the build modules imported by this view. The last module in `compact_order` is the current one.
/// Sort in import order (ties by module name), independently of the parallel build's completion order.
fn project_imports(mut project: Vec<(ModuleId, bool)>, compact_order: &[(ModuleId, bool)], names: &[std::sync::Arc<str>]) -> Vec<(ModuleId, bool)> {
    if let Some(&(current, _)) = compact_order.last() {
        project.retain(|&(m, _)| m != current);
    }
    if project.len() > 1 {
        let pos: FxHashMap<ModuleId, usize> = compact_order.iter().enumerate().map(|(k, &(id, _))| (id, k)).collect();
        project.sort_by(|&(a, _), &(b, _)| {
            pos.get(&a).copied().unwrap_or(usize::MAX)
                .cmp(&pos.get(&b).copied().unwrap_or(usize::MAX))
                .then_with(|| names[a.0 as usize].cmp(&names[b.0 as usize]))
        });
    }
    project
}

fn enter_module_resolved<C: Core>(
    rt: &mut Rt<H<C>>,
    visible: FxHashMap<usize, bool>,
    project: Vec<(ModuleId, bool)>,
    missing: Option<String>,
    compact_order: Vec<(ModuleId, bool)>,
    loads: impl Fn(Name) -> bool,
) {
    let project = project_imports(project, &compact_order, &rt.host.exts.artifacts.module_names.names);
    // Conversions start empty in each module: Lean terms an earlier module of the process converted would otherwise
    // reach the module's commands without the store work their first conversion counts (ideas/heartbeats.md, rule 6).
    rt.host.hs.release_conversions();
    rt.host.exts.epochs.begin_module();
    // The overlays retain the previous module's environment and its callers'.
    rt.host.overlays = Default::default();
    rt.host.exts.added_at.retain_modules(loads);
    rt.host.exts.preliminary_consts.clear();
    rt.host.exts.diagnostic_env = None;
    rt.host.exts.library_search = None;
    rt.host.exts.module_error = missing;
    rt.host.parsing.clear_input_cache();
    let same_order = *rt.host.exts.order == compact_order;
    // A module's own states start afresh, also after a module with the same view (a sibling with the same imports). A
    // file build's imported realization contexts are the module's, which a sibling does not use.
    if rt.host.exts.visible.as_deref() == Some(&visible) && *rt.host.exts.project == project && same_order {
        forget_states(rt);
        rt.host.exts.forget_terms();
        if super::file_build() {
            rt.host.exts.realizations.forget_imported();
            rt.host.exts.finish_module();
        }
        return;
    }
    if let Some(&(id, _)) = compact_order.last() {
        let module = rt.host.exts.artifacts.module_names.names[id.0 as usize].clone();
        rt.host.exts.advance_import_plan(&module);
    }
    rt.host.grind_simprocs.clear();
    // File builds advance their imported environment after every module. A corpus replay revisits
    // immutable snapshot imports, whose declaration-time contexts and realization results stay shared.
    if super::file_build() { rt.host.exts.realizations.forget_imported(); }
    rt.host.exts.clear_envs();
    if super::file_build() {
        rt.host.exts.forget_module_headers();
    }
    rt.host.exts.module_constant_map = None;
    rt.host.exts.async_cache = Default::default();
    // Frozen realization environments and returned states own their references. Lookup tables for an
    // import view can be rebuilt from its immutable entries when that view is entered again.
    rt.host.exts.imported_states.clear();
    rt.host.exts.clear_decl_entries_cache();
    rt.host.exts.compiler_entries_mod = None;
    rt.host.exts.compiler_entries_cache.clear();
    rt.host.exts.ir_states.clear();
    rt.host.exts.import_states.clear();
    rt.host.exts.server_states.clear();
    rt.host.exts.main_module = compact_order.last().map(|&(m, _)| m);
    rt.host.exts.order = compact_order.into();
    rt.host.exts.imported_order = None;
    rt.host.exts.visible = Some(visible.into());
    rt.host.exts.project = project.into();
    rt.host.exts.project_ext_index = None;
    // The view's import layers are made when its extension states are first asked for (`ensure_import_layers`): a
    // lanes build's zygote installs modules without asking.
    rt.host.exts.layers_ready = false;
    forget_states(rt);
    rt.host.exts.forget_project_imports();
    rt.host.exts.ordered_entries.clear();
    if !rt.host.exts.lane_mode {
        if let Some(paths) = &mut rt.host.exts.imported_paths { paths.release_unused(); }
    }
    rt.host.exts.forget_terms();
    if super::file_build() {
        rt.host.exts.finish_module();
        if !rt.host.exts.lane_mode {
            rt.host.hs.collect_lasting();
        }
    }
}

/// A module view (`Meta::module_view`) as the extension states take it: the images it sees, by index, each with
/// whether it sees the private part; the build's modules it sees; and, outside file builds, the error for a module
/// that is neither.
fn view_modules<C: Core>(rt: &mut Rt<H<C>>, view: &[(String, bool)]) -> (FxHashMap<usize, bool>, Vec<(ModuleId, bool)>, Option<String>) {
    module_indices(rt);
    let mut visible = FxHashMap::default();
    let mut missing = None;
    let mut project = Vec::new();
    for (n, private) in view {
        let Some(&i) = rt.host.exts.module_indices.get(n) else {
            project.push((rt.host.exts.intern_module(n), *private));
            if !super::file_build() && missing.is_none() {
                missing = Some(format!("meta layer: module {n} is not among LEAP_LEAN_IMPORTS's"));
            }
            continue;
        };
        visible.insert(i, *private);
    }
    (visible, project, missing)
}

/// Map each visible dependency image index to its position in the current module's effective import order
/// (`exts.order`), cached by `Shared::ptr_eq` on `exts.order`. Returns `None` when no module order is active.
pub(super) fn visible_image_ranks<C: Core>(rt: &mut Rt<H<C>>) -> Option<&FxHashMap<usize, usize>> {
    if rt.host.exts.order.is_empty() {
        return None;
    }
    let cache_hit = rt
        .host
        .exts
        .visible_rank_cache
        .as_ref()
        .is_some_and(|(cached_order, _)| crate::shared::Shared::ptr_eq(cached_order, &rt.host.exts.order));
    if !cache_hit {
        let mut ranks = FxHashMap::with_capacity_and_hasher(rt.host.exts.order.len(), Default::default());
        for (pos, &(module, _)) in rt.host.exts.order.iter().enumerate() {
            if let Some(img) = rt.host.exts.artifacts.module_names.images[module.0 as usize] {
                ranks.insert(img, pos);
            }
        }
        rt.host.exts.visible_rank_cache = Some((rt.host.exts.order.clone(), ranks));
    }
    rt.host.exts.visible_rank_cache.as_ref().map(|(_, ranks)| ranks)
}

/// Forget the extension states and constant forms computed for the current module.
/// A persistent extension's import fold may read the Lake setup options through its ImportM context.
pub(super) fn forget_import_option_states<C: Core>(rt: &mut Rt<H<C>>) {
    if rt.host.exts.lane_mode {
        rt.host.exts.lane_ignore_zygote_deps = true;
        rt.host.exts.lane_dependency_states.clear();
    } else {
        rt.host.exts.dependency_states.clear();
    }
    rt.host.exts.imported_states.clear();
    forget_states(rt);
}

fn forget_states<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.exts.import_built.clear();
    rt.host.exts.import_states.clear();
    rt.host.exts.clear_decl_entries_cache();
    rt.host.exts.compiler_entries_mod = None;
    rt.host.exts.compiler_entries_cache.clear();
    rt.host.exts.retired.clear();
    rt.host.exts.retired_views.clear();
    rt.host.exts.discarded.clear();
    rt.host.exts.found.clear();
    rt.host.exts.found_imported.clear();
    rt.host.exts.found_imported_public.clear();
    rt.host.exts.carried.clear();
    rt.host.exts.pinned_catch_ups.clear();
    rt.host.exts.scope_log.clear();
    rt.host.exts.scope_seen.clear();
    rt.host.exts.base.clear();
    rt.host.exts.not_regular_init_key = None;
    rt.host.exts.not_regular_init.clear();
    rt.host.exts.initial.clear();
    rt.host.exts.applied.clear();
    // A constant's form (a hidden body is an axiom's) depends on the module.
    rt.host.exts.consts.clear();
    rt.host.exts.public_axioms.clear();
}

/// Whether the current module may have any `Lean.versoModuleDocExt` entries in its environment state.
/// Since `versoModuleDocExt` ignores imports (`addImportedFn := fun _ => {}`), it is guaranteed empty
/// unless modified in the current module (or inside a forwarded Lean command's state).
pub(in crate::elab) fn may_have_verso_module_docs<C: Core>(rt: &mut Rt<H<C>>) -> R<bool> {
    if rt.host.exts.forwarded_exts.is_some() {
        return Ok(true);
    }
    let carried: Vec<usize> = rt.host.exts.carried.iter().copied().collect();
    for idx in carried {
        if persistent_ext_name(rt, idx)?.as_deref() == Some("_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt") {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Carry the changed states of extensions `idxs` into the enclosing Lean command or the module.
pub fn carry<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, idxs: &[usize]) -> R<()> {
    if idxs.is_empty() { return Ok(()); }
    let v = exts_version(env.exts())?;
    sync_version(rt, v)?;
    if let Some(exts) = &rt.host.exts.forwarded_exts {
        // The enclosing Lean command selects which environment it keeps. Publishing to the
        // module here would let its saved environments read this branch through the base.
        let from = exts_version(exts.ref_handle())?;
        sync_version(rt, from)?;
        let mut states = realize::version_states(rt, from);
        for i in idxs {
            states.insert(*i, rt.host.exts.versions[v - 1][i].clone());
        }
        let scope = realize::extension_scope(rt, from);
        rt.host.exts.forwarded_exts = Some(State::from(rt.host.exts.push_version(states, scope)));
        rt.host.exts.clear_envs();
        return Ok(());
    }
    for &i in idxs {
        let s = rt.host.exts.versions[v - 1][&i].clone();
        install_state(rt, i, s, "carry")?;
        // The carried state has already taken the journal through this version's mark.
        let through = rt.host.exts.version_records[v - 1].of(i);
        if let Some((_, taken)) = rt.host.exts.applied.get_mut(&i) {
            *taken = through;
        }
        rt.host.exts.carried.insert(i);
    }
    Ok(())
}

/// A scope change of the current module, for every scoped extension of its environment, as Lean's `pushScope`
/// (`section`, `namespace`), `popScope` (`end`), `activateScoped ns` (`namespace`, `open`) and `setDelimitsLocal depth`
/// (`in`) make it: each extension's state takes it when it is next read ([`scope_catch_up`]).
pub fn scope_op<C: Core>(rt: &mut Rt<H<C>>, op: ScopeOp) {
    rt.host.exts.scope_log.push(op);
}

/// The module state `s` of extension `i` with the scope changes it has not had applied, through Lean's own
/// operations on scoped extensions (an extension of another kind takes none), as the module's state from now on.
fn scope_catch_up<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: State) -> R<State> {
    let n = rt.host.exts.scope_log.len();
    let seen = rt.host.exts.scope_seen.get(&i).copied().unwrap_or(0);
    if seen == n {
        return Ok(s);
    }
    let pending = pending_scope_ops(&rt.host.exts.scope_log[seen..]);
    rt.host.exts.scope_seen.insert(i, n);
    if pending.is_empty() {
        return Ok(s);
    }
    let Some(ext_state) = scoped_ext(rt, i)? else { return Ok(s) };
    let ext = ext_state.ref_handle().downcast::<lean::ScopedEnvExtension<Any, Any, Any>>().map_err(Trap)?.to_owned();
    let mut ops = Vec::with_capacity(pending.len());
    for op in pending {
        let (code, ns, depth) = match op {
            ScopeOp::Push => (0, Name::ANON, 0),
            ScopeOp::Pop => (1, Name::ANON, 0),
            ScopeOp::Activate(ns) => (2, ns, 0),
            ScopeOp::DelimitsLocal(depth) => (3, Name::ANON, depth),
        };
        let ns = super::syntax::lean_name_owned(&mut rt.host, ns);
        let nat = Obj::<lean_rt::view::Nat>::small;
        ops.push(Obj::pair(nat(code), Obj::pair(ns, nat(depth))));
    }
    let ops = Obj::<lean_rt::view::Array<_>>::array_of(ops.into_iter());
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let env1 = lean_rt::calls::scope_ops(rt, env_root.into_obj(), ext, ops.borrow())?;
    let v = exts_version(Env::of(env1.borrow()).map(|e| e.exts())?)?;
    if v == 0 || v & realize::FROZEN != 0 {
        return Ok(s);
    }
    let Some(s) = rt.host.exts.versions[v - 1].get(&i).cloned() else {
        return Ok(s);
    };
    install_state(rt, i, s, "scope")
}

/// An extension only needs a scope it observed or one still open. In a suffix it has not read,
/// a push and its matching pop cancel unless a delimiter change inside reached an enclosing scope.
fn pending_scope_ops(ops: &[ScopeOp]) -> smallvec::SmallVec<[ScopeOp; 8]> {
    let mut needed = smallvec::SmallVec::new();
    let mut opened = smallvec::SmallVec::<[Option<usize>; 8]>::new();
    for &op in ops {
        match op {
            ScopeOp::Push => opened.push(Some(needed.len())),
            ScopeOp::Pop => {
                if let Some(Some(start)) = opened.pop() {
                    needed.truncate(start);
                    continue;
                }
            }
            ScopeOp::DelimitsLocal(depth) => {
                // Every affected scope above the deepest one encloses only part of this change.
                for start in opened.iter_mut().rev().take(depth.saturating_sub(1)) {
                    *start = None;
                }
            }
            ScopeOp::Activate(_) => {}
        }
        needed.push(op);
    }
    needed
}

/// A scope change of [`scope_op`].
#[derive(Clone, Copy)]
pub enum ScopeOp {
    Push,
    Pop,
    Activate(Name),
    DelimitsLocal(usize),
}

/// The current module's non-empty hot entries at each olean level, its optional cold compiler/LSP
/// entries (`Section::ColdEntries`) with sorted cold extension names, and separately its IR entries
/// (`(entries_root, cold_root, cold_exts, ir_root)`).
/// A module outside the module system has one olean level (the private one), with `Lean.IR.declMapExt`
/// separated into `Section::Ir`.
/// `consts` are the module's constants, in the environment's order.
pub(super) fn module_export<C: Core>(rt: &mut Rt<H<C>>, is_module: bool, consts: &[Name], order: &super::ExportOrder) -> R<(O, Option<O>, Vec<String>, O)> {
    let module = rt.elab().module;
    let env_root = environment(rt, module)?;
    let env = env_root.ref_handle();
    let r = lean_rt::calls::pexts_ref(rt)?;
    let pexts = r.borrow().get_owned();
    let extra_uses = super::extra_mod_uses_name(rt)?;
    let mut levels: [Vec<(String, Obj)>; 3] = Default::default();
    let mut cold_levels: [Vec<(String, Obj)>; 3] = Default::default();
    let mut legacy_ir: Vec<(String, Obj)> = Vec::new();
    let current = rt.elab().m.st_ref().names.display(module).to_string();
    // Decode the original journal entries with their Lean payloads.
    let mut by_extension: FxHashMap<String, Vec<State>> = FxHashMap::default();
    let use_order = &order.uses;
    for rec in order.ordered(super::records_of(&current, 0), |entry| entry.id as usize) {
        let entries = record_entries(rt, env, &rec)?;
        let entries = entries.ref_handle();
        for j in 0..entries.array_size() {
            let pair = entries.array_get(j);
            let name = name_text(pair.field(0));
            by_extension.entry(name).or_default().push(State::of(pair.field(1)));
        }
    }
    let exts_ver = {
        let exts = Env::of(env).map(|e| e.exts())?;
        if !lean_states(exts) { Some(exts_version(exts)?) } else { None }
    };
    let empty_entries = Obj::<lean_rt::view::Array<Any>>::array_of(std::iter::empty());
    let exporter = summary_exporter(rt);
    for p in pexts.borrow().iter() {
        let ext = p.to_env_extension().erase();
        let i = ext_idx(ext);
        let ext_name = p.name().erase();
        let name: std::rc::Rc<str> = match persistent_ext_name(rt, i)? {
            Some(n) => n,
            None => std::rc::Rc::from(name_text(ext_name)),
        };
        let name_str: &str = &name;
        let carried = rt.host.exts.carried.contains(&i);
        // ScopedEnvExtension.exportEntriesFn visits only StateStack.newEntries. Importing
        // an extension and activating namespaces never populate this list.
        if !carried && !by_extension.contains_key(name_str) && scoped_descr(rt, i)?.is_some() {
            continue;
        }
        // The entries exported at each level: an array each, owned.
        let mut parts: [Obj; 3] = if name_str == EXPORTED_AXIOMS {
            let es = exported_axioms(rt, module, consts, is_module)?;
            [es.clone(), es.clone(), es]
        } else if extra_uses != name_str && decoded(rt, name_str)? {
            let Some(entries) = by_extension.get(name_str) else {
                continue;
            };
            let entries = Obj::<lean_rt::view::Array<Any>>::array_of(entries.iter().map(|s| s.ref_handle().to_owned()));
            let ext = p.to_owned();
            let out = lean_rt::calls::records_export_unsafe(rt, env.to_owned(), ext, entries.borrow(), Erased)?;
            let out = super::io_value(rt, out, "a module's export of its records' entries")?;
            let out = out.borrow();
            [out.field(0).to_owned(), out.field(1).to_owned(), out.field(2).to_owned()]
        } else if let Some(main_p) = summarized_extension(exporter, p.export_entries_fn()) {
            // The companion's own state is Unit. Its export depends on the main extension.
            let main_ext = main_p.field(0);
            let main_i = ext_idx(main_ext);
            let main_name = persistent_ext_name(rt, main_i)?.expect("main extension registered before its summary");
            let main_name = main_name.as_ref();
            let summary_ext = p.to_owned();
            let out = if extra_uses != main_name && decoded(rt, main_name)? {
                let Some(entries) = by_extension.get(main_name).filter(|es| !es.is_empty()) else {
                    continue;
                };
                let ctx = Obj::ctor(0, [env.to_owned(), Obj::scalar(0)], 0);
                let init = rt.apply_obj(main_p.field(2).to_owned(), [empty_entries.clone().erase(), ctx, Obj::scalar(0)])?;
                let mut main_state = est_value_obj(rt, init, "summary companion initial state")?;
                let add_entry = main_p.field(3).to_owned();
                for e in entries {
                    main_state = rt.apply_obj(add_entry.clone(), [main_state, e.ref_handle().to_owned()])?;
                }
                let ps = Obj::ctor(0, [empty_entries.clone().erase(), main_state], 0);
                let checked = Env::of(env)?;
                if lean_states(checked.exts()) {
                    lean_rt::calls::export_entries_unsafe(rt, env.to_owned(), summary_ext)?
                } else {
                    let new_exts = set_owned_version(rt, checked.exts().to_owned(), main_ext, ps)?;
                    let env_with_main = if checked.full() {
                        let base = checked.get().field(0);
                        let kernel = replace_field(base.field(0), 3, new_exts);
                        replace_field(checked.get(), 0, replace_field(base, 0, kernel))
                    } else {
                        replace_field(checked.kernel(), 3, new_exts)
                    };
                    lean_rt::calls::export_entries_unsafe(rt, env_with_main, summary_ext)?
                }
            } else {
                let main_carried = rt.host.exts.carried.contains(&main_i);
                let main_unmodified = !main_carried
                    && !by_extension.contains_key(main_name)
                    && exts_ver.is_some_and(|v| !may_have_modified_ext_state(rt, main_ext, v).unwrap_or(true));
                if main_unmodified {
                    continue;
                }
                lean_rt::calls::export_entries_unsafe(rt, env.to_owned(), summary_ext)?
            };
            let out = out.borrow();
            [out.field(0).to_owned(), out.field(1).to_owned(), out.field(2).to_owned()]
        } else {
            let unmodified = !carried
                && !by_extension.contains_key(name_str)
                && exts_ver.is_some_and(|v| !may_have_modified_ext_state(rt, ext, v).unwrap_or(true));
            if unmodified && rt.host.exts.unmodified_export_empty.contains(&i) {
                continue;
            }
            let ext = p.to_owned();
            if unmodified {
                // Probe O(1) export from empty imported entries (never forces `build_state` over all imports).
                let out = lean_rt::calls::records_export_unsafe(rt, env.to_owned(), ext, empty_entries.borrow(), Erased)?;
                let out = super::io_value(rt, out, "a module's unmodified export")?;
                let out = out.borrow();
                let parts = [out.field(0).to_owned(), out.field(1).to_owned(), out.field(2).to_owned()];
                if parts.iter().all(|es| es.borrow().array_size() == 0) {
                    rt.host.exts.unmodified_export_empty.insert(i);
                    continue;
                }
                parts
            } else if !is_module
                && let Some(v) = exts_ver
                && let Some(es) = fast_compiler_export(rt, env, ext.borrow().erase(), v, name_str)?
            {
                [es.clone(), es.clone(), es]
            } else {
                // Modified extension: export from its current module state.
                let out = lean_rt::calls::export_entries_unsafe(rt, env.to_owned(), ext)?;
                let out = out.borrow();
                [out.field(0).to_owned(), out.field(1).to_owned(), out.field(2).to_owned()]
            }
        };
        // ExtraModUses exports its private entries in insertion order.
        // Match the source order used for the native module records.
        if extra_uses == name_str && !use_order.is_empty() {
            let entries = parts[2].borrow();
            assert_eq!(entries.array_size(), use_order.len());
            parts[2] = Obj::<lean_rt::view::Array<Any>>::array_of(
                use_order.iter().map(|&i| entries.array_get(i).to_owned()),
            ).erase();
        }
        if !is_module && name_str == "Lean.IR.declMapExt" {
            let [_, _, ir] = parts;
            if ir.borrow().array_size() > 0 {
                legacy_ir.push((name_str.to_owned(), Obj::ctor(0, [ext_name.to_owned(), ir], 0)));
            }
            continue;
        }
        let dst = if is_cold_entry_ext(name_str) { &mut cold_levels } else { &mut levels };
        for (level, es) in dst.iter_mut().zip(parts) {
            if es.borrow().array_size() > 0 {
                level.push((name_str.to_owned(), Obj::ctor(0, [ext_name.to_owned(), es], 0)));
            }
        }
    }
    // By extension name: the registry's order is the process's, which in a lane is the history of the zygote it forked
    // from (the modules it installed before), so that a module's entries would depend on the build it is part of.
    // Importers find an extension's entries by its name.
    let sorted = |mut l: Vec<(String, Obj)>| {
        l.sort_by(|a, b| a.0.cmp(&b.0));
        Obj::<lean_rt::view::Array<Any>>::array_of(l.into_iter().map(|(_, pair)| pair)).erase()
    };
    let build_parts = |lvls: [Vec<(String, Obj)>; 3]| {
        let [exported, server, private] = lvls.map(sorted);
        let (exported, server) = if is_module { (exported, server) } else { (private.clone(), private.clone()) };
        Obj::ctor(0, [exported, server, private], 0).into_raw()
    };
    let entries_root = build_parts(levels);
    let mut cold_exts: Vec<String> = cold_levels.iter().flatten().map(|(n, _)| n.clone()).collect();
    cold_exts.sort_unstable();
    cold_exts.dedup();
    let cold_root = (!cold_exts.is_empty()).then(|| build_parts(cold_levels));
    // Lean.writeModule writes mkIRData only for a module-system file. For a legacy file, `Lean.IR.declMapExt`
    // is split into `Section::Ir` while the remaining private entries stay in `Section::Entries`/`Section::ColdEntries`.
    let ir = if is_module {
        lean_rt::calls::export_ir_entries(rt, env_root.clone().into_obj())?.erase().into_raw()
    } else {
        sorted(legacy_ir).into_raw()
    };
    Ok((entries_root, cold_root, cold_exts, ir))
}

/// Lean's (private) extension of the axioms each declaration depends on, which importers' `collectAxioms` reads for
/// imported declarations instead of their bodies.
const EXPORTED_AXIOMS: &str = "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt";

/// The entries `exportedAxiomsExt` exports for the current module (the same at every level), which
/// its `exportEntriesFnEx` computes from the environment: each of the module's constants in the exported view with
/// the axioms it depends on, `CollectAxioms.collect` over the private view, an imported declaration's taken from the
/// entries its module exported. The walk runs on the engine's terms, over the constants in the order of Lean's
/// `foldStage2` of the module's constants (`stage_two_order`): a constant the walk reaches again while its own walk
/// runs contributes none and keeps what it collected without it (a structure reached first from its constructor has
/// no axioms of its fields), so the entries depend on that order.
/// Native fast-path export for Lean core compiler extensions outside the module system (`!is_module`),
/// avoiding interpreted Lean `PHashMap.foldl` / `Array.qsort` and discarded `exported` filtering.
fn fast_compiler_export<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    ext: Ref<'_>,
    exts_ver: usize,
    name: &str,
) -> R<Option<Obj>> {
    enum Mode { IrList, LcnfDeclMap, LcnfSigMap }
    let mode = match name {
        "Lean.IR.declMapExt" => Mode::IrList,
        "Lean.Compiler.LCNF.baseExt" | "Lean.Compiler.LCNF.monoExt" => Mode::LcnfDeclMap,
        "Lean.Compiler.LCNF.impureSigExt" => Mode::LcnfSigMap,
        _ => return Ok(None),
    };
    let checked_env = Env::of(env)?;
    let env_ext = ext.field(0);
    let async_mode = env_ext.field(2);
    // `exportEntriesUnsafe` maps `.async _` -> `.sync`; `.mainOnly` (scalar 0) reads checked states.
    let v = if async_mode.is_scalar() && async_mode.unbox() == 0 {
        let ce = checked_exts(rt, env)?;
        if lean_states(ce.borrow()) {
            return Ok(None);
        }
        exts_version(ce.borrow())?
    } else {
        exts_ver
    };
    let st = env_state(rt, env_ext, v, checked_env)?;
    let payload = st.ref_handle().field(1);
    let mut items: Vec<Obj> = Vec::new();
    match mode {
        Mode::IrList => {
            let mut list = payload.field(0);
            while !list.is_scalar() {
                items.push(list.field(0).to_owned());
                list = list.field(1);
            }
            items.sort_by(|a, b| lean_rt::name::name_quick_cmp(a.borrow().field(0), b.borrow().field(0)));
        }
        Mode::LcnfDeclMap => {
            collect_phashmap_values(payload, &mut items);
            items.sort_unstable_by(|a, b| {
                lean_rt::name::name_quick_cmp(a.borrow().field(0).field(0), b.borrow().field(0).field(0))
            });
        }
        Mode::LcnfSigMap => {
            collect_phashmap_values(payload, &mut items);
            items.sort_unstable_by(|a, b| lean_rt::name::name_quick_cmp(a.borrow().field(0), b.borrow().field(0)));
        }
    }
    Ok(Some(Obj::array(items.into_iter())))
}

/// Collect all values stored in a Lean `PersistentHashMap` (`PHashMap`) into `out`.
fn collect_phashmap_values(root: Ref<'_>, out: &mut Vec<Obj>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if node.is_scalar() {
            continue;
        }
        match node.tag() {
            0 => {
                // `Node.entries (es : Array (Entry α β (Node α β)))`
                let es = node.field(0);
                let n = es.array_size();
                for j in 0..n {
                    let e = es.array_get(j);
                    if e.is_scalar() {
                        continue; // `Entry.null`
                    }
                    match e.tag() {
                        0 => out.push(e.field(1).to_owned()), // `Entry.entry k v`
                        1 => stack.push(e.field(0)),          // `Entry.ref child`
                        _ => {}
                    }
                }
            }
            1 => {
                // `Node.collision (ks : Array α) (vs : Array β)`
                let vs = node.field(1);
                let n = vs.array_size();
                for j in 0..n {
                    out.push(vs.array_get(j).to_owned());
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Default)]
struct AxSet {
    bits: u64,
    extra: Option<Box<[Name]>>,
}

impl AxSet {
    #[inline]
    fn empty() -> Self {
        Self { bits: 0, extra: None }
    }

    #[inline]
    fn union_with(&mut self, other: &AxSet) {
        self.bits |= other.bits;
        if let Some(ex) = &other.extra {
            self.insert_extra_slice(ex);
        }
    }

    #[cold]
    fn insert_extra_slice(&mut self, ex: &[Name]) {
        let mut v: Vec<Name> = self.extra.take().map_or_else(Vec::new, |b| b.into_vec());
        for &n in ex {
            if !v.contains(&n) {
                v.push(n);
            }
        }
        self.extra = Some(v.into_boxed_slice());
    }
}

#[derive(Default)]
struct AxiomInterner {
    names: Vec<Name>,
    idx: FxHashMap<Name, u32>,
    lean_objs: Vec<Obj<lean::Name>>,
    arr_cache: FxHashMap<u64, Obj>,
}

impl AxiomInterner {
    #[inline]
    fn insert_into(&mut self, set: &mut AxSet, n: Name) {
        if let Some(&id) = self.idx.get(&n) {
            if id < 64 {
                set.bits |= 1u64 << id;
            } else {
                set.insert_extra_slice(&[n]);
            }
            return;
        }
        let id = self.names.len() as u32;
        self.names.push(n);
        self.idx.insert(n, id);
        if id < 64 {
            set.bits |= 1u64 << id;
        } else {
            set.insert_extra_slice(&[n]);
        }
    }

    fn to_lean_array<C: Core>(&mut self, host: &mut H<C>, set: &AxSet) -> Obj {
        if set.extra.is_none()
            && let Some(cached) = self.arr_cache.get(&set.bits)
        {
            return cached.clone();
        }
        while self.lean_objs.len() < self.names.len() {
            let n = self.names[self.lean_objs.len()];
            self.lean_objs.push(super::syntax::lean_name_owned(host, n));
        }
        let mut ax_objs: Vec<Obj<lean::Name>> = Vec::with_capacity(set.bits.count_ones() as usize + set.extra.as_ref().map_or(0, |e| e.len()));
        let mut m = set.bits;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            ax_objs.push(self.lean_objs[i].clone());
        }
        if let Some(ex) = &set.extra {
            for &n in ex.iter() {
                ax_objs.push(super::syntax::lean_name_owned(host, n));
            }
        }
        ax_objs.sort_unstable_by(|a, b| lean_rt::name::cmp(a.borrow(), b.borrow()));
        let arr = Obj::array_of(ax_objs.into_iter()).erase();
        if set.extra.is_none() {
            self.arr_cache.insert(set.bits, arr.clone());
        }
        arr
    }
}

struct AxFrame {
    e: crate::expr::Expr,
    ax: AxSet,
    pure: bool,
    child_count: u8,
    done_children: u8,
    children: [crate::expr::Expr; 3],
}

struct AxiomCtx<'a> {
    module: Name,
    ax_table: &'a ImageEntryTable,
    ax_ext_id: Option<u16>,
    mod_arrs: FxHashMap<usize, Option<Ref<'static>>>,
    memo: FxHashMap<Name, AxSet>,
    in_progress: FxHashSet<Name>,
    /// Compact `u64` axiom bitmask cache for pure compound `Expr` nodes (when <= 64 distinct axioms).
    expr_done: FxHashMap<crate::expr::Expr, u64>,
    /// Reusable per-root scratch buffers to avoid per-constant heap allocations.
    local_seen: FxHashSet<crate::expr::Expr>,
    stack: Vec<AxFrame>,
    interner: AxiomInterner,
}

fn exported_axioms<C: Core>(rt: &mut Rt<H<C>>, module: Name, consts: &[Name], is_module: bool) -> R<Obj> {
    let ax_ext_id = rt.host.exts.artifacts.ext_names.get(EXPORTED_AXIOMS);
    let ax_table = image_entry_table(rt, EXPORTED_AXIOMS)?;
    let mut ctx = AxiomCtx {
        module,
        ax_table: &ax_table,
        ax_ext_id,
        mod_arrs: FxHashMap::default(),
        memo: FxHashMap::default(),
        in_progress: FxHashSet::default(),
        expr_done: FxHashMap::default(),
        local_seen: FxHashSet::default(),
        stack: Vec::with_capacity(64),
        interner: AxiomInterner::default(),
    };
    let mut pairs: Vec<(Obj<lean::Name>, Obj)> = Vec::with_capacity(consts.len());
    let hashes: Vec<u64> = {
        let names = &rt.elab().m.st_ref().names;
        consts.iter().map(|&c| names.lean_hash(c)).collect()
    };
    for c in stage_two_order(&hashes).into_iter().map(|i| consts[i]) {
        if is_module && !rt.elab().m.contains_public(c) {
            continue;
        }
        let (axs, _) = axioms_of(rt, &mut ctx, c)?;
        let axs_arr = ctx.interner.to_lean_array(&mut rt.host, &axs);
        let n = super::syntax::lean_name_owned(&mut rt.host, c);
        pairs.push((n, axs_arr));
    }
    pairs.sort_unstable_by(|a, b| lean_rt::name::name_quick_cmp(a.0.borrow().erase(), b.0.borrow().erase()));
    Ok(Obj::array(pairs.into_iter().map(|(n, axs)| Obj::ctor(0, [n.erase(), axs], 0))))
}

/// Walk `root` in left-to-right DFS order (matching `Expr.getUsedConstants` + `CollectAxioms.collect`),
/// memoizing pure compound sub-expressions (whose traversal did not hit any `in_progress` constant) in `ctx.expr_done`.
fn collect_expr_axioms<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut AxiomCtx<'_>,
    root: crate::expr::Expr,
    acc: &mut AxSet,
) -> R<bool> {
    use crate::expr::E;
    if let Some(&bits) = ctx.expr_done.get(&root) {
        acc.bits |= bits;
        return Ok(true);
    }
    let mut local_seen = std::mem::take(&mut ctx.local_seen);
    local_seen.clear();
    let mut stack = std::mem::take(&mut ctx.stack);
    stack.clear();
    let mut cur = Some(root);
    let mut root_pure = true;

    let res: R<bool> = loop {
        if let Some(e) = cur.take() {
            let (e_ax, e_pure) = match rt.elab().m.st_ref().get(e) {
                E::BVar(_) | E::Sort(_) | E::FVar(_) | E::MVar(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                    (AxSet::empty(), true)
                }
                E::Const(n, _) => match axioms_of(rt, ctx, n) {
                    Ok(r) => r,
                    Err(err) => break Err(err),
                },
                node => {
                    if let Some(&bits) = ctx.expr_done.get(&e) {
                        (AxSet { bits, extra: None }, true)
                    } else if !local_seen.insert(e) {
                        (AxSet::empty(), false)
                    } else {
                        match node {
                            E::App(f, a) => {
                                stack.push(AxFrame { e, ax: AxSet::empty(), pure: true, child_count: 2, done_children: 0, children: [f, a, f] });
                                cur = Some(f);
                                continue;
                            }
                            E::Lam(_, _, d, b) | E::Pi(_, _, d, b) => {
                                stack.push(AxFrame { e, ax: AxSet::empty(), pure: true, child_count: 2, done_children: 0, children: [d, b, d] });
                                cur = Some(d);
                                continue;
                            }
                            E::Let(_, t, v, b, _) => {
                                stack.push(AxFrame { e, ax: AxSet::empty(), pure: true, child_count: 3, done_children: 0, children: [t, v, b] });
                                cur = Some(t);
                                continue;
                            }
                            E::Proj(s, _, x) => {
                                let (ax, p) = match axioms_of(rt, ctx, s) {
                                    Ok(r) => r,
                                    Err(err) => break Err(err),
                                };
                                stack.push(AxFrame { e, ax, pure: p, child_count: 1, done_children: 0, children: [x, x, x] });
                                cur = Some(x);
                                continue;
                            }
                            E::MData(_, x) => {
                                stack.push(AxFrame { e, ax: AxSet::empty(), pure: true, child_count: 1, done_children: 0, children: [x, x, x] });
                                cur = Some(x);
                                continue;
                            }
                            _ => unreachable!(),
                        }
                    }
                }
            };
            let mut res_ax = e_ax;
            let mut res_pure = e_pure;
            loop {
                let Some(top) = stack.last_mut() else {
                    acc.union_with(&res_ax);
                    root_pure &= res_pure;
                    break;
                };
                top.ax.union_with(&res_ax);
                top.pure &= res_pure;
                top.done_children += 1;
                if top.done_children < top.child_count {
                    cur = Some(top.children[top.done_children as usize]);
                    break;
                }
                let finished = stack.pop().unwrap();
                if finished.pure && finished.ax.extra.is_none() {
                    ctx.expr_done.insert(finished.e, finished.ax.bits);
                }
                res_ax = finished.ax;
                res_pure = finished.pure;
            }
            if cur.is_none() {
                break Ok(root_pure);
            }
        }
    };
    ctx.local_seen = local_seen;
    ctx.stack = stack;
    res
}

/// The order in which Lean's `PersistentHashMap.foldl` visits keys of hashes `hashes` inserted in their order: its
/// trie's slots by the hashes' successive 5-bit digits, a slot of two or three keys a collision node of them in their
/// insertion order (one of a fourth key split into a node of slots, below depth 7).
fn stage_two_order(hashes: &[u64]) -> Vec<usize> {
    const BITS: usize = 5;
    const MAX_DEPTH: usize = 7;
    const MAX_COLLISIONS: usize = 4;
    enum Node { Entries(Vec<Slot>), Collision(Vec<usize>) }
    enum Slot { Null, Entry(usize), Ref(Box<Node>) }
    fn entries() -> Node { Node::Entries((0..1 << BITS).map(|_| Slot::Null).collect()) }
    fn insert(node: &mut Node, h: u64, depth: usize, k: usize, hashes: &[u64]) {
        match node {
            Node::Collision(keys) => {
                keys.push(k);
                if depth < MAX_DEPTH && keys.len() >= MAX_COLLISIONS {
                    let keys = std::mem::take(keys);
                    *node = entries();
                    for k in keys {
                        insert(node, hashes[k] >> (BITS * (depth - 1)), depth, k, hashes);
                    }
                }
            }
            Node::Entries(slots) => {
                let slot = &mut slots[(h & ((1 << BITS) - 1)) as usize];
                match slot {
                    Slot::Null => *slot = Slot::Entry(k),
                    Slot::Ref(n) => insert(n, h >> BITS, depth + 1, k, hashes),
                    &mut Slot::Entry(k0) => *slot = Slot::Ref(Box::new(Node::Collision(vec![k0, k]))),
                }
            }
        }
    }
    fn fold(node: &Node, out: &mut Vec<usize>) {
        match node {
            Node::Collision(keys) => out.extend(keys),
            Node::Entries(slots) => for slot in slots {
                match slot {
                    Slot::Null => {}
                    &Slot::Entry(k) => out.push(k),
                    Slot::Ref(n) => fold(n, out),
                }
            },
        }
    }
    let mut root = entries();
    for (k, &h) in hashes.iter().enumerate() {
        insert(&mut root, h, 1, k, hashes);
    }
    let mut out = Vec::with_capacity(hashes.len());
    fold(&root, &mut out);
    out
}

/// Lean's `ExportedAxiomsState.find?` uses the first import holding the declaration, as
/// `getModuleIdxFor?` does. A theorem realized independently in several modules can have a
/// first installation outside the current imports. Its public constant alone looks like an axiom.
fn imported_module_axioms_array<C: Core>(
    rt: &mut Rt<H<C>>,
    ctx: &mut AxiomCtx<'_>,
    c: Name,
) -> R<Option<Ref<'static>>> {
    let imports = match rt.host.exts.headers.get(&ctx.module.0) {
        Some(imports) => imports,
        None => {
            if rt.host.elab_ref().m.module_of(c).is_none() {
                return Ok(None);
            }
            imported(rt, ctx.module)?;
            &rt.host.exts.headers[&ctx.module.0]
        }
    };
    let Some(Some(pos)) = rt.host.elab_ref().m.module_holder_pos(c, ctx.module, &imports.by_native_module) else {
        return Ok(None);
    };
    if let Some(&cached) = ctx.mod_arrs.get(&pos) {
        return Ok(cached);
    }
    let (src, level) = imports.srcs[pos];
    let found = match level.map(|lvl| (src, lvl == OLeanLevel::Private)) {
        Some((Src::Image(i), private)) => ctx.ax_table.get(i as usize, private).map(Persistent::get),
        Some((Src::Build(_, id), private)) => {
            let es = module_entries_fast(rt, id, private, EXPORTED_AXIOMS, false, &mut ctx.ax_ext_id);
            (es.array_size() > 0).then_some(es)
        }
        None => None,
    };
    ctx.mod_arrs.insert(pos, found);
    Ok(found)
}

/// The axioms constant `c` depends on (`CollectAxioms.collect`): an imported declaration's from its module's
/// `exportedAxiomsExt` entries when they have it, else those of the constants its type and value (an inductive
/// type's: its constructors) use, and `c` itself when it is an axiom. A constant reached again while its own walk
/// runs contributes none, as in Lean.
fn axioms_of<C: Core>(rt: &mut Rt<H<C>>, ctx: &mut AxiomCtx<'_>, c: Name) -> R<(AxSet, bool)> {
    if ctx.in_progress.contains(&c) {
        return Ok((AxSet::empty(), false));
    }
    if let Some(axs) = ctx.memo.get(&c) {
        return Ok((axs.clone(), true));
    }
    if let Some(arr_ref) = imported_module_axioms_array(rt, ctx, c)? {
        let target = super::syntax::lean_name_owned(&mut rt.host, c);
        let target_ref = target.borrow().erase();
        let mut lo = 0usize;
        let mut hi = arr_ref.array_size();
        let mut found_axs: Option<Ref<'static>> = None;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let pair = arr_ref.array_get(mid);
            match lean_rt::name::name_quick_cmp(pair.field(0), target_ref) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    found_axs = Some(pair.field(1));
                    break;
                }
            }
        }
        if let Some(axs_ref) = found_axs {
            let mut set = AxSet::empty();
            for i in 0..axs_ref.array_size() {
                let n = super::syntax::native_name_ref(&mut rt.host, axs_ref.array_get(i));
                ctx.interner.insert_into(&mut set, n);
            }
            ctx.memo.insert(c, set.clone());
            return Ok((set, true));
        }
    }
    ctx.in_progress.insert(c);
    super::proof_worker::Owners::demand(rt, c, false)?;
    let (axiom, roots, ctors) = {
        let m = &rt.elab().m;
        match m.find(c) {
            None => (false, [None, None], Vec::new()),
            Some(k) => match &k.kind {
                Kind::Axiom => (true, [Some(k.ty), None], Vec::new()),
                Kind::Def { value, .. } | Kind::Opaque { value, .. } => (false, [Some(k.ty), Some(*value)], Vec::new()),
                Kind::Thm { value, .. } => (false, [Some(k.ty), m.env().thm_value(m.st_ref(), value)], Vec::new()),
                Kind::Quot(_) => (false, [None, None], Vec::new()),
                Kind::Ctor { .. } | Kind::Rec { .. } => (false, [Some(k.ty), None], Vec::new()),
                Kind::Induct { ctors, .. } => (false, [Some(k.ty), None], ctors.to_vec()),
            },
        }
    };
    let mut acc = AxSet::empty();
    if axiom {
        ctx.interner.insert_into(&mut acc, c);
    }
    let mut pure = true;
    // Lean's `collectExpr` of each root in turn, then of the constructors.
    for root in roots.into_iter().flatten() {
        pure &= collect_expr_axioms(rt, ctx, root, &mut acc)?;
    }
    for n in ctors {
        let (ax, p) = axioms_of(rt, ctx, n)?;
        acc.union_with(&ax);
        pure &= p;
    }
    ctx.in_progress.remove(&c);
    ctx.memo.insert(c, acc.clone());
    Ok((acc, pure))
}

/// The IR declaration named `n` in a mapped module's `Lean.IR.declMapExt` array, caching the result on hit. The array
/// is sorted by `Name.quickLt`, as Lean's `findEnvDecl` searches it: the first declaration of the name, by binary search.
fn find_ir_decl_in_module<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, n: Ref<'_>) -> Option<Ref<'static>> {
    let ext_id = rt.host.exts.artifacts.ext_names.get("Lean.IR.declMapExt")?;
    let decls = rt.host.exts.artifacts.module_ir_entries.get(&id).and_then(|part| lookup_entry_part(part, ext_id))?;
    let d = lookup_ir_decl(decls, n)?;
    rt.host.exts.cache_ir_decl(d);
    Some(d)
}

/// Search a module's sorted `declMapExt` entries without retaining any references to the image.
pub(super) fn lookup_ir_decl<'a>(decls: Ref<'a>, n: Ref<'_>) -> Option<Ref<'a>> {
    let (mut lo, mut hi) = (0, decls.array_size());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if lean_rt::name::name_quick_cmp(decls.array_get(mid).field(0), n) == std::cmp::Ordering::Less {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let d = (lo < decls.array_size()).then(|| decls.array_get(lo))?;
    if NameRef::from_any(d.field(0)) != NameRef::from_any(n) {
        return None;
    }
    Some(d)
}

/// The defining module's own compiled functions, including private helpers and their bodies.
pub(super) fn module_functions<C: Core>(rt: &mut Rt<H<C>>, definer: Name) -> Option<Ref<'static>> {
    let text = rt.elab().m.st_ref().names.display(definer).to_string();
    let ext = "Lean.IR.declMapExt";
    if let Some(&i) = module_indices(rt).get(&text) {
        return Images::ir_decls(&rt.host.im.modules()[i]).map(|ds| ds.erase());
    }
    module_ir_entries(rt, &text, ext)
}

/// The two views of a provider a downstream compiler can see, even if the current
/// importer only sees its exported entries. Map only this module's parts.
pub(super) fn provider_entries<C: Core>(rt: &mut Rt<H<C>>, definer: Name, ext: &str) -> Result<[Ref<'static>; 2], String> {
    let text = rt.elab().m.st_ref().names.display(definer).to_string();
    if let Some(&i) = module_indices(rt).get(&text) {
        let parts = match rt.host.im.cold_olean_for(i, ext) {
            Some(parts) => parts,
            None => rt.host.im.olean(i).map_err(|e| e.to_string())?,
        };
        return Ok([0, 2].map(|j| Images::entries(parts[j].root(), ext).unwrap_or_else(empty_array)));
    }
    let id = *rt.host.exts.artifacts.module_names.ids.get(text.as_str()).ok_or("no local compiler data")?;
    Ok([false, true].map(|private| module_entries(rt, id, private, ext)))
}

/// The IR declaration named `n` (borrowed) that a finished build module exports.
pub fn build_ir_decl<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_>) -> Option<Ref<'static>> {
    if let Some(d) = rt.host.exts.cached_ir_decl(n) {
        return Some(d);
    }
    let key = ir_name_key_ref(n);
    if rt.host.exts.has_unresolved_ir_unknown() && rt.host.exts.artifacts.ir_owners.get(key).is_none() {
        ensure_ir_for_name(rt, n, key, None);
    }
    let owner_ids = smallvec::SmallVec::<[ModuleId; 1]>::from_slice(rt.host.exts.artifacts.ir_owners.get(key)?.as_slice());
    for id in owner_ids {
        ensure_module_ir_by_id(rt, id);
        if let Some(d) = find_ir_decl_in_module(rt, id, n) {
            return Some(d);
        }
    }
    None
}

/// Unmapped `Section::Ir` descriptor for a build module, mapped on first IR access.
#[derive(Clone)]
pub struct PendingModuleIr {
    pub path: std::path::PathBuf,
    pub offset: usize,
    pub len: usize,
    pub hash: [u8; 32],
    pub immutable: Option<bool>,
    pub exts: Option<Vec<String>>,
    pub decls: Option<Vec<String>>,
}

fn index_ir_decls_owners<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, part: &[(u16, Persistent)]) {
    let Some(ext_id) = rt.host.exts.artifacts.ext_names.get("Lean.IR.declMapExt") else { return };
    let Some(decls) = lookup_entry_part(part, ext_id) else { return };
    for k in 0..decls.array_size() {
        let name = name_text(decls.array_get(k).field(0));
        rt.host.exts.artifacts.ir_owners.insert(&name, id);
    }
    rt.host.exts.artifacts.owners_revision += 1;
}

const ZYGOTE_PACK_BASE: usize = 0x5800_0000_0000;
const ZYGOTE_PACK_CAP: usize = 16 << 30;

thread_local! {
    static ZYGOTE_ARENA: std::cell::RefCell<Option<Result<lean_rt::region::RegionArena, ()>>> = const { std::cell::RefCell::new(None) };
}

pub(super) fn zygote_pack_append(file: &std::fs::File, offset: usize, len: usize, hash: &[u8; 32]) -> Option<lean_rt::region::Region> {
    if !super::is_multi_module_build() || crate::build::recovery::in_lane() || super::region_packs_off() { return None; }
    ZYGOTE_ARENA.with(|cell| {
        let mut slot = cell.borrow_mut();
        let arena = slot.get_or_insert_with(|| {
            lean_rt::region::RegionArena::open(&super::cache_dir().join("region-packs"), ZYGOTE_PACK_BASE, ZYGOTE_PACK_CAP)
                .map_err(|e| eprintln!("zygote IR pack: not opened, each process maps the build's IR itself: {e}"))
        });
        let Ok(arena) = arena.as_mut() else { return None };
        arena.append_section(file, offset, len, hash).unwrap_or_else(|e| {
            eprintln!("zygote IR pack: a section not appended, each process maps it itself: {e}");
            None
        })
    })
}

/// The `(base, used_bytes)` range populated so far in the zygote's read-only `MAP_SHARED` region pack,
/// for releasing clean file-backed PTEs from the zygote's page tables without discarding file data.
pub(super) fn zygote_pack_used_range() -> Option<lean_rt::region::RegionRange> {
    ZYGOTE_ARENA.with(|cell| {
        let slot = cell.borrow();
        let Ok(arena) = slot.as_ref()?.as_ref() else { return None };
        arena.used_range()
    })
}

/// Map module `id`'s deferred `Section::Ir` if it has not been mapped yet, without mutating inherited zygote maps.
pub(super) fn ensure_module_ir_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) {
    if rt.host.exts.artifacts.module_ir_entries.get(&id).is_some() {
        return;
    }
    let Some(mut pending) = rt.host.exts.artifacts.pending_module_ir.get(&id).cloned() else { return };
    pending.path = crate::build::partial::with_section(&pending.path, pending.offset as u64, pending.len as u64);
    let file = std::fs::File::open(&pending.path)
        .unwrap_or_else(|e| panic!("{}: {}: {e}", rt.host.exts.module_name(id), pending.path.display()));
    let (region, immutable) = if !rt.host.exts.lane_mode
        && pending.immutable != Some(false)
        && let Some(reg) = zygote_pack_append(&file, pending.offset, pending.len, &pending.hash)
    {
        (reg, true)
    } else {
        let region = lean_rt::region::map_section(&pending.path, &file, pending.offset, pending.len, &pending.hash)
            .unwrap_or_else(|e| panic!("{}: mapping its IR: {e}", rt.host.exts.module_name(id)));
        let immutable = pending.immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
        (region, immutable)
    };
    if immutable {
        rt.host.hs.register_export(region);
        if !rt.host.exts.lane_mode && region.begin == region.base {
            rt.host.exts.mapped_build_regions.push(region);
        }
    }
    let part = compact_entries(&mut rt.host.exts.artifacts.ext_names, region.root());
    let was_unknown = rt.host.exts.artifacts.pending_module_ir_unknown.contains(&id)
        && rt.host.exts.artifacts.resolved_ir_unknown.insert(id);
    if was_unknown {
        index_ir_decls_owners(rt, id, &part);
    }
    rt.host.exts.artifacts.module_ir_entries.insert(id, part);
}

/// Fallback for legacy artifacts without `ModuleData.ir_decls`: map pending unknown modules until `key` is found.
fn ensure_ir_for_name<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_>, key: IrNameKey, only_module: Option<Name>) {
    if !rt.host.exts.has_unresolved_ir_unknown() { return; }
    let unknown_len = rt.host.exts.artifacts.pending_module_ir_unknown.len();
    if let Some(m) = only_module
        && let Some(h) = rt.host.exts.headers.get(&m.0)
        && h.ir_unknown_checked_len == unknown_len
    {
        return;
    }
    // Try walking prefixes of `n` (e.g., `Foo.bar._boxed` -> `Foo.bar`) to find its owning built module in O(1).
    let mut cur = n;
    while !cur.is_scalar() {
        if let Some(native) = super::syntax::known_native_name(&mut rt.host, cur) {
            if let Some(owner_mod) = rt.elab().m.module_of(native) {
                let mod_id = rt.host.exts.module_id_by_name.get(&owner_mod).copied().or_else(|| {
                    let owner_name = rt.elab().m.st_ref().names.display(owner_mod);
                    rt.host.exts.artifacts.module_names.ids.get(owner_name.as_str()).copied()
                });
                if let Some(id) = mod_id
                    && rt.host.exts.artifacts.pending_module_ir_unknown.contains(&id)
                    && !rt.host.exts.artifacts.resolved_ir_unknown.contains(&id)
                {
                    ensure_module_ir_by_id(rt, id);
                    if rt.host.exts.artifacts.ir_owners.get(key).is_some() {
                        return;
                    }
                }
            }
        }
        cur = cur.field(0);
    }
    // Fallback: map remaining unknown pending IR modules (scoped to `only_module`'s imports when known).
    let to_load: Vec<ModuleId> = match only_module.and_then(|m| rt.host.exts.headers.get(&m.0)) {
        Some(header) => {
            header.build_pos.keys().copied()
                .filter(|id| rt.host.exts.artifacts.pending_module_ir_unknown.contains(id)
                    && !rt.host.exts.artifacts.resolved_ir_unknown.contains(id))
                .collect()
        }
        None => rt.host.exts.artifacts.pending_module_ir_unknown.iter()
            .copied()
            .filter(|id| !rt.host.exts.artifacts.resolved_ir_unknown.contains(id))
            .collect(),
    };
    for id in to_load {
        ensure_module_ir_by_id(rt, id);
        if rt.host.exts.artifacts.ir_owners.get(key).is_some() {
            return;
        }
    }
    if let Some(m) = only_module
        && let Some(h) = rt.host.exts.headers.get_mut(&m.0)
    {
        h.ir_unknown_checked_len = rt.host.exts.artifacts.pending_module_ir_unknown.len();
    }
}

/// Install a module built on our stack, from the entries region of its artifact (the mapped result of `module_export`,
/// of content hash `content`), for its importers: this process's own or a lane's. A region this process compacted
/// without mutable cells (`immutable`) is registered as an exported image. Its `Section::Ir` (`pending_ir`) stays
/// unmapped until first IR access.
pub fn install_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, region: lean_rt::region::Region, content: [u8; 32],
    immutable: bool, pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool,
    pending_ir: Option<PendingModuleIr>,
) {
    if immutable {
        rt.host.hs.register_export(region);
        if !rt.host.exts.lane_mode && region.begin == region.base {
            rt.host.exts.mapped_build_regions.push(region);
        }
    }
    add_module_entries(rt, module, region.root(), content, pending_cold, has_cold_split, pending_ir);
    if immutable && !rt.host.exts.lane_mode && region.begin == region.base {
        region.release_pages();
    }
}

/// Take what build module `module` exports (the mapped result of `module_export`, of content hash `content`) for its
/// importers.
fn add_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, root: Ref<'static>, content: [u8; 32],
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.artifacts.entries_revision += 1;
    rt.host.exts.project_ext_index = None;
    rt.host.exts.artifacts.module_entries_content.insert(id, content);
    super::drop_records(module);
    forget_record_entries(rt);
    index_module_entries(rt, module, root, pending_cold, has_cold_split, pending_ir);
}

fn compact_module_entries_parts(ext_names: &mut ExtNames, root: Ref<'static>) -> [ModuleEntryPart; 3] {
    [0, 1, 2].map(|k| compact_entries(ext_names, root.field(k)))
}

/// Map module `id`'s deferred `Section::Entries` if it has not been mapped yet, without mutating inherited zygote maps.
pub(super) fn ensure_module_entries_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) {
    if rt.host.exts.artifacts.module_entries.get(&id).is_some() {
        return;
    }
    let Some(mut pending) = rt.host.exts.artifacts.pending_module_entries.get(&id).cloned() else { return };
    pending.path = crate::build::partial::with_section(&pending.path, pending.offset as u64, pending.len as u64);
    let file = std::fs::File::open(&pending.path)
        .unwrap_or_else(|e| panic!("{}: {}: {e}", rt.host.exts.module_name(id), pending.path.display()));
    let (region, immutable) = if !rt.host.exts.lane_mode
        && pending.immutable != Some(false)
        && let Some(reg) = zygote_pack_append(&file, pending.offset, pending.len, &pending.hash)
    {
        (reg, true)
    } else {
        let region = lean_rt::region::map_section(&pending.path, &file, pending.offset, pending.len, &pending.hash)
            .unwrap_or_else(|e| panic!("{}: mapping its entries: {e}", rt.host.exts.module_name(id)));
        let immutable = pending.immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
        (region, immutable)
    };
    if immutable {
        rt.host.hs.register_export(region);
        if !rt.host.exts.lane_mode && region.begin == region.base {
            rt.host.exts.mapped_build_regions.push(region);
        }
    }
    let parts = compact_module_entries_parts(&mut rt.host.exts.artifacts.ext_names, region.root());
    rt.host.exts.artifacts.module_entries.insert(id, parts);
}

/// Map module `id`'s deferred `Section::ColdEntries` if it has not been mapped yet, without mutating inherited zygote maps.
pub(super) fn ensure_module_cold_entries_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId) {
    if rt.host.exts.artifacts.module_cold_entries.get(&id).is_some() {
        return;
    }
    let Some(mut pending) = rt.host.exts.artifacts.pending_module_cold_entries.get(&id).cloned() else { return };
    // A partial artifact lacks its cold entries until it is completed.
    pending.path = crate::build::partial::with_section(&pending.path, pending.offset as u64, pending.len as u64);
    let file = std::fs::File::open(&pending.path)
        .unwrap_or_else(|e| panic!("{}: {}: {e}", rt.host.exts.module_name(id), pending.path.display()));
    let (region, immutable) = if !rt.host.exts.lane_mode
        && pending.immutable != Some(false)
        && let Some(reg) = zygote_pack_append(&file, pending.offset, pending.len, &pending.hash)
    {
        (reg, true)
    } else {
        let region = lean_rt::region::map_section(&pending.path, &file, pending.offset, pending.len, &pending.hash)
            .unwrap_or_else(|e| panic!("{}: mapping its cold entries: {e}", rt.host.exts.module_name(id)));
        let immutable = pending.immutable.unwrap_or_else(|| !lean_rt::region::holds_mutable_cells(&region));
        (region, immutable)
    };
    if immutable {
        rt.host.hs.register_export(region);
        if !rt.host.exts.lane_mode && region.begin == region.base {
            rt.host.exts.mapped_build_regions.push(region);
        }
    }
    let parts = compact_module_entries_parts(&mut rt.host.exts.artifacts.ext_names, region.root());
    rt.host.exts.artifacts.module_cold_entries.insert(id, parts);
}

/// Look up a cold extension in module `id`'s `Section::ColdEntries`.
/// Returns `None` if `id` is a legacy artifact without a cold-entries split (caller falls back to `Section::Entries`),
/// or `Some(opt_arr)` if `id` has a cold split (absent without mapping when `exts` excludes `name`).
fn module_cold_entries_opt_fast<C: Core>(
    rt: &mut Rt<H<C>>, id: ModuleId, level: OLeanLevel, name: &str, ext_id: &mut Option<u16>,
) -> Option<Option<Ref<'static>>> {
    if rt.host.exts.artifacts.module_cold_entries.get(&id).is_none() {
        let pending = rt.host.exts.artifacts.pending_module_cold_entries.get(&id)?;
        if let Some(exts) = &pending.exts {
            let Some(eid) = *ext_id else {
                return Some(None);
            };
            if !exts.contains(&eid) {
                return Some(None);
            }
        }
        ensure_module_cold_entries_by_id(rt, id);
        if ext_id.is_none() {
            *ext_id = rt.host.exts.artifacts.ext_names.get(name);
        }
    }
    let eid = match *ext_id {
        Some(eid) => eid,
        None => return Some(None),
    };
    let found = rt.host.exts.artifacts.module_cold_entries.get(&id)
        .and_then(|parts| lookup_entry_part(&parts[level as usize], eid));
    Some(found)
}

fn module_cold_entries_opt<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, level: OLeanLevel, name: &str) -> Option<Option<Ref<'static>>> {
    let mut ext_id = rt.host.exts.artifacts.ext_names.get(name);
    module_cold_entries_opt_fast(rt, id, level, name, &mut ext_id)
}

fn install_pending_cold<C: Core>(
    rt: &mut Rt<H<C>>, id: ModuleId, pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool,
) {
    rt.host.exts.artifacts.pending_module_cold_entries.remove_own(&id);
    rt.host.exts.artifacts.module_cold_entries.remove_own(&id);
    if let Some(pending) = pending_cold {
        if pending.exts.as_ref().is_some_and(Vec::is_empty) {
            rt.host.exts.artifacts.module_cold_entries.insert(id, [Box::new([]), Box::new([]), Box::new([])]);
        } else {
            let exts = pending.exts.map(|list| {
                list.iter().map(|e| rt.host.exts.artifacts.ext_names.intern(e)).collect::<Vec<_>>().into_boxed_slice()
            });
            rt.host.exts.artifacts.pending_module_cold_entries.insert(id, StoredPendingIr {
                path: pending.path,
                offset: pending.offset,
                len: pending.len,
                hash: pending.hash,
                immutable: pending.immutable,
                exts,
            });
        }
    } else if has_cold_split {
        // Artifact uses the cold-entries split and has zero cold entries: mark empty so cold queries never map `Section::Entries`.
        rt.host.exts.artifacts.module_cold_entries.insert(id, [Box::new([]), Box::new([]), Box::new([])]);
    }
}

/// Install a build module's deferred `Section::Entries`, `Section::ColdEntries`, and `Section::Ir` descriptors
/// without mapping any of them in the zygote; each section is mapped lazily in the first lane that reads it.
pub fn install_pending_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, pending_entries: PendingModuleEntries, content: [u8; 32],
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.artifacts.entries_revision += 1;
    rt.host.exts.project_ext_index = None;
    rt.host.exts.artifacts.module_entries_content.insert(id, content);
    super::drop_records(module);
    forget_record_entries(rt);
    rt.host.exts.artifacts.module_entries.remove_own(&id);
    rt.host.exts.artifacts.pending_module_entries.insert(id, pending_entries);
    rt.host.exts.artifacts.build_has_regular_init.insert(id, true);
    install_pending_cold(rt, id, pending_cold, has_cold_split);
    if let Some(pending) = pending_ir {
        install_pending_ir(rt, id, pending);
    }
}

fn install_pending_ir<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, pending: PendingModuleIr) {
    // Clear any previously indexed or pending IR entries for `module` (e.g., replaced by a stand-in) and defer mapping.
    let had_old = rt.host.exts.artifacts.pending_module_ir.remove_own(&id).is_some()
        | rt.host.exts.artifacts.module_ir_entries.remove_own(&id).is_some()
        | rt.host.exts.artifacts.pending_module_ir_unknown.remove(&id);
    if had_old {
        rt.host.exts.artifacts.resolved_ir_unknown.remove(&id);
        rt.host.exts.artifacts.ir_owners.remove_module(id);
        rt.host.exts.build_ir_cache.clear();
        rt.host.exts.artifacts.owners_revision += 1;
    }
    if pending.exts.as_ref().is_some_and(Vec::is_empty) {
        rt.host.exts.artifacts.module_ir_entries.insert(id, Box::new([]));
    } else {
        let exts = pending.exts.map(|list| {
            list.iter().map(|e| rt.host.exts.artifacts.ext_names.intern(e)).collect::<Vec<_>>().into_boxed_slice()
        });
        match pending.decls {
            Some(decls) => {
                if !decls.is_empty() {
                    for name in &decls {
                        rt.host.exts.artifacts.ir_owners.insert(name, id);
                    }
                    rt.host.exts.artifacts.owners_revision += 1;
                }
            }
            None => {
                rt.host.exts.artifacts.pending_module_ir_unknown.insert(id);
            }
        }
        rt.host.exts.artifacts.pending_module_ir.insert(id, StoredPendingIr {
            path: pending.path,
            offset: pending.offset,
            len: pending.len,
            hash: pending.hash,
            immutable: pending.immutable,
            exts,
        });
    }
}

fn index_module_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, root: Ref<'static>,
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let parts = compact_module_entries_parts(&mut rt.host.exts.artifacts.ext_names, root);
    let id = rt.host.exts.intern_module(module);
    let init_ext_id = rt.host.exts.artifacts.ext_names.get("Lean.regularInitAttr");
    let init_in_entries = init_ext_id.is_some_and(|eid| {
        parts.iter().any(|part| lookup_entry_part(part, eid).is_some())
    });
    rt.host.exts.artifacts.pending_module_entries.remove_own(&id);
    rt.host.exts.artifacts.module_entries.insert(id, parts);
    install_pending_cold(rt, id, pending_cold, has_cold_split);
    let init_in_ir = if let Some(pending) = pending_ir {
        let has_ir_init = pending.exts.as_ref().is_none_or(|exts| exts.iter().any(|e| e == "Lean.regularInitAttr"));
        install_pending_ir(rt, id, pending);
        has_ir_init
    } else if root.num_objs() >= 4 {
        let part = compact_entries(&mut rt.host.exts.artifacts.ext_names, root.field(3));
        let has_ir_init = rt.host.exts.artifacts.ext_names.get("Lean.regularInitAttr")
            .is_some_and(|eid| lookup_entry_part(&part, eid).is_some());
        if rt.host.exts.artifacts.module_ir_entries.remove_own(&id).is_some() {
            rt.host.exts.artifacts.ir_owners.remove_module(id);
            rt.host.exts.build_ir_cache.clear();
        }
        index_ir_decls_owners(rt, id, &part);
        rt.host.exts.artifacts.module_ir_entries.insert(id, part);
        has_ir_init
    } else {
        false
    };
    rt.host.exts.artifacts.build_has_regular_init.insert(id, init_in_entries || init_in_ir);
    if !rt.host.exts.lane_mode && super::is_multi_module_build() {
        prepopulate_build_header_entries(rt, module, id);
    }
}

/// Pre-populate immutable `imported_modules` and `build_data` descriptors in the zygote when a build module is
/// installed, so forked lanes inherit them via `LaneMap` without per-lane allocations or CoW page faults.
fn prepopulate_build_header_entries<C: Core>(rt: &mut Rt<H<C>>, module: &str, id: ModuleId) {
    use crate::modules::IrPhases;
    let native = {
        let names = &rt.elab().m.st_ref().names;
        let mut n = Name::ANON;
        for part in module.split('.') {
            let Some(next) = names.find_str(n, part) else { return };
            n = next;
        }
        n
    };
    rt.host.exts.image_by_name.insert(native, None);
    rt.host.exts.module_id_by_name.insert(native, id);
    let Some(is_module) = rt.elab().m.module_is_module(native) else { return };
    let lean_name = super::syntax::lean_name_owned(&mut rt.host, native);
    for import_all in [false, true] {
        // Common effective import flags: `exported = true`, `meta = false`, `phases = IrPhases::All`, `has_data = true`.
        let flags = (import_all as u8) | (1u8 << 1) | ((IrPhases::All as u8) << 3) | (1u8 << 5);
        if rt.host.exts.imported_modules.get(&(native, flags)).is_none() {
            let import = import_obj(lean_name.clone().erase(), import_all, true, false);
            let mut e = Obj::ctor(0, [import], 2);
            e.set_scalar_field::<u8>(1, 0, IrPhases::All as u8);
            e.set_scalar_field::<u8>(1, 1, 1);
            rt.host.exts.imported_modules.insert((native, flags), e.persist());
        }
    }
    if !super::precompiled::is_precompiled(module) {
        let empty = || empty_array().to_owned();
        for private in [false, true] {
            if rt.host.exts.build_data.get(&(native.0, Some(OLeanLevel::declaration(private)))).is_none() {
                let mut root = Obj::ctor(0, [empty(), empty(), empty(), empty(), empty(), Obj::scalar(0), Obj::scalar(0)], 1);
                root.set_scalar_field::<u8>(7, 0, is_module as u8);
                let d = State::of(module_data_external(rt, ModuleDataSource::Build(native), private, root.persist()));
                rt.host.exts.build_data.insert((native.0, Some(OLeanLevel::declaration(private))), d);
            }
        }
    }
}

/// The entries build module `module`'s private part (`.olean.private`, what importing all of it sees) holds for extension
/// `name` (borrowed), when it has any: its private declarations' with the others'.
fn module_private_entries<C: Core>(rt: &mut Rt<H<C>>, module: &str, name: &str) -> Option<Ref<'static>> {
    let id = *rt.host.exts.artifacts.module_names.ids.get(module)?;
    if is_cold_entry_ext(name)
        && let Some(es) = module_cold_entries_opt(rt, id, OLeanLevel::Private, name)
    {
        return es;
    }
    ensure_module_entries_by_id(rt, id);
    if let Some(ext_id) = rt.host.exts.artifacts.ext_names.get(name)
        && let Some(es) = rt.host.exts.artifacts.module_entries.get(&id)
            .and_then(|parts| lookup_entry_part(&parts[OLeanLevel::Private as usize], ext_id))
    {
        return Some(es);
    }
    if name == "Lean.IR.declMapExt" {
        return module_ir_entries(rt, module, name);
    }
    None
}

/// The entries build module `id`'s `.ir` holds for extension `name` (borrowed), when it has any.
fn module_ir_entries_by_id<C: Core>(rt: &mut Rt<H<C>>, id: ModuleId, name: &str) -> Option<Ref<'static>> {
    if rt.host.exts.artifacts.module_ir_entries.get(&id).is_none() {
        let pending = rt.host.exts.artifacts.pending_module_ir.get(&id)?;
        if let Some(exts) = &pending.exts {
            let ext_id = rt.host.exts.artifacts.ext_names.get(name)?;
            if !exts.contains(&ext_id) {
                return None;
            }
        }
        ensure_module_ir_by_id(rt, id);
    }
    let ext_id = rt.host.exts.artifacts.ext_names.get(name)?;
    rt.host.exts.artifacts.module_ir_entries.get(&id).and_then(|part| lookup_entry_part(part, ext_id))
}

/// The entries build module `module`'s `.ir` holds for extension `name` (borrowed), when it has any.
fn module_ir_entries<C: Core>(rt: &mut Rt<H<C>>, module: &str, name: &str) -> Option<Ref<'static>> {
    let id = *rt.host.exts.artifacts.module_names.ids.get(module)?;
    module_ir_entries_by_id(rt, id, name)
}

/// Partition an `Array (Name × Array Entry)` into `(hot, optional_cold, cold_exts, optional_decl_map)`,
/// skipping empty entry arrays and sorting by extension name to match [`module_export`].
pub(crate) fn split_entries(entries: Ref<'_>, extract_decl_map: bool) -> (Obj, Option<Obj>, Vec<String>, Option<Obj>) {
    let mut hot: Vec<(String, Obj)> = Vec::new();
    let mut cold: Vec<(String, Obj)> = Vec::new();
    let mut cold_exts = Vec::new();
    let mut decl_map: Vec<(String, Obj)> = Vec::new();
    for k in 0..entries.array_size() {
        let pair = entries.array_get(k);
        if pair.field(1).array_size() == 0 {
            continue;
        }
        let name = name_text(pair.field(0));
        let pair = pair.to_owned();
        if extract_decl_map && name == "Lean.IR.declMapExt" {
            decl_map.push((name, pair));
        } else if is_cold_entry_ext(&name) {
            cold_exts.push(name.clone());
            cold.push((name, pair));
        } else {
            hot.push((name, pair));
        }
    }
    let sorted = |mut l: Vec<(String, Obj)>| {
        l.sort_by(|a, b| a.0.cmp(&b.0));
        Obj::array(l.into_iter().map(|(_, p)| p))
    };
    let cold = (!cold.is_empty()).then(|| sorted(cold));
    let decl_map = extract_decl_map.then(|| sorted(decl_map));
    (sorted(hot), cold, cold_exts, decl_map)
}

/// The entries stock's build of `module`, standing in for ours, exports (its `.olean` parts' entries and its IR's), laid
/// out as [`module_export`] lays out a built module's, for the stand-in's artifact (`(entries_root, cold_root, cold_exts, ir_root)`).
pub fn stand_in_export<C: Core>(rt: &mut Rt<H<C>>, module: &str) -> Result<(O, Option<O>, Vec<String>, O), String> {
    let parts = rt.host.im.find_olean(module).map_err(|e| format!("{e}"))?
        .ok_or_else(|| format!("stock's .olean of {module} is not on the search path"))?;
    let stock_ir = rt.host.im.find_ir(module).map_err(|e| format!("{e}"))?;
    Ok(stock_export([parts[0].root(), parts[1].root(), parts[2].root()], stock_ir.map(|ir| ir.root())))
}

/// The entries of a module of stock's build, from the `ModuleData` of its `.olean` parts `levels` (exported, server,
/// private) and of its `.ir` (none outside the module system), all borrowed: `(entries_root, cold_root, cold_exts, ir_root)`
/// as [`module_export`] lays them out, owned. Without an `.ir`, the IR entries are the private part's `Lean.IR.declMapExt`.
pub fn stock_export(levels: [Ref<'_>; 3], ir: Option<Ref<'_>>) -> (O, Option<O>, Vec<String>, O) {
    fn entries(r: Ref<'_>) -> Ref<'_> { r.field(lean_rt::region::module_data::ENTRIES) }
    match ir {
        Some(ir) => {
            let [a, b, c] = levels.map(|r| split_entries(entries(r), false));
            let mut cold_exts: Vec<String> = [&a, &b, &c].iter().flat_map(|(_, _, exts, _)| exts.iter().cloned()).collect();
            cold_exts.sort_unstable();
            cold_exts.dedup();
            let cold = (!cold_exts.is_empty()).then(|| {
                let [x, y, z] = [a.1, b.1, c.1].map(|c| c.unwrap_or_else(|| Obj::array(std::iter::empty())));
                Obj::ctor(0, [x, y, z], 0).into_raw()
            });
            let hot = Obj::ctor(0, [a.0, b.0, c.0], 0);
            (hot.into_raw(), cold, cold_exts, entries(ir).to_owned().into_raw())
        }
        None => {
            let (hot, cold, mut cold_exts, ir_entries) = split_entries(entries(levels[2]), true);
            cold_exts.sort_unstable();
            cold_exts.dedup();
            let triple = |x: Obj| Obj::ctor(0, [x.clone(), x.clone(), x], 0).into_raw();
            (triple(hot), cold.map(triple), cold_exts, ir_entries.expect("decl map entries").into_raw())
        }
    }
}

/// Take a stand-in's entries, the region [`stand_in_export`] laid out, mapped from its artifact.
pub fn add_stand_in_entries<C: Core>(
    rt: &mut Rt<H<C>>, module: &str, root: Ref<'static>, content: [u8; 32],
    pending_cold: Option<PendingModuleColdEntries>, has_cold_split: bool, pending_ir: Option<PendingModuleIr>,
) {
    let id = rt.host.exts.intern_module(module);
    rt.host.exts.artifacts.module_entries_content.insert(id, content);
    forget_record_entries(rt);
    index_module_entries(rt, module, root, pending_cold, has_cold_split, pending_ir);
}

/// The value of an `IO` result (consumed), or a trap with its error.
pub(super) fn est_value<C: Core>(rt: &mut Rt<H<C>>, out: O, what: &str) -> R<O> {
    est_value_obj(rt, State::adopt(out).into_obj(), what).map(Obj::into_raw)
}

/// The value of the `EStateM.Result` `out`, or the trap of the `IO.Error` it threw building `what`.
pub(in crate::elab::lean_meta) fn est_value_obj<C: Core>(rt: &mut Rt<H<C>>, out: Obj, what: &str) -> R<Obj> {
    let v = out.borrow().field(0).to_owned();
    if out.borrow().obj_tag() != 0 {
        return io_error_trap_obj(rt, v, what);
    }
    Ok(v)
}

/// The trap of `IO.Error` `e` (owned), which building `what` threw.
pub(super) fn io_error_trap<C: Core, T>(rt: &mut Rt<H<C>>, e: O, what: &str) -> R<T> {
    io_error_trap_obj(rt, State::adopt(e).into_obj(), what)
}

/// [`io_error_trap`] of an [`Obj`].
pub(super) fn io_error_trap_obj<C: Core, T>(rt: &mut Rt<H<C>>, e: Obj, what: &str) -> R<T> {
    let s = lean_rt::calls::io_error_to_string(rt, e)?;
    trap(format!("building {what} failed: {}", s.borrow().as_str()))
}

/// The persistent extension (`PersistentEnvExtension`, borrowed) whose environment extension has index `i`.
fn persistent_ext<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<State>> {
    let r = lean_rt::calls::pexts_ref(rt)?;
    let pexts = r.borrow().get_owned().erase();
    Ok(rt.host.exts.persistent_descriptor(pexts.borrow(), i))
}

/// The name of persistent extension `i`, if `i` is registered in `persistentEnvExtensionsRef`.
fn persistent_ext_name<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Option<std::rc::Rc<str>>> {
    if let Some(name) = rt.host.exts.persistent_ext_names.get(&i) {
        return Ok(Some(name.clone()));
    }
    let Some(p) = persistent_ext(rt, i)? else { return Ok(None) };
    let name: std::rc::Rc<str> = std::rc::Rc::from(name_text(p.ref_handle().field(1)));
    rt.host.exts.persistent_ext_names.insert(i, name.clone());
    Ok(Some(name))
}

/// The state of extension `ext` among the IR extension states (`irBaseExts`) of module `module`'s environment: its
/// initial state with each imported module's entries in its IR data (`setImportedEntries` on the IR data, read by
/// `getModuleIREntries`).
fn ir_state<C: Core>(rt: &mut Rt<H<C>>, module: Name, ext: Ref<'_>) -> R<State> {
    let i = ext_idx(ext);
    if let Some(s) = rt.host.exts.ir_states.get(&(module.0, i)) {
        return Ok(s.clone());
    }
    let Some(name) = persistent_ext_name(rt, i)? else { return trap("IR extension state of an extension that is not persistent") };
    let sources = ir_sources(rt, module)?;
    let build = |rt: &mut Rt<H<C>>| -> Vec<(ModuleId, Ref<'static>)> {
        let is_cold = is_cold_entry_ext(&name);
        let mut ext_id = rt.host.exts.artifacts.ext_names.get(&name);
        sources.build.iter().filter_map(|(m, source)| {
            let es = match source {
                BuildIr::Exported => module_entries_fast(rt, *m, false, &name, is_cold, &mut ext_id),
                BuildIr::Data => {
                    if name.as_ref() == "Lean.IR.declMapExt"
                        && (rt.host.exts.artifacts.module_ir_entries.get(m).is_some()
                            || rt.host.exts.artifacts.pending_module_ir.get(m).is_some())
                    {
                        module_ir_entries_by_id(rt, *m, &name).unwrap_or_else(empty_array)
                    } else {
                        module_entries_fast(rt, *m, true, &name, is_cold, &mut ext_id)
                    }
                }
                BuildIr::Ir => module_ir_entries_by_id(rt, *m, &name).unwrap_or_else(empty_array),
            };
            (!es.same(empty_array())).then_some((*m, es))
        }).collect()
    };
    let image_table = image_entry_table(rt, &name)?;
    let ir_images = &sources.ir_images;
    let present: Vec<usize> = match ir_images {
        Some(images) => image_table.present().iter().copied().chain(images.iter().copied()).collect(),
        None => (0..rt.host.im.modules().len()).collect(),
    };
    let entries = lean_entries(rt, module, i, EntrySource::Ir, &name, &present, |rt, m| {
        Ok(if ir_images.as_ref().is_none_or(|images| images.contains(&m)) { ir_entries(rt, m, &name) } else { image_table.get(m, false) })
    }, build)?;
    let s = imported_extension_state(rt, ext, State::from(entries))?;
    rt.host.exts.ir_states.insert((module.0, i), s.clone());
    Ok(s)
}

/// Where a build module's entries of an IR extension state come from (`ImportedModule.irData?`): its exported data,
/// its private data (a file that is not a `module`, which has no `.ir`), or its `.ir`.
#[derive(Clone, Copy)]
enum BuildIr { Exported, Data, Ir }

/// What module `module`'s IR extension states take from its header, the same for every extension: each build module
/// it imports with where its entries come from, and the images whose IR it imports (none when every module's is).
pub(super) struct IrSources {
    module: Name,
    owners_revision: usize,
    build: Vec<(ModuleId, BuildIr)>,
    build_map: FxHashMap<ModuleId, BuildIr>,
    ir_images: Option<FxHashSet<usize>>,
}

/// The level module `module` imports at (`processHeaderCore`'s and `importModules`' `globalLevel`): the private level
/// for a file that is not a `module` or an import root at that level, else the server level when the module imports at
/// it (`Core::server_level`), else the exported level.
fn import_level<C: Core>(rt: &mut Rt<H<C>>, module: Name, is_module: bool) -> OLeanLevel {
    if !is_module {
        OLeanLevel::Private
    } else if rt.elab().m.server_level(module) {
        OLeanLevel::Server
    } else {
        OLeanLevel::Exported
    }
}

fn ir_sources<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<std::rc::Rc<IrSources>> {
    if let Some(s) = &rt.host.exts.ir_sources
        && s.module == module && s.owners_revision == rt.host.exts.artifacts.owners_revision
    {
        return Ok(s.clone());
    }
    // `ImportedModule.irData?`: a module's `.ir` when the import needs its IR (reached through a `meta` import,
    // imported with `import all`, or imported above the exported level: by a file that is not a `module`, or at the
    // server level), else its exported data; a file that is not a `module` has no `.ir` and gives its data. Lean's
    // `mkIRData` makes the `.ir` of the IR declarations, initializers and package names (`exportIREntries`) alone, so
    // other extensions have no entries in it. Without a header every module's IR is imported.
    let is_module = rt.elab().m.module_header(module).map(|h| h.is_module);
    let level = is_module.map(|is_module| import_level(rt, module, is_module));
    let ir_modules: Option<FxHashSet<Name>> = rt.elab().m.module_header(module).filter(|_| level == Some(OLeanLevel::Exported)).map(|h| {
        h.modules.iter().filter(|(_, e)| e.needs_ir_trans || e.import_all).map(|(n, _)| *n).collect()
    });
    // Every build module the module imports, its IR alone included: a module reached through a private import of a
    // `meta import`ed module has no data in the importer's view, only the IR its header names.
    let mut build = Vec::new();
    let mut build_map = FxHashMap::default();
    for (src, _) in imported(rt, module)?.srcs.clone() {
        let Src::Build(n, m) = src else { continue };
        let needs_ir = ir_modules.as_ref().is_none_or(|s| s.contains(&n));
        let is_module = rt.elab().m.module_imports(n).is_some_and(|(is_module, _)| is_module);
        let source = if !needs_ir { BuildIr::Exported } else if !is_module { BuildIr::Data } else { BuildIr::Ir };
        build_map.insert(m, source);
        build.push((m, source));
    }
    // The images whose IR the module imports, and those that can have entries: theirs, and those of the data.
    let ir_images = ir_modules.as_ref().map(|mods| {
        module_indices(rt);
        mods.iter().filter_map(|&n| {
            if let Some(&img) = rt.host.exts.image_by_name.get(&n) {
                return img;
            }
            let text = rt.elab().m.st_ref().names.display(n);
            let img = rt.host.exts.module_indices.get(&text).copied();
            rt.host.exts.image_by_name.insert(n, img);
            img
        }).collect()
    });
    let sources = std::rc::Rc::new(IrSources { module, owners_revision: rt.host.exts.artifacts.owners_revision, build, build_map, ir_images });
    rt.host.exts.ir_sources = Some(sources.clone());
    Ok(sources)
}

/// Lean's `setImportedEntries` leaves the extension's initial state intact and installs the
/// entries from each imported module. The ordinary declaration view separately runs `addImportedFn`.
fn imported_extension_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, entries: State) -> R<State> {
    let out = rt.apply_obj(ext.field(1).to_owned(), [Obj::scalar(0)])?;
    let initial = est_value_obj(rt, out, "the initial state of an environment extension")?;
    Ok(State::from(Obj::ctor(0, [entries.into_obj(), initial.borrow().field(1).to_owned()], 0)))
}

/// The level chosen by `ImportedModule.serverData?` depends on the importing file and each
/// import edge. IR-only imports use their main module data. Legacy olean parts share one root.
fn server_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, view: usize) -> R<State> {
    let module = Name((view >> 1) as u32);
    let requested = if view & 1 == 1 { OLeanLevel::Private } else { OLeanLevel::Server };
    let i = ext_idx(ext);
    let key = (module, i, requested);
    if let Some(s) = rt.host.exts.server_states.get(&key) {
        return Ok(s.clone());
    }
    let Some(name) = persistent_ext_name(rt, i)? else { return trap("server entries of an extension that is not persistent") };
    let entries = header_entries(rt, module, &name, |main| if main == OLeanLevel::Private { main } else { requested })?;
    let state = imported_extension_state(rt, ext, entries)?;
    rt.host.exts.server_states.insert(key, state.clone());
    Ok(state)
}

/// Extension `name`'s entries of each module module `module`'s environment imports, in its header's order: of the part
/// `part` gives for the import's main level, or its IR entries for an import of IR alone (`setImportedEntries`).
fn header_entries<C: Core>(rt: &mut Rt<H<C>>, module: Name, name: &str, part: impl Fn(OLeanLevel) -> OLeanLevel) -> R<State> {
    let srcs = imported(rt, module)?.srcs.clone();
    let mut fields = Vec::with_capacity(srcs.len());
    for (src, data) in srcs {
        let part = data.map(&part);
        let es = match src {
            Src::Image(i) => {
                let i = i as usize;
                if let Some(part) = part {
                    let cold = if is_cold_entry_ext(name) {
                        rt.host.im.cold_olean_for(i, name)
                    } else {
                        None
                    };
                    let root = match cold {
                        Some(cold) => cold[part as usize].root(),
                        None => rt.host.im.olean(i).map_err(|e| lean_rt::interp::Trap(e.to_string()))?[part as usize].root(),
                    };
                    let index = rt.host.exts.server_images.entry(root.addr()).or_insert_with(|| {
                        Images::index_entries(root.field(lean_rt::region::module_data::ENTRIES))
                    });
                    index.get(name).copied()
                } else {
                    ir_entries(rt, i, name).map(Persistent::get)
                }
            }
            Src::Build(_, id) => {
                match part {
                    Some(part) => {
                        if is_cold_entry_ext(name)
                            && let Some(es) = module_cold_entries_opt(rt, id, part, name)
                        {
                            es
                        } else {
                            ensure_module_entries_by_id(rt, id);
                            rt.host.exts.artifacts.ext_names.get(name)
                                .and_then(|ext_id| rt.host.exts.artifacts.module_entries.get(&id)
                                    .and_then(|entries| lookup_entry_part(&entries[part as usize], ext_id)))
                                .or_else(|| (name == "Lean.IR.declMapExt").then(|| module_ir_entries_by_id(rt, id, name)).flatten())
                        }
                    }
                    None => module_ir_entries_by_id(rt, id, name),
                }
            }
        };
        fields.push(es.unwrap_or_else(empty_array).to_owned());
    }
    Ok(State::from(Obj::array(fields.into_iter())))
}

/// Resolve `(ir_entries, exported_entries)` for a single imported module `module_idx` of `ext`
/// without building `ir_state`/`state` across every other imported module. Returns `None` when
/// extensions are not loaded or `ext` is not persistent so the caller can fall back to `ir_state`/`state`.
fn single_module_imported_entries<C: Core>(
    rt: &mut Rt<H<C>>, current_mod: Name, ext: Ref<'_>, module_idx: usize,
) -> R<Option<(Option<Ref<'static>>, Option<Ref<'static>>)>> {
    if !realize::extensions_loaded(rt) {
        return Ok(None);
    }
    let i = ext_idx(ext);
    if rt.host.exts.compiler_entries_mod != Some(current_mod) {
        rt.host.exts.compiler_entries_cache.clear();
        rt.host.exts.compiler_entries_mod = Some(current_mod);
    }
    if let Some(&cached) = rt.host.exts.compiler_entries_cache.get(&(i, module_idx)) {
        return Ok(Some(cached));
    }
    let Some(name) = persistent_ext_name(rt, i)? else {
        return Ok(None);
    };
    let view = imported(rt, current_mod)?;
    let Some(&(src, data)) = view.srcs.get(module_idx) else {
        return Ok(Some((None, None)));
    };
    let has_data = data.is_some();
    let sources = ir_sources(rt, current_mod)?;
    let pair = match src {
        Src::Image(img) => {
            let img = img as usize;
            let ir_arr = if !has_data || sources.ir_images.as_ref().is_none_or(|imgs| imgs.contains(&img)) {
                ir_entries(rt, img, &name)
            } else {
                image_entry_table(rt, &name)?.get(img, false)
            };
            let exp_arr = if has_data {
                let table = image_entry_table(rt, &name)?;
                visible_image_entries(rt, img, &table)
            } else {
                ir_entries(rt, img, &name)
            };
            (ir_arr.map(Persistent::get), exp_arr.map(Persistent::get))
        }
        Src::Build(_, m) => {
            let ir_arr = match sources.build_map.get(&m) {
                Some(BuildIr::Exported) => Some(module_entries(rt, m, false, &name)),
                Some(BuildIr::Data) => {
                    if name.as_ref() == "Lean.IR.declMapExt"
                        && (rt.host.exts.artifacts.module_ir_entries.get(&m).is_some()
                            || rt.host.exts.artifacts.pending_module_ir.get(&m).is_some())
                    {
                        module_ir_entries_by_id(rt, m, &name)
                    } else {
                        Some(module_entries(rt, m, true, &name))
                    }
                }
                Some(BuildIr::Ir) => module_ir_entries_by_id(rt, m, &name),
                None => None,
            };
            let exp_arr = if !super::file_build() {
                None
            } else if !has_data {
                module_ir_entries_by_id(rt, m, &name)
            } else {
                let private = rt.host.exts.project.iter()
                    .find(|&&(pm, _)| pm == m)
                    .map(|&(_, priv_)| priv_);
                private.map(|priv_| module_entries(rt, m, priv_, &name))
            };
            (ir_arr, exp_arr)
        }
    };
    rt.host.exts.compiler_entries_cache.insert((i, module_idx), pair);
    Ok(Some(pair))
}

enum SingleModule {
    Fallback,
    OutOfRange,
    Entries(Option<State>),
}

/// Resolve the declaration-level imported entries of a single imported module `module_idx` for `ext`
/// without constructing the full `Array (Array Entry)` (`lean_entries`) or building extension state.
fn single_module_decl_entries<C: Core>(
    rt: &mut Rt<H<C>>, current_mod: Name, i: usize, module_idx: usize,
) -> R<SingleModule> {
    if !realize::extensions_loaded(rt) || !super::file_build() {
        return Ok(SingleModule::Fallback);
    }
    if !rt.host.exts.ext_entry_meta.contains_key(&i) {
        let Some(name) = persistent_ext_name(rt, i)? else {
            return Ok(SingleModule::Fallback);
        };
        let is_cold = is_cold_entry_ext(&name);
        let ext_id = rt.host.exts.artifacts.ext_names.get(&name);
        rt.host.exts.ext_entry_meta.insert(i, ExtEntryMeta { name, is_cold, image_table: None, ext_id });
    }
    let view = imported(rt, current_mod)?;
    let Some(&(src, data)) = view.srcs.get(module_idx) else {
        return Ok(SingleModule::OutOfRange);
    };
    let arr: Option<Ref<'static>> = match src {
        Src::Image(img) => {
            let img = img as usize;
            if data.is_some() {
                if let Some(table) = rt.host.exts.ext_entry_meta[&i].image_table.as_deref() {
                    visible_image_entries(rt, img, table).map(Persistent::get)
                } else {
                    let name = rt.host.exts.ext_entry_meta[&i].name.clone();
                    let table = image_entry_table(rt, &name)?;
                    let res = visible_image_entries(rt, img, &table).map(Persistent::get);
                    rt.host.exts.ext_entry_meta.get_mut(&i).expect("cached ext meta").image_table = Some(table);
                    res
                }
            } else {
                let name = rt.host.exts.ext_entry_meta[&i].name.clone();
                ir_entries(rt, img, &name).map(Persistent::get)
            }
        }
        Src::Build(_, m) => {
            if data.is_none() {
                let name = rt.host.exts.ext_entry_meta[&i].name.clone();
                module_ir_entries_by_id(rt, m, &name)
            } else if Some(m) == rt.host.exts.main_module {
                None
            } else {
                let private = data == Some(OLeanLevel::Private);
                let (name, is_cold, cached_id) = {
                    let meta = &rt.host.exts.ext_entry_meta[&i];
                    (meta.name.clone(), meta.is_cold, meta.ext_id)
                };
                let mut ext_id = cached_id.or_else(|| rt.host.exts.artifacts.ext_names.get(&name));
                let es = module_entries_fast(rt, m, private, &name, is_cold, &mut ext_id);
                if cached_id.is_none() && ext_id.is_some() {
                    rt.host.exts.ext_entry_meta.get_mut(&i).expect("cached ext meta").ext_id = ext_id;
                }
                non_empty_array(es).then_some(es)
            }
        }
    };
    Ok(SingleModule::Entries(arr.filter(|&a| non_empty_array(a)).map(State::of)))
}

/// Resolve the server/private header entries of a single imported module `module_idx` for `ext`
/// (matching `server_state` / `header_entries` without constructing the full `importedEntries` array).
fn single_module_server_entries<C: Core>(
    rt: &mut Rt<H<C>>, view: usize, i: usize, module_idx: usize,
) -> R<SingleModule> {
    if !realize::extensions_loaded(rt) || !super::file_build() {
        return Ok(SingleModule::Fallback);
    }
    let Some(name) = persistent_ext_name(rt, i)? else {
        return Ok(SingleModule::Fallback);
    };
    let module = Name((view >> 1) as u32);
    let requested = if view & 1 == 1 { OLeanLevel::Private } else { OLeanLevel::Server };
    let srcs = &imported(rt, module)?.srcs;
    let Some(&(src, data)) = srcs.get(module_idx) else {
        return Ok(SingleModule::OutOfRange);
    };
    let part = data.map(|main| if main == OLeanLevel::Private { main } else { requested });
    let es = match src {
        Src::Image(img) => {
            let img = img as usize;
            if let Some(part) = part {
                let cold = if is_cold_entry_ext(&name) {
                    rt.host.im.cold_olean_for(img, &name)
                } else {
                    None
                };
                let root = match cold {
                    Some(cold) => cold[part as usize].root(),
                    None => rt.host.im.olean(img).map_err(|e| lean_rt::interp::Trap(e.to_string()))?[part as usize].root(),
                };
                let index = rt.host.exts.server_images.entry(root.addr()).or_insert_with(|| {
                    Images::index_entries(root.field(lean_rt::region::module_data::ENTRIES))
                });
                index.get(name.as_ref()).copied()
            } else {
                ir_entries(rt, img, &name).map(Persistent::get)
            }
        }
        Src::Build(_, id) => match part {
            Some(part) => {
                if is_cold_entry_ext(&name)
                    && let Some(es) = module_cold_entries_opt(rt, id, part, &name)
                {
                    es
                } else {
                    ensure_module_entries_by_id(rt, id);
                    rt.host.exts.artifacts.ext_names.get(&name)
                        .and_then(|ext_id| rt.host.exts.artifacts.module_entries.get(&id)
                            .and_then(|entries| lookup_entry_part(&entries[part as usize], ext_id)))
                        .or_else(|| (name.as_ref() == "Lean.IR.declMapExt").then(|| module_ir_entries_by_id(rt, id, &name)).flatten())
                }
            }
            None => module_ir_entries_by_id(rt, id, &name),
        },
    };
    Ok(SingleModule::Entries(es.filter(|&a| non_empty_array(a)).map(State::of)))
}

/// Whether `version` may hold local modifications for extension `ext` beyond the empty imported local map.
/// Like [`may_have_local_ext_state`], but ignores read-only `base` entries so unmodified extensions that
/// were merely read (never written via `carry` / records / version state) still count as unmodified.
fn may_have_modified_ext_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, version: usize) -> R<bool> {
    let i = ext_idx(ext);
    if !rt.host.exts.checked_views.is_empty()
        || !rt.host.exts.frozen_lsp_versions.is_empty()
        || pending_records(rt, i)
    {
        return Ok(true);
    }
    sync_version(rt, version)?;
    let scope = realize::extension_scope(rt, version);
    let frozen = version & (1 << 63) != 0;
    if version != 0
        && (!frozen || rt.host.exts.realizations.active() != scope)
        && realize::version_state(rt, version, i).is_some()
    {
        return Ok(true);
    }
    if scope != 0 && (frozen || rt.host.exts.realizations.active() != scope) {
        return Ok(true);
    }
    Ok(false)
}

#[allow(dead_code)]
fn may_have_local_ext_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, version: usize) -> R<bool> {
    let i = ext_idx(ext);
    if !rt.host.exts.checked_views.is_empty()
        || !rt.host.exts.frozen_lsp_versions.is_empty()
        || pending_records(rt, i)
        || rt.host.exts.base.contains_key(&i)
    {
        return Ok(true);
    }
    sync_version(rt, version)?;
    let scope = realize::extension_scope(rt, version);
    let frozen = version & (1 << 63) != 0;
    if version != 0
        && (!frozen || rt.host.exts.realizations.active() != scope)
        && realize::version_state(rt, version, i).is_some()
    {
        return Ok(true);
    }
    if scope != 0 && (frozen || rt.host.exts.realizations.active() != scope) {
        return Ok(true);
    }
    Ok(false)
}

fn state_from_array<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, exts: Ref<'_>) -> R<State> {
    match exts.external_word() {
        // The IR states of the environment's context, by its module (`frozen_kernel`).
        Some((K_IR_EXTS, id)) => {
            let module = realize::context_module(rt, id);
            ir_state(rt, module, ext)
        }
        Some((K_SERVER_EXTS, data)) => server_state(rt, ext, data),
        _ => state(rt, ext, exts_version(exts)?),
    }
}

/// Environments created by Lean code store their own extension states in Lean arrays.
pub(super) fn lean_states(exts: Ref<'_>) -> bool {
    !exts.is_scalar() && exts.tag() == ARRAY
}

/// The states a completed task returns have no surrounding environment to select.
fn engine_extension_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, exts: Ref<'_>) -> R<Obj> {
    if let Some(ver) = exts.external::<Version>()
        && let Some(obj) = with_env_state_fast(rt, ext, ver.get().index, None, |r| r.to_owned())
    {
        return Ok(obj);
    }
    Ok(state_from_array(rt, ext, exts)?.into_obj())
}

lean_rt::prim! {
    /// `getStateImpl (σ) (inst : @& Inhabited σ) (ext : @&) (exts : @&)`.
    fn get_state_impl[C: Core](rt: H<C>, _sigma: Erased, inst: Ref, ext: Ref, exts: Ref) -> Obj {
        if lean_states(exts) {
            return rt.fallback_fn((Erased, inst, ext, exts));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        engine_extension_state(rt, ext, exts)
    }
}

/// Materialize handles in an extension version retained by a realization result.
pub(crate) fn own_extension_version<C: Core>(rt: &mut Rt<H<C>>, objects: &mut super::handles::Objects, ext: Ref<'_>) -> R<()> {
    let version = exts_version(ext)?;
    if version == 0 || version & (1 << 63) != 0 || objects.owned_versions.contains_key(&version)
        || !objects.versions.insert(version) { return Ok(()); }
    let mut states = rt.host.exts.versions[version - 1].clone();
    let result = (|| {
        for (index, state) in rt.host.exts.versions[version - 1].clone() {
            // A state another owned version shares, or a live published base/pinned state, is lasting already.
            if objects.owned_states.contains(&state.addr())
                || rt.host.exts.base.get(&index).is_some_and(|b| b.addr() == state.addr())
                || rt.host.exts.pinned_catch_ups.get(&index).is_some_and(|c| c.caught_up.addr() == state.addr())
            {
                continue;
            }
            let state = objects.copy_published(rt, state.ref_handle())?;
            objects.owned_states.insert(state.borrow().addr());
            states.insert(index, State::from(state));
        }
        rt.host.exts.versions[version - 1] = states;
        Ok(())
    })();
    objects.versions.remove(&version);
    if result.is_ok() { objects.owned_versions.insert(version, State::of(ext)); }
    result
}

/// A new version of the states `exts` with extension `ext`'s state `s` (owned).
fn set_version<C: Core>(rt: &mut Rt<H<C>>, exts: Ref<'_>, ext: Ref<'_>, s: Obj) -> R<Obj> {
    let mode = ext.field(2);
    if !mode.is_scalar() || mode.unbox() == 0 { rt.host.exts.checked_extensions.insert(ext_idx(ext)); }
    let v = exts_version(exts)?;
    sync_version(rt, v)?;
    let scope = realize::extension_scope(rt, v);
    let mut m = if v == 0 || v & (1 << 63) != 0 { ExtensionStates::default() } else { rt.host.exts.versions[v - 1].clone() };
    m.insert(ext_idx(ext), State::from(s));
    Ok(rt.host.exts.push_version(m, scope))
}

/// Set an owned extension array, reusing a unique version as Lean's `Array.set` does.
fn set_owned_version<C: Core>(rt: &mut Rt<H<C>>, exts: Obj, ext: Ref<'_>, s: Obj) -> R<Obj> {
    let v = exts_version(exts.borrow())?;
    if v != 0 && v & (1 << 63) == 0 && exts.is_exclusive() {
        let mode = ext.field(2);
        if !mode.is_scalar() || mode.unbox() == 0 { rt.host.exts.checked_extensions.insert(ext_idx(ext)); }
        rt.host.exts.versions[v - 1].insert(ext_idx(ext), State::from(s));
        return Ok(exts);
    }
    set_version(rt, exts.borrow(), ext, s)
}

/// Whether reading `env_ext : EnvExtension` while `env.isRecordingDeps` is set triggers Lean's `panicUnrecordedRead`.
#[inline(always)]
fn env_ext_unrecorded_disallowed(env_ext: Ref<'_>, gen_recorded: bool) -> bool {
    // `EnvExtension`: field 5 is `genIdx? : Option Nat`, scalar `(6, 0)` is `logWrites : Bool`.
    if !env_ext.field(5).is_scalar() { !gen_recorded } else { env_ext.scalar_field::<u8>(6, 0) == 0 }
}

/// The asynchronous constant's own or inherited task in `EnvExtension.getStateUnsafe`.
/// `None` selects the private base's states, with the environment's layers and epoch.
fn async_extension_task<C: Core>(
    rt: &mut Rt<H<C>>, env: Env<'_>, mode: Ref<'_>, name: Obj<lean::Name>,
) -> R<Option<Obj>> {
    let level = usize::from(env.exporting());
    let base = env.get().field(0).field(level).downcast::<lean::KernelEnvironment>().map_err(Trap)?;
    if lean_rt::calls::const_map_contains(rt, base.constants(), name.borrow())? {
        return Ok(None);
    }
    let aconsts = env.get().field(3).field(level);
    let branch_is_async = mode.scalar_field::<u8>(0, 0) != 0;
    let found = lean_rt::calls::async_consts_find(rt, aconsts, name.borrow())?;
    if let Some(c) = found.borrow().get() {
        let task = c.field(1);
        let realized = c.scalar_field::<u8>(3, 0) != 0;
        if !branch_is_async && !realized { return Ok(None); }
        if !task.is_scalar() { return Ok(Some(task.field(0).to_owned())); }
        if branch_is_async { return Ok(None); }
    }
    let found = lean_rt::calls::async_consts_find_parent(rt, aconsts.to_owned(), name.clone())?;
    if let Some(pair) = found.borrow().get() {
        let c = pair.fst();
        let task = c.field(1);
        let realized = c.scalar_field::<u8>(3, 0) != 0;
        if (branch_is_async || realized) && !task.is_scalar() { return Ok(Some(task.field(0).to_owned())); }
        if !branch_is_async && realized { return Ok(None); }
        // An absent parent is the current branch. A parent without a task also ends the search.
        let Some(parent) = pair.snd().get() else { return Ok(None) };
        let task = parent.field(1);
        return Ok((!task.is_scalar()).then(|| task.field(0).to_owned()));
    }
    let all = lean_rt::calls::task_get(rt, Erased, env.get().field(7).to_owned())?;
    let found = lean_rt::calls::realization_find(rt, all.borrow().downcast().map_err(Trap)?, name.borrow())?;
    let Some(c) = found.borrow().get() else { return Ok(None) };
    let task = c.field(1);
    Ok((!task.is_scalar()).then(|| task.field(0).to_owned()))
}

/// A task may supply either representation, independently of the environment that holds it.
fn task_extension_state<C: Core>(
    rt: &mut Rt<H<C>>, inst: Ref<'_>, ext: Ref<'_>, exts: Ref<'_>,
) -> R<Obj> {
    if lean_states(exts) {
        let idx = ext_idx(ext);
        if idx < exts.array_size() { return Ok(exts.array_get(idx).to_owned()); }
        return lean_rt::calls::env_ext_state_impl(rt, inst, ext.downcast().map_err(Trap)?, exts.downcast().map_err(Trap)?);
    }
    engine_extension_state(rt, ext, exts)
}

/// Select the branch named by an async extension read. A top-level
/// theorem's main branch is the calling environment. Its auxiliaries
/// belong to the branch that elaborated the proof, and a realization
/// supplies its own state for both modes (Environment.getStateUnsafe).
fn proof_extension_state<C: Core>(
    rt: &mut Rt<H<C>>, env: Env<'_>, ext: Ref<'_>, mode: Ref<'_>, decl: Ref<'_>,
) -> R<Option<State>> {
    if mode.is_scalar() || decl.is_scalar() || !env.engine() || !rt.host.has_elab()
        || !rt.host.elab_ref().m.env().has_pending_theorems() { return Ok(None); }
    let n = native_name_ref(&mut rt.host, decl);
    if hidden(rt, env, n) { return Ok(None); }
    let m = &rt.host.elab_ref().m;
    let branch = if let Some(i) = m.branch_installation(n) {
        let i = i as usize;
        (mode.scalar_field::<u8>(0, 0) != 0 && m.env().pending_theorem(i).is_some()).then_some((n, i))
    } else {
        m.proof_parent(n)
            .or_else(|| m.proof_realization(n, false).map(|(parent, i, _)| (parent, i)))
    };
    let Some((parent, i)) = branch else { return Ok(None) };
    if hidden(rt, env, parent) || m.branch_installation(parent) != Some(i as u32)
        || !matches!(m.resolve(parent), Some(Resolved::Indexed { i: j, .. }) if i == j)
    { return Ok(None); }
    super::proof_worker::Owners::demand(rt, parent, false)?;
    let m = &rt.host.elab_ref().m;
    let Some(proof) = m.env().proof_declarations(i) else { return Ok(None) };
    if proof.records.is_empty() || parent != n && m.env().nested_constant(m.st_ref(), i, n, false).is_none()
        && m.proof_realization(n, false).is_none() { return Ok(None); }
    let Some((p, name)) = record_taker(rt, ext_idx(ext))? else { return Ok(None) };
    let mut state = None;
    for raw in &proof.records {
        let rec = crate::record::Record::from_value(&mut rt.elab().m.st().names, raw).map_err(Trap)?;
        if !super::records::record_could_target(&rec, &name) { continue; }
        let (entries, _) = super::records::native(rt, env.get(), &rec)?;
        for entry in entries_of(entries.borrow().erase(), p.ref_handle().field(1)) {
            let previous = match state.take() {
                Some(st) => st,
                None => env_state(rt, ext, exts_version(env.exts())?, env)?,
            };
            let st = rt.apply_obj(p.ref_handle().field(3).to_owned(),
                [previous.ref_handle().field(1).to_owned(), entry.to_owned()])?;
            state = Some(State::from(Obj::ctor(0, [previous.ref_handle().field(0).to_owned(), st], 0)));
        }
    }
    Ok(state)
}

fn get_state_unsafe_in<C: Core>(
    rt: &mut Rt<H<C>>, has_sigma: bool, inst: Ref, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj, gen_recorded: u8,
) -> R<Obj> {
    let checked_env = Env::of(env.borrow())?;
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    // Lean's lookup of an `async` extension's state for a declaration ends at the environment's own states unless an
    // asynchronous constant of its collection reports states of its own: none of those the engine makes does.
    let reported = !async_mode.is_scalar() && !async_consts::reports_no_states(checked_env);
    let unrecorded = checked_env.is_recording_deps() && env_ext_unrecorded_disallowed(ext, gen_recorded != 0);
    // The compiled async lookup continues through the collections even for an anonymous name.
    // The states it selects may be external, so dispatch on their representation after the lookup.
    // An unrecorded read returns from panicUnrecordedRead before inspecting any states.
    if unrecorded || (!reported && lean_states(checked_env.exts())) {
        return if has_sigma {
            rt.fallback_fn((Erased, inst, ext, env, async_mode, async_decl, gen_recorded))
        } else {
            rt.fallback_fn((inst, ext, env, async_mode, async_decl, gen_recorded))
        };
    }
    if !async_mode.is_scalar() && !async_decl.borrow().is_scalar() && checked_env.engine() {
        let decl_name = super::syntax::native_name_ref(&mut rt.host, async_decl.borrow());
        if let Some(real_exts) = rt.host.realization_exts.get(&decl_name).cloned()
            && !rt.elab().command.dropped_realized.contains(&decl_name)
            && rt.elab().m.find(decl_name).is_some()
        {
            return task_extension_state(rt, inst, ext, real_exts.borrow());
        }
    }
    if reported {
        let name = async_decl.clone().downcast().map_err(Trap)?;
        if let Some(task) = async_extension_task(rt, checked_env, async_mode, name)? {
            let exts = lean_rt::calls::task_get(rt, Erased, task)?;
            return task_extension_state(rt, inst, ext, exts.borrow());
        }
        let exts = checked_env.exts();
        if exts.external::<Version>().is_none() {
            return task_extension_state(rt, inst, ext, exts);
        }
    }
    let checked = async_mode.is_scalar() && async_mode.unbox() == 0;
    if let Some(state) = proof_extension_state(rt, checked_env, ext, async_mode, async_decl.borrow())? {
        return Ok(state.into_obj());
    }
    let v = if checked { checked_exts_version(rt, env.borrow())? } else { exts_version(checked_env.exts())? };
    let retired_epoch = checked_env.engine().then(|| checked_env.epoch());
    // A read that selects other record layers takes the slow path, which selects them.
    if !super::layers::selects_for_read(rt, checked_env) && let Some(obj) = with_env_state_fast(rt, ext, v, retired_epoch, |r| r.to_owned()) {
        return Ok(obj);
    }
    let s = env_state(rt, ext, v, checked_env)?;
    Ok(s.into_obj())
}

lean_rt::prim! {
    /// `getStateUnsafe (σ) (inst : @&) (ext : @&) (env) (asyncMode : @&) (asyncDecl) (genRecorded)`: the state in the
    /// environment's extension states, whatever the extension's async mode.
    fn get_state_unsafe[C: Core](rt: H<C>, _sigma: Erased, inst: Ref, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj, gen_recorded: u8) -> Obj {
        get_state_unsafe_in(rt, true, inst, ext, env, async_mode, async_decl, gen_recorded)
    }
}

lean_rt::prim! {
    /// `getStateUnsafe._redArg (inst : @&) (ext : @&) (env) (asyncMode : @&) (asyncDecl) (genRecorded)`.
    fn get_state_unsafe_red_arg[C: Core](rt: H<C>, inst: Ref, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj, gen_recorded: u8) -> Obj {
        get_state_unsafe_in(rt, false, inst, ext, env, async_mode, async_decl, gen_recorded)
    }
}

fn reverse_field_lookup_names<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, field: &str) -> R<Option<Vec<Name>>> {
    if !env.engine() {
        return Ok(None);
    }
    if field.starts_with('_') {
        return Ok(Some(Vec::new()));
    }
    realize::with_environment(rt, env, |rt| {
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let consts = env.constants();
        let mut matches: Vec<Name> = {
            let m = &rt.elab().m;
            let names = &m.st_ref().names;
            let Some(sym) = names.find_sym(field) else {
                return Ok(Some(Vec::new()));
            };
            let mut candidates = Vec::new();
            for id in 1..names.len() as u32 {
                let n = Name(id);
                if names.part(n) == crate::name::Part::Str(sym) && !names.is_internal(n) {
                    candidates.push(n);
                }
            }
            candidates
        };
        matches.retain(|&n| {
            if let Some(ci) = retired_constant(rt, consts, n, false) {
                return ci.is_some();
            }
            if rt.host.exts.hidden_at(consts, n) {
                return false;
            }
            let viewing = rt.elab().m.suspend_branch_view();
            let present = rt.elab().m.contains_kernel(n);
            rt.elab().m.resume_branch_view(viewing);
            present
        });
        {
            let names = &rt.elab().m.st_ref().names;
            matches.sort_by(|&a, &b| crate::level::name_cmp(names, a, b));
        }
        Ok(Some(matches))
    })
}

lean_rt::prim! {
    /// `_private.Lean.Elab.App.0.Lean.Elab.Term.reverseFieldLookup (env) (fieldName)`:
    /// non-internal constants in `env.constants` whose last component is `.str _ fieldName`,
    /// sorted by `Name.lt`, without materializing `SMap.map₁` (`imported_constant_map`).
    fn reverse_field_lookup[C: Core](rt: H<C>, env: Obj, field_name: Obj) -> Obj {
        let field = field_name.borrow().str().to_owned();
        let Some(matches) = reverse_field_lookup_names(rt, Env::of(env.borrow())?, &field)? else {
            return rt.fallback_fn((env, field_name));
        };
        let items: Vec<Obj> = matches.into_iter().map(|n| super::syntax::lean_name_owned(&mut rt.host, n).erase()).collect();
        Ok(Obj::array(items.into_iter()))
    }
}

lean_rt::prim! {
    /// `Leap.throwDottedNoExpectedType (id : Name) : MetaM Unit`:
    /// same diagnostic, hint, suggestions, and `lean.invalidDottedIdent` error tag as
    /// `LeapMeta.lean`, computing `suggestions` without materializing `SMap.map₁` (`imported_constant_map`).
    fn throw_dotted_no_expected_type[C: Core](
        rt: H<C>,
        id: Obj,
        meta_context: Ref,
        meta_state: Ref,
        core_context: Ref,
        core_state: Ref,
        _w: Erased,
    ) -> Obj {
        if id.borrow().is_scalar() || id.borrow().tag() != 1 {
            return rt.fallback_fn((id, meta_context, meta_state, core_context, core_state, _w));
        }
        let field = id.borrow().field(1).str().to_owned();
        let env = core_state.cell(rt).field(0).to_owned();
        let Some(suggestions) = reverse_field_lookup_names(rt, Env::of(env.borrow())?, &field)? else {
            return rt.fallback_fn((id, meta_context, meta_state, core_context, core_state, _w));
        };
        drop(env);

        let mut parts = vec![
            Obj::ctor(0, [Obj::string("Invalid dotted identifier notation: The expected type of `.")], 0),
            Obj::ctor(4, [id], 0),
            Obj::ctor(0, [Obj::string("` could not be determined")], 0),
        ];

        if !suggestions.is_empty() {
            let header_parts = if suggestions.len() == 1 {
                let first = super::syntax::lean_name_owned(&mut rt.host, suggestions[0]).erase();
                vec![
                    Obj::ctor(0, [Obj::string("Using `")], 0),
                    Obj::ctor(3, [first], 0),
                    Obj::ctor(0, [Obj::string("` would be unambiguous:")], 0),
                ]
            } else {
                vec![Obj::ctor(0, [Obj::string("Using one of these would be unambiguous:")], 0)]
            };
            let header_native = Obj::ctor(7, [Obj::array(header_parts.into_iter())], 0);
            let to_msg_id = super::fun(rt, "Leap.NativeMsg.toMessageData");
            let to_msg: lean_rt::typed::Fun<(Obj, Ref, Ref, Ref, Ref, Erased), Obj> = rt.typed_fn(to_msg_id);
            let header_res = rt.call_fn(to_msg, (header_native, meta_context, meta_state, core_context, core_state, Erased))?;
            if header_res.borrow().tag() != 0 {
                return Ok(header_res);
            }
            let header_msg = header_res.borrow().field(0).to_owned();

            let ident_name = rt.elab().n("ident");
            let ident_kind = super::syntax::lean_name_owned(&mut rt.host, ident_name).erase();
            let mk_ident_id = super::fun(rt, "Lean.mkIdent");
            let mk_ident: lean_rt::typed::Fun<(Obj,), Obj> = rt.typed_fn(mk_ident_id);
            let hint_sugg_id = super::fun(rt, "Leap.nativeHintSuggestion");
            let hint_sugg: lean_rt::typed::Fun<(Obj, Obj, Obj, Obj, Obj, u8, Obj), Obj> = rt.typed_fn(hint_sugg_id);
            let mut sugg_objs = Vec::with_capacity(suggestions.len());
            for name in suggestions {
                let lean_n = super::syntax::lean_name_owned(&mut rt.host, name).erase();
                let ident_stx = rt.call_fn(mk_ident, (lean_n.borrow().to_owned(),))?;
                let replacement = Obj::ctor(0, [ident_kind.borrow().to_owned(), ident_stx], 0);
                let label = Obj::ctor(1, [lean_n], 0);
                let sugg = rt.call_fn(hint_sugg, (
                    replacement,
                    Obj::scalar(0),
                    Obj::scalar(0),
                    Obj::scalar(0),
                    label,
                    0u8,
                    Obj::scalar(0),
                ))?;
                sugg_objs.push(sugg);
            }
            let sugg_arr = Obj::array(sugg_objs.into_iter());
            let md_hint_id = super::fun(rt, "Lean.MessageData.hint");
            let md_hint: lean_rt::typed::Fun<(Obj, Ref, Obj, Obj, u8, Ref, Ref, Erased), Obj> = rt.typed_fn(md_hint_id);
            let hint_res = rt.call_fn(md_hint, (
                header_msg,
                sugg_arr.borrow(),
                Obj::scalar(0),
                Obj::scalar(0),
                0u8,
                core_context,
                core_state,
                Erased,
            ))?;
            if hint_res.borrow().tag() != 0 {
                return Ok(hint_res);
            }
            let hint_msg = hint_res.borrow().field(0).to_owned();
            parts.push(Obj::ctor(16, [hint_msg], 0));
        }

        let err_name = rt.elab().n("lean.invalidDottedIdent._namedError");
        let err_tag = super::syntax::lean_name_owned(&mut rt.host, err_name).erase();
        let body = Obj::ctor(7, [Obj::array(parts.into_iter())], 0);
        let tagged = Obj::ctor(10, [err_tag, body], 0);
        let throw_data_id = super::fun(rt, "Leap.throwData");
        let throw_data: lean_rt::typed::Fun<(Obj, Ref, Ref, Ref, Ref, Erased), Obj> = rt.typed_fn(throw_data_id);
        rt.call_fn(throw_data, (tagged, meta_context, meta_state, core_context, core_state, Erased))
    }
}

/// Direct read of an extension's raw `EnvExtension` state without intermediate `State` clones or
/// `state_of` bookkeeping on the common path.
#[inline]
fn with_env_state_fast<C: Core, T>(
    rt: &mut Rt<H<C>>, ext_base: Ref<'_>, mut v: usize, retired_epoch: Option<usize>,
    f: impl FnOnce(Ref<'_>) -> T,
) -> Option<T> {
    let i = ext_idx(ext_base);
    {
        let exts = &rt.host.exts;
        while v != 0 && !exts.checked_views.is_empty() {
            if let Some(&viewed) = exts.checked_views.get(&v) {
                if exts.checked_extensions.contains(&i) {
                    v = viewed;
                } else {
                    let s = exts.import_states.get(&i)?;
                    return Some(f(s.ref_handle()));
                }
            } else {
                break;
            }
        }
        if v & (1 << 63) != 0
            || (v != 0 && !exts.frozen_lsp_versions.is_empty() && exts.frozen_lsp_versions.contains(&v))
        {
            return None;
        }
        if v != 0 {
            let scope = exts.version_scopes[v - 1];
            let active = exts.realizations.active();
            if let Some(s) = exts.versions[v - 1].get(&i) {
                if scope == active
                    && exts.version_records[v - 1].earliest < super::record_revision()
                    && exts.version_records[v - 1].of(i) < super::record_revision()
                {
                    return None;
                }
                return Some(f(s.ref_handle()));
            }
            if scope != 0 && scope != active {
                return None;
            }
        }
        if exts.needs_scope_catch_up(i) {
            return None;
        }
    }
    if pending_records(rt, i) {
        return None;
    }
    let exts = &rt.host.exts;
    let s = exts.base.get(&i)?;
    if let Some(epoch) = retired_epoch
        && !exts.retired.is_empty()
        && exts.applied.contains_key(&i)
    {
        let (from, made, view) = exts.retired_views.get(&(i, epoch))?;
        if *from == *s && *made == exts.retired_revision {
            return Some(f(view.ref_handle()));
        }
        return None;
    }
    Some(f(s.ref_handle()))
}

/// Direct read of a persistent or simple persistent extension's payload without intermediate `State` clones.
#[inline]
fn with_persistent_state_fast<C: Core, T>(
    rt: &mut Rt<H<C>>, ext_base: Ref<'_>, v: usize, env: Env<'_>, simple: bool,
    f: impl FnOnce(Ref<'_>) -> T,
) -> Option<T> {
    // A read that selects other record layers takes the slow path, which selects them.
    if super::layers::selects_for_read(rt, env) { return None; }
    let retired_epoch = env.engine().then(|| env.epoch());
    with_env_state_fast(rt, ext_base, v, retired_epoch, |s| {
        let r = s.field(1);
        f(if simple { r.field(1) } else { r })
    })
}

#[inline]
fn persistent_state_fast<C: Core>(
    rt: &mut Rt<H<C>>, ext_base: Ref<'_>, v: usize, env: Env<'_>, simple: bool,
) -> Option<Obj> {
    with_persistent_state_fast(rt, ext_base, v, env, simple, |r| r.to_owned())
}

/// `PersistentEnvExtension.getState._redArg`'s state of the persistent extension `ext` in `env` read in `async_mode`:
/// the persistent state's payload, at this environment version.
#[inline(always)]
fn persistent_state_raw<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, async_mode: Ref<'_>) -> R<State> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let checked = async_mode.is_scalar() && async_mode.unbox() == 0;
    let v = if checked { checked_exts_version(rt, env.get())? } else { exts_version(env.exts())? };
    env_state(rt, ext.field(0), v, env)
}

/// Read `PersistentEnvExtension.getState` using the extension's own default `asyncMode`
/// (`ext.toEnvExtension.asyncMode`), matching `PersistentEnvExtension.getState` and `ScopedEnvExtension.getState`.
pub(super) fn persistent_state_default_in<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>) -> R<Obj> {
    let async_mode = ext.field(0).field(2);
    persistent_state_in(rt, ext, env, async_mode)
}

pub(super) fn persistent_state_in<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, async_mode: Ref<'_>) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let checked = async_mode.is_scalar() && async_mode.unbox() == 0;
    let v = if checked { checked_exts_version(rt, env.get())? } else { exts_version(env.exts())? };
    let ext_base = ext.field(0);
    if let Some(val) = persistent_state_fast(rt, ext_base, v, env, false) {
        return Ok(val);
    }
    let s = env_state(rt, ext_base, v, env)?;
    Ok(s.ref_handle().field(1).to_owned())
}

lean_rt::prim! {
    fn persistent_state[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj, gen_recorded: u8) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let reported = !async_mode.is_scalar() && !async_consts::reports_no_states(checked_env);
        let unrecorded = checked_env.is_recording_deps() && env_ext_unrecorded_disallowed(ext.field(0), gen_recorded != 0);
        if reported || unrecorded || lean_states(checked_env.exts()) {
            return rt.fallback_fn((inst, ext, env, async_mode, async_decl, gen_recorded));
        }
        if let Some(state) = proof_extension_state(rt, checked_env, ext.field(0), async_mode, async_decl.borrow())? {
            return Ok(state.ref_handle().field(1).to_owned());
        }
        persistent_state_in(rt, ext, checked_env, async_mode)
    }
}

/// Apply `f` to `SimplePersistentEnvExtension.getState`'s borrowed state of `ext` in `env` read in `async_mode`,
/// without cloning the intermediate pair or state object.
#[inline(always)]
pub(super) fn with_simple_state<C: Core, T>(
    rt: &mut Rt<H<C>>,
    ext: Ref<'_>,
    env: Env<'_>,
    async_mode: Ref<'_>,
    f: impl FnOnce(Ref<'_>) -> R<T>,
) -> R<T> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let checked = async_mode.is_scalar() && async_mode.unbox() == 0;
    let v = if checked { checked_exts_version(rt, env.get())? } else { exts_version(env.exts())? };
    let ext_base = ext.field(0);
    let mut f = Some(f);
    if let Some(res) = with_persistent_state_fast(rt, ext_base, v, env, true, |val| f.take().unwrap()(val)) {
        return res;
    }
    let s = env_state(rt, ext_base, v, env)?;
    f.take().unwrap()(s.ref_handle().field(1).field(1))
}

/// `SimplePersistentEnvExtension.getState`'s state of `ext` in `env` read in `async_mode`,
/// when the engine's states hold it.
pub(super) fn simple_state_of<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, async_mode: Ref<'_>) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let checked = async_mode.is_scalar() && async_mode.unbox() == 0;
    let v = if checked { checked_exts_version(rt, env.get())? } else { exts_version(env.exts())? };
    let ext_base = ext.field(0);
    if let Some(val) = persistent_state_fast(rt, ext_base, v, env, true) {
        return Ok(val);
    }
    let s = env_state(rt, ext_base, v, env)?;
    Ok(s.ref_handle().field(1).field(1).to_owned())
}

lean_rt::prim! {
    /// `SimplePersistentEnvExtension.getState._redArg`: the state.
    fn simple_state[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Obj, async_mode: Ref, async_decl: Obj) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let reported = !async_mode.is_scalar() && !async_consts::reports_no_states(checked_env);
        let unrecorded = checked_env.is_recording_deps() && env_ext_unrecorded_disallowed(ext.field(0), false);
        if reported || unrecorded || lean_states(checked_env.exts()) {
            return rt.fallback_fn((inst, ext, env, async_mode, async_decl));
        }
        if let Some(state) = proof_extension_state(rt, checked_env, ext.field(0), async_mode, async_decl.borrow())? {
            return Ok(state.ref_handle().field(1).field(1).to_owned());
        }
        simple_state_of(rt, ext, checked_env, async_mode)
    }
}

lean_rt::prim! {
    /// `PersistentEnvExtension.getModuleEntries._redArg`: O(1) single-module lookup without building
    /// `importedEntries` across every imported module.
    fn get_module_entries[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Ref, m: Ref, level: u8) -> Obj {
        let checked = Env::resolve(rt, env)?;
        let exts = if level == 0 { checked.exts() } else { checked.get().field(1) };
        if lean_states(exts) {
            return rt.fallback_fn((inst, ext, env, m, level));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        if checked.engine() && m.is_scalar() && super::file_build() {
            let module_idx = m.unbox();
            let server_view = (level != 0).then(|| exts.external_word()).flatten().and_then(|(k, v)| (k == K_SERVER_EXTS).then_some(v));
            let ei = ext_idx(ext.field(0));
            let res = realize::with_environment(rt, checked, |rt| {
                if let Some(view) = server_view {
                    single_module_server_entries(rt, view, ei, module_idx)
                } else {
                    let current = rt.elab().module;
                    single_module_decl_entries(rt, current, ei, module_idx)
                }
            })?;
            match res {
                SingleModule::Entries(Some(s)) => return Ok(s.into_obj()),
                SingleModule::Entries(None) => return Ok(empty_array().to_owned()),
                SingleModule::Fallback | SingleModule::OutOfRange => {}
            }
        }
        // Lean 4.37 marks `EnvExtension.getStateImpl` `@[inline]`, so `getModuleEntries._redArg`
        // indexes `exts` as a Lean `Array` directly and cannot run via `fallback_fn` on our
        // external extension state representation.
        let s = state_from_array(rt, ext.field(0), exts)?;
        let imported_entries = s.ref_handle().field(0);
        if let Some(idx) = m.is_scalar().then(|| m.unbox())
            && idx < imported_entries.array_size()
        {
            return Ok(imported_entries.array_get(idx).to_owned());
        }
        Ok(empty_array().to_owned())
    }
}

lean_rt::prim! {
    /// `PersistentEnvExtension.getModuleIREntries._redArg`: O(1) single-module IR entry lookup without
    /// building `irBaseExts` across every imported module.
    fn get_module_ir_entries[C: Core](rt: H<C>, inst: Obj, ext: Ref, env: Ref, m: Ref) -> Obj {
        let checked = Env::resolve(rt, env)?;
        let ir_exts = checked.kernel().field(4);
        if lean_states(ir_exts) {
            return rt.fallback_fn((inst, ext, env, m));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let active_scope = checked.scope() == 0 || rt.host.exts.realizations.active() == checked.scope();
        if checked.engine()
            && active_scope
            && m.is_scalar()
            && super::file_build()
            && ir_exts.external_word() == Some((K_IR_EXTS, checked.scope()))
        {
            let module_idx = m.unbox();
            let ext_base = ext.field(0);
            let res = realize::with_environment(rt, checked, |rt| -> R<Option<Ref<'static>>> {
                let current = rt.elab().module;
                match single_module_imported_entries(rt, current, ext_base, module_idx)? {
                    Some((ir_arr, _)) => Ok(Some(ir_arr.unwrap_or_else(empty_array))),
                    None => Ok(None),
                }
            })?;
            if let Some(arr) = res {
                return Ok(arr.to_owned());
            }
        }
        // Lean 4.37 marks `EnvExtension.getStateImpl` `@[inline]` into `getModuleIREntries._redArg`.
        let s = state_from_array(rt, ext.field(0), ir_exts)?;
        let imported_entries = s.ref_handle().field(0);
        if let Some(idx) = m.is_scalar().then(|| m.unbox())
            && idx < imported_entries.array_size()
        {
            return Ok(imported_entries.array_get(idx).to_owned());
        }
        Ok(empty_array().to_owned())
    }
}

#[derive(Clone, Copy)]
#[repr(u8)]
enum DeclarationKeys { Names = 0, SortedPairs = 1, OrderedPairs = 2 }

const DECL_ENTRY_MEMO_BITS: u32 = 12;

struct DeclEntryMemoSlot {
    name: State,
    ext_and_keys: usize,
    result: Option<Constant>,
}

/// Bounded direct-mapped per-module memo of imported `declaration_entry` lookups (`(name, ext_idx, keys)`).
/// Indexed by address hash; a colliding insert evicts the previous slot, and `filled` tracks occupied slots for O(filled) clear.
#[derive(Default)]
struct DeclEntryMemo {
    slots: Box<[Option<DeclEntryMemoSlot>]>,
    filled: Vec<u32>,
}

impl DeclEntryMemo {
    #[inline(always)]
    fn slot(name: Ref<'_>, ext_and_keys: usize) -> usize {
        (name.addr() ^ ext_and_keys.wrapping_mul(0x517c_c1b7_2722_0a95))
            .wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (usize::BITS - DECL_ENTRY_MEMO_BITS)
    }

    #[inline(always)]
    fn get(&self, name: Ref<'_>, ext_and_keys: usize) -> Option<Option<&Constant>> {
        if self.slots.is_empty() {
            return None;
        }
        let e = self.slots[Self::slot(name, ext_and_keys)].as_ref()?;
        (e.name.ref_handle().same(name) && e.ext_and_keys == ext_and_keys).then_some(e.result.as_ref())
    }

    fn insert(&mut self, name: Ref<'_>, ext_and_keys: usize, result: Option<Constant>) {
        if self.slots.is_empty() {
            self.slots = (0..(1 << DECL_ENTRY_MEMO_BITS)).map(|_| None).collect();
        }
        let i = Self::slot(name, ext_and_keys);
        let entry = DeclEntryMemoSlot { name: State::of(name), ext_and_keys, result };
        if self.slots[i].replace(entry).is_none() {
            self.filled.push(i as u32);
        }
    }

    fn clear(&mut self) {
        for i in std::mem::take(&mut self.filled) {
            self.slots[i as usize] = None;
        }
    }
}

/// Imported declaration extensions search the declaring module's immutable entries in their export order.
/// Where a declaration query on an engine environment finds its answer: in the declaring import's entries, or, for a
/// declaration no import declares (`getModuleIdxFor?` is none), in the extension's state.
enum Lookup { Imported(Option<Constant>), Local, Lean }

fn search_declaration_entries_opt(entries: Ref<'_>, name: Ref<'_>, keys: DeclarationKeys) -> Option<Constant> {
    let n = entries.array_size();
    if n == 0 { return None; }
    if matches!(keys, DeclarationKeys::OrderedPairs) {
        for j in 0..n {
            let entry = entries.array_get(j);
            if lean_rt::name::eq_any(entry.field(0), name) {
                return Some(Constant::of(entry));
            }
        }
        return None;
    }
    // Array.binSearchAux uses inclusive endpoints, including its choice among equal keys.
    let name_typed = name.downcast::<lean::Name>().expect("a Lean.Name");
    let nh = lean_rt::name::hash(name_typed);
    let (mut lo, mut hi) = (0, n - 1);
    loop {
        let mid = lo + (hi - lo) / 2;
        let entry = entries.array_get(mid);
        let key = if matches!(keys, DeclarationKeys::Names) { entry } else { entry.field(0) };
        let ord = if key.same(name) {
            std::cmp::Ordering::Equal
        } else {
            match name_raw_hash(key).cmp(&nh) {
                std::cmp::Ordering::Equal => {
                    lean_rt::name::quick_cmp_same_hash(key.downcast::<lean::Name>().expect("a Lean.Name"), name_typed)
                }
                ord => ord,
            }
        };
        match ord {
            std::cmp::Ordering::Less => {
                if mid == hi { return None; }
                lo = mid + 1;
            }
            std::cmp::Ordering::Greater => {
                if mid == lo { return None; }
                hi = mid - 1;
            }
            std::cmp::Ordering::Equal => return Some(Constant::of(entry)),
        }
    }
}

fn search_declaration_entries(entries: Ref<'_>, name: Ref<'_>, keys: DeclarationKeys) -> Lookup {
    Lookup::Imported(search_declaration_entries_opt(entries, name, keys))
}

fn declaration_entry<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, name: Ref<'_>, level: u64, keys: DeclarationKeys) -> R<Lookup> {
    if !env.engine() { return Ok(Lookup::Lean); }
    let exts = if level == 0 { env.exts() } else { env.get().field(1) };
    if level == 0 && !lean_states(exts) {
        let module = rt.elab().module;
        let ei = ext_idx(ext.field(0));
        if rt.host.exts.decl_entries_mod != Some(module) {
            rt.host.exts.clear_decl_entries_cache();
            rt.host.exts.decl_entries_mod = Some(module);
        }
        let use_memo = super::file_build() && realize::extensions_loaded(rt);
        let memo_key = (ei << 2) | (keys as usize);
        if use_memo {
            let exts_state = &mut rt.host.exts;
            if exts_state.decl_entry_memo_valid(module) {
                if let Some(cached) = exts_state.decl_entries_memo.get(name, memo_key) {
                    return Ok(Lookup::Imported(cached.cloned()));
                }
            } else {
                exts_state.reset_decl_entry_memo(module);
            }
        }
        let Some(i) = lean_module_idx(rt, name)? else { return Ok(Lookup::Local); };
        if let Some(cached) = rt.host.exts.decl_entries_cache.get(&(ei, i)) {
            let entry = cached.as_ref().and_then(|arr| search_declaration_entries_opt(arr.ref_handle(), name, keys));
            if use_memo {
                rt.host.exts.insert_decl_entry_memo(module, name, memo_key, entry.clone());
            }
            return Ok(Lookup::Imported(entry));
        }
        match single_module_decl_entries(rt, module, ei, i)? {
            SingleModule::Entries(opt) => {
                let entry = opt.as_ref().and_then(|arr| search_declaration_entries_opt(arr.ref_handle(), name, keys));
                rt.host.exts.decl_entries_cache.insert((ei, i), opt);
                if use_memo {
                    rt.host.exts.insert_decl_entry_memo(module, name, memo_key, entry.clone());
                }
                return Ok(Lookup::Imported(entry));
            }
            SingleModule::OutOfRange => return Ok(Lookup::Lean),
            SingleModule::Fallback => {}
        }
    }
    let Some(i) = lean_module_idx(rt, name)? else { return Ok(Lookup::Local); };
    let s = state_from_array(rt, ext.field(0), exts)?;
    let modules = s.ref_handle().field(0);
    if i >= modules.array_size() { return Ok(Lookup::Lean); }
    Ok(search_declaration_entries(modules.array_get(i), name, keys))
}

/// The state of the persistent extension `ext` (borrowed) in `env` (borrowed) read in `async_mode` (borrowed), as
/// `PersistentEnvExtension.getState` reads it, when the engine's states hold it; `None` leaves the read to Lean.
fn local_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, async_mode: Ref<'_>) -> R<Option<State>> {
    if !async_mode.is_scalar() || lean_states(env.exts()) { return Ok(None); }
    Ok(Some(State::from(persistent_state_in(rt, ext, env, async_mode)?)))
}

/// The value of `key` (borrowed) in a `NameMap` or `NameSet` (borrowed): the size-balanced tree `(size, key, value,
/// left, right)` in `Name.quickCmp` order.
#[inline(always)]
fn name_raw_hash(n: Ref<'_>) -> u64 {
    if n.is_scalar() { 1723 } else { n.scalar_field::<u64>(2, 0) }
}

fn name_raw_eq(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        if a.same(b) { return true; }
        if a.is_scalar() || b.is_scalar() { return false; }
        if a.scalar_field::<u64>(2, 0) != b.scalar_field::<u64>(2, 0) { return false; }
        let ta = a.obj_tag();
        if ta != b.obj_tag() { return false; }
        match ta {
            1 => {
                if a.field(1).bytes() != b.field(1).bytes() { return false; }
            }
            2 => {
                let (Ok(an), Ok(bn)) = (a.field(1).downcast::<lean_rt::view::Nat>(), b.field(1).downcast::<lean_rt::view::Nat>()) else {
                    return false;
                };
                if !an.eq(bn) { return false; }
            }
            _ => return false,
        }
        a = a.field(0);
        b = b.field(0);
    }
}

fn phm_name_contains(mut node: Ref<'_>, key: Ref<'_>, mut hash: u64) -> bool {
    loop {
        match node.obj_tag() {
            0 => {
                let es = node.field(0);
                let idx = (hash & 31) as usize;
                if idx >= es.array_size() { return false; }
                let entry = es.array_get(idx);
                if entry.is_scalar() { return false; }
                match entry.obj_tag() {
                    0 => return name_raw_eq(key, entry.field(0)),
                    1 => {
                        node = entry.field(0);
                        hash >>= 5;
                    }
                    _ => return false,
                }
            }
            1 => {
                let ks = node.field(0);
                for i in 0..ks.array_size() {
                    if name_raw_eq(key, ks.array_get(i)) { return true; }
                }
                return false;
            }
            _ => return false,
        }
    }
}

fn parser_trie_contains(mut node: Ref<'_>, bytes: &[u8]) -> bool {
    for &b in bytes {
        match node.obj_tag() {
            0 => return false,
            1 => {
                if node.scalar_field::<u8>(2, 0) != b { return false; }
                node = node.field(1);
            }
            2 => {
                let ks = node.field(1).scalar_array().1;
                let Some(idx) = ks.iter().position(|&x| x == b) else { return false };
                let children = node.field(2);
                if idx >= children.array_size() { return false; }
                node = children.array_get(idx);
            }
            _ => return false,
        }
    }
    !node.field(0).is_scalar()
}

fn name_tree_find<'a>(mut tree: Ref<'a>, key: Ref<'_>) -> Option<Ref<'a>> {
    let key_typed = key.downcast::<lean::Name>().expect("a Lean.Name");
    let kh = lean_rt::name::hash(key_typed);
    while !tree.is_scalar() {
        let node_key = tree.field(1);
        let ord = if key.same(node_key) {
            std::cmp::Ordering::Equal
        } else {
            match kh.cmp(&name_raw_hash(node_key)) {
                std::cmp::Ordering::Equal => {
                    lean_rt::name::quick_cmp_same_hash(key_typed, node_key.downcast::<lean::Name>().expect("a Lean.Name"))
                }
                ord => ord,
            }
        };
        match ord {
            std::cmp::Ordering::Less => tree = tree.field(3),
            std::cmp::Ordering::Greater => tree = tree.field(4),
            std::cmp::Ordering::Equal => return Some(tree.field(2)),
        }
    }
    None
}

/// The async mode an extension (`PersistentEnvExtension`, borrowed) reads its state in by default.
fn default_async_mode(ext: Ref<'_>) -> Ref<'_> {
    ext.field(0).field(2)
}

/// Whether a declaration extension (whose `addImportedFn` produces an empty local map/set in file builds)
/// has no local modifications in `env` at `async_mode`, avoiding `build_state` / `lean_entries`.
fn local_decl_state_empty<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, async_mode: Ref<'_>) -> R<bool> {
    if !async_mode.is_scalar() { return Ok(false); }
    let mode = async_mode.unbox();
    if !super::file_build() || !realize::extensions_loaded(rt) || !rt.host.exts.retired.is_empty() {
        return Ok(false);
    }
    let raw_exts = env.exts();
    if lean_states(raw_exts) {
        return Ok(false);
    }
    let v = if mode == 0 {
        let exts = checked_exts(rt, env.get())?;
        exts_version(exts.borrow())?
    } else {
        exts_version(raw_exts)?
    };
    let env_ext = ext.field(0);
    if may_have_local_ext_state(rt, env_ext, v)? {
        return Ok(false);
    }
    let i = ext_idx(env_ext);
    if let Some((p, _)) = record_taker(rt, i)? {
        let bucket = ext_record_bucket_for(rt, i, p.ref_handle());
        let module = rt.elab().module;
        if rt.host.exts.record_module.as_ref().is_none_or(|(name, _)| *name != module) {
            let name = rt.elab().m.st_ref().names.display(module);
            rt.host.exts.record_module = Some((module, name));
        }
        let mod_name = &rt.host.exts.record_module.as_ref().expect("current module").1;
        if super::last_record_for_bucket(mod_name, bucket) > 0 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `find?` of `name` in a local `NameMap` read by `map` from the extension's state, as an `Option`.
fn local_find<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, name: Ref<'_>, async_mode: Ref<'_>, map: impl for<'s> FnOnce(Ref<'s>) -> Ref<'s>) -> R<Option<Obj>> {
    if env.is_recording_deps() && env_ext_unrecorded_disallowed(ext.field(0), false) {
        return Ok(None);
    }
    if local_decl_state_empty(rt, ext, env, async_mode)? {
        return Ok(Some(Obj::scalar(0)));
    }
    let Some(state) = local_state(rt, ext, Env::of(env.get())?, async_mode)? else { return Ok(None) };
    Ok(Some(match name_tree_find(map(state.ref_handle()), name) {
        Some(value) => some_obj(value.to_owned()),
        None => Obj::scalar(0),
    }))
}

/// `contains` of `name` in a local `NameMap` or `NameSet` read by `set` from the extension's state.
fn local_contains<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, name: Ref<'_>, async_mode: Ref<'_>, set: impl for<'s> FnOnce(Ref<'s>) -> Ref<'s>) -> R<Option<u64>> {
    if env.is_recording_deps() && env_ext_unrecorded_disallowed(ext.field(0), false) {
        return Ok(None);
    }
    if local_decl_state_empty(rt, ext, env, async_mode)? {
        return Ok(Some(0));
    }
    let Some(state) = local_state(rt, ext, Env::of(env.get())?, async_mode)? else { return Ok(None) };
    Ok(Some(name_tree_find(set(state.ref_handle()), name).is_some() as u64))
}

/// A read-only query of the environment `env` (borrowed) about `name` (borrowed) in extension `ext`: in a frozen
/// realization context other than the running one, answered once (`Scopes::keep_query`) instead of forking the
/// context's elaborator again, when the extension states it reads are the context's frozen ones: a version made
/// on top of them changes in place while its object is exclusive. In another branch of the module being elaborated,
/// whose imports are the module's, `imported` answers from the imported entries without entering the branch (Lean
/// code's `addDecl` in `withoutModifyingEnv`, as `evalExpr` compiles, makes such a branch for each query of the
/// compiler); only a name the branch declares itself needs its context. `checked` is the checked environment's
/// version the query also reads (0 for none).
#[allow(clippy::too_many_arguments)]
fn kept_query<C: Core, A: Answer>(rt: &mut Rt<H<C>>, env: Env<'_>, kind: u8, ext: Ref<'_>, name: Ref<'_>, extra: u64, checked: usize,
    imported: impl FnOnce(&mut Rt<H<C>>) -> R<Option<A>>, f: impl FnOnce(&mut Rt<H<C>>) -> R<A>) -> R<A> {
    if !env.engine() { return f(rt); }
    let id = env.scope();
    if id == 0 || rt.host.exts.realizations.active() == id { return f(rt); }
    let version = exts_version(env.exts())?;
    let frozen = |v: usize| v & (1 << 63) != 0;
    if !frozen(version) || checked != 0 && !frozen(checked) {
        if realize::context_module(rt, id) == rt.elab().module && let Some(v) = imported(rt)? {
            return Ok(v);
        }
        return realize::with_query_scope(rt, env, f);
    }
    let n = super::syntax::native_name_ref(&mut rt.host, name).0;
    let key = (id, env.epoch(), version, checked, env.exporting(), kind, ext.addr(), n, extra);
    if let Some(v) = rt.host.exts.realizations.query(key) {
        return Ok(A::of_kept(v));
    }
    let v = realize::with_query_scope(rt, env, f)?;
    rt.host.exts.realizations.keep_query(key, v.kept());
    Ok(v)
}

/// A kept query's answer ([`kept_query`]): a word, or an owned Lean object.
trait Answer: Sized {
    fn kept(&self) -> realize::Kept;
    fn of_kept(kept: realize::Kept) -> Self;
}

impl Answer for u64 {
    fn kept(&self) -> realize::Kept { realize::Kept::Word(*self) }
    fn of_kept(kept: realize::Kept) -> Self {
        match kept { realize::Kept::Word(w) => w, realize::Kept::Object(_) => unreachable!("a word query's answer") }
    }
}

impl Answer for Obj {
    fn kept(&self) -> realize::Kept { realize::Kept::Object(State::of(self.borrow())) }
    fn of_kept(kept: realize::Kept) -> Self {
        match kept { realize::Kept::Object(o) => o.into_obj(), realize::Kept::Word(_) => unreachable!("an object query's answer") }
    }
}

/// Whether the imported entries of `ext` (borrowed) in `env` (borrowed) hold `name` (borrowed), for an imported
/// name; `None` for a name the environment declares itself or reads from Lean's state.
fn imported_contains<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, name: Ref<'_>, keys: DeclarationKeys) -> R<Option<u64>> {
    Ok(match declaration_entry(rt, ext, env, name, 0, keys)? {
        Lookup::Imported(found) => Some(found.is_some() as u64),
        Lookup::Local | Lookup::Lean => None,
    })
}

/// The value of an entry `(name, value)` as `some value`, owned.
fn entry_value(entry: &Constant) -> Obj {
    some_obj(entry.ref_handle().field(1).to_owned())
}

/// The value the imported entries of `ext` (borrowed) in `env` (borrowed) give `name` (borrowed) (`Option`, owned),
/// for an imported name; `None` for a name the environment declares itself or reads from Lean's state.
fn imported_value<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, env: Env<'_>, name: Ref<'_>, level: u64, keys: DeclarationKeys) -> R<Option<Obj>> {
    Ok(match declaration_entry(rt, ext, env, name, level, keys)? {
        Lookup::Imported(Some(entry)) => Some(entry_value(&entry)),
        Lookup::Imported(None) => Some(Obj::scalar(0)),
        Lookup::Local | Lookup::Lean => None,
    })
}

/// Look up `name` in `MapDeclarationExtension` `ext` at `checked_env` (level 0, default async mode).
/// Returns `Ok(Some(opt_val))` when answered natively (where `opt_val` is Lean `Option α`), or `Ok(None)` when Lean fallback is needed.
pub(super) fn map_decl_ext_find<C: Core>(
    rt: &mut Rt<H<C>>,
    ext: Ref<'_>,
    checked_env: Env<'_>,
    name: Ref<'_>,
) -> R<Option<Obj>> {
    let async_mode = default_async_mode(ext);
    match declaration_entry(rt, ext, checked_env, name, 0, DeclarationKeys::SortedPairs)? {
        Lookup::Imported(Some(entry)) => Ok(Some(entry_value(&entry))),
        Lookup::Imported(None) => Ok(Some(Obj::scalar(0))),
        Lookup::Local => local_find(rt, ext, checked_env, name, async_mode, |s| s),
        Lookup::Lean => Ok(None),
    }
}

lean_rt::prim! {
    /// `MapDeclarationExtension.find?._redArg (ext : @&) (env) (declName) (asyncMode : @&) (level)`.
    fn map_declaration_find[C: Core](rt: H<C>, ext: Ref, env: Obj, name: Obj, async_mode: Ref, level: u8) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let (env, name) = (env.borrow(), name.borrow());
        kept_query(rt, checked_env, 0, ext, name, level as u64, 0,
            |rt| imported_value(rt, ext, checked_env, name, level as u64, DeclarationKeys::SortedPairs), |rt| {
            match declaration_entry(rt, ext, checked_env, name, level as u64, DeclarationKeys::SortedPairs)? {
                Lookup::Imported(Some(entry)) => Ok(entry_value(&entry)),
                Lookup::Imported(None) => Ok(Obj::scalar(0)),
                Lookup::Local => match local_find(rt, ext, checked_env, name, async_mode, |s| s)? {
                    Some(r) => Ok(r),
                    None => rt.fallback_lent((ext, env, name, async_mode, level)),
                },
                Lookup::Lean => rt.fallback_lent((ext, env, name, async_mode, level)),
            }
        })
    }
}

lean_rt::prim! {
    /// `EnumAttributes.getValue._redArg (inst) (attr) (env) (declName)`.
    fn enum_attributes_get_value[C: Core](rt: H<C>, inst: Obj, attr: Obj, env: Obj, name: Obj) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let (inst, attr, env, name) = (inst.borrow(), attr.borrow(), env.borrow(), name.borrow());
        let ext = attr.field(1);
        let async_mode = default_async_mode(ext);
        kept_query(rt, checked_env, 5, attr, name, 0, 0,
            |rt| imported_value(rt, ext, checked_env, name, 0, DeclarationKeys::SortedPairs), |rt| {
            match declaration_entry(rt, ext, checked_env, name, 0, DeclarationKeys::SortedPairs)? {
                Lookup::Imported(Some(entry)) => Ok(entry_value(&entry)),
                Lookup::Imported(None) => Ok(Obj::scalar(0)),
                Lookup::Local => match local_find(rt, ext, checked_env, name, async_mode, |s| s)? {
                    Some(r) => Ok(r),
                    None => rt.fallback_lent((inst, attr, env, name)),
                },
                Lookup::Lean => rt.fallback_lent((inst, attr, env, name)),
            }
        })
    }
}

lean_rt::prim! {
    /// `MapDeclarationExtension.contains._redArg (ext : @&) (env) (declName) (asyncMode : @&)`.
    fn map_declaration_contains[C: Core](rt: H<C>, ext: Ref, env: Obj, name: Obj, async_mode: Ref) -> u8 {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let checked = checked_env;
        let (env, name) = (env.borrow(), name.borrow());
        let a = lean_rt::typed::Args::words((ext, env, name, async_mode));
        Ok(kept_query::<_, u64>(rt, checked_env, 1, ext, name, 0, 0,
            |rt| imported_contains(rt, ext, checked_env, name, DeclarationKeys::SortedPairs), |rt| {
            match declaration_entry(rt, ext, checked_env, name, 0, DeclarationKeys::SortedPairs)? {
                Lookup::Imported(found) => Ok(found.is_some() as u64),
                Lookup::Local => match local_contains(rt, ext, checked, name, async_mode, |s| s)? { Some(r) => Ok(r), None => rt.fallback(&a) },
                Lookup::Lean => rt.fallback(&a),
            }
        })? as u8)
    }
}

/// Look up an imported `Lean.Elab.PartialFixpoint.eqnInfoExt` entry for `c` from the module's
/// imported extension entries (sorted pairs). Returns the `PartialFixpoint.EqnInfo` value.
pub(super) fn imported_partial_fixpoint_entry<C: Core>(rt: &mut Rt<H<C>>, c: Name) -> Option<State> {
    let ext = lean_rt::calls::partial_fixpoint_eqn_info_ext(rt).ok()?;
    let module = rt.elab().module;
    let env = environment(rt, module).ok()?;
    let lname = super::syntax::lean_name_owned(&mut rt.host, c);
    match declaration_entry(rt, ext.borrow().erase(), Env::lean(env.ref_handle()), lname.borrow().erase(), 0, DeclarationKeys::SortedPairs).ok()? {
        Lookup::Imported(Some(entry)) => Some(State::of(entry.ref_handle().field(1))),
        _ => None,
    }
}

lean_rt::prim! {
    /// `TagDeclarationExtension.isTagged (ext : @&) (env) (declName) (asyncMode : @&)`.
    fn tag_declaration_contains[C: Core](rt: H<C>, ext: Ref, env: Obj, name: Obj, async_mode: Ref) -> u8 {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let checked = checked_env;
        let (env, name) = (env.borrow(), name.borrow());
        let a = lean_rt::typed::Args::words((ext, env, name, async_mode));
        Ok(kept_query::<_, u64>(rt, checked_env, 2, ext, name, 0, 0,
            |rt| imported_contains(rt, ext, checked_env, name, DeclarationKeys::Names), |rt| {
            // A `SimplePersistentEnvExtension`'s state is `(entries, state)`.
            match declaration_entry(rt, ext, checked_env, name, 0, DeclarationKeys::Names)? {
                Lookup::Imported(found) => Ok(found.is_some() as u64),
                Lookup::Local => match local_contains(rt, ext, checked, name, async_mode, |s| s.field(1))? { Some(r) => Ok(r), None => rt.fallback(&a) },
                Lookup::Lean => rt.fallback(&a),
            }
        })? as u8)
    }
}

lean_rt::prim! {
    /// `TagAttribute.hasTag (attr : @&) (env) (decl)`: imported tags are sorted names; local tags use the extension's
    /// state.
    fn attribute_has_tag[C: Core](rt: H<C>, attr: Ref, env: Obj, name: Obj) -> u8 {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let checked = checked_env;
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        let (env, name, ext) = (env.borrow(), name.borrow(), attr.field(1));
        let a = lean_rt::typed::Args::words((attr, env, name));
        Ok(kept_query::<_, u64>(rt, checked_env, 3, attr, name, 0, 0,
            |rt| imported_contains(rt, ext, checked_env, name, DeclarationKeys::Names), |rt| {
            match declaration_entry(rt, ext, checked_env, name, 0, DeclarationKeys::Names)? {
                Lookup::Imported(found) => Ok(found.is_some() as u64),
                Lookup::Local => match local_contains(rt, ext, checked, name, default_async_mode(ext), |s| s)? { Some(r) => Ok(r), None => rt.fallback(&a) },
                Lookup::Lean => rt.fallback(&a),
            }
        })? as u8)
    }
}

/// `ParametricAttribute.getParamFromExt?`: imported values follow the extension's ordered or sorted export.
fn parametric_attribute_get<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let i = a.len() - 4;
    // The primitive's borrowed arguments: the extension, its order flag, the environment and the name.
    let (Some(ext), Some(env), Some(name)) = (rt.object_arg(a, i), rt.object_arg(a, i + 2), rt.object_arg(a, i + 3)) else {
        return rt.fallback(a);
    };
    let preserve_order = a[i + 1] != 0;
    let keys = if preserve_order { DeclarationKeys::OrderedPairs } else { DeclarationKeys::SortedPairs };
    let checked_env = Env::resolve(rt, env)?;
    let fallback_obj = |rt: &mut Rt<H<C>>| -> R<Obj> {
        let values: Vec<lean_rt::typed::Value> = a.iter().enumerate().map(|(k, &w)| match rt.object_arg(a, k) {
            Some(o) => lean_rt::typed::Value::Obj(o.to_owned()),
            None => lean_rt::typed::Value::Scalar(w),
        }).collect();
        rt.call_ir_values(rt.current(), values)
    };
    kept_query(rt, checked_env, 4, ext, name, preserve_order as u64, 0, |rt| imported_value(rt, ext, checked_env, name, 0, keys), |rt| {
        match declaration_entry(rt, ext, checked_env, name, 0, keys)? {
            Lookup::Imported(Some(entry)) => Ok(entry_value(&entry)),
            Lookup::Imported(None) => Ok(Obj::scalar(0)),
            // The state is `(declarations, values)`.
            Lookup::Local => match local_find(rt, ext, checked_env, name, default_async_mode(ext), |s| s.field(1))? {
                Some(r) => Ok(r), None => fallback_obj(rt),
            },
            Lookup::Lean => fallback_obj(rt),
        }
    }).map(Obj::into_raw).map(|o| o as u64)
}

lean_rt::prim! {
    /// `modifyStateImpl (σ) (ext : @&) (exts) (f)`.
    fn modify_state_impl[C: Core](rt: H<C>, _sigma: Erased, ext: Ref, exts: Obj, f: Obj) -> Obj {
        if lean_states(exts.borrow()) {
            return rt.fallback_fn((Erased, ext, exts, f));
        }
        modify_state(rt, ext, exts, f)
    }
}
/// `modifyStateImpl` of `ext` (borrowed) on `exts` with `f` (both consumed).
fn modify_state<C: Core>(rt: &mut Rt<H<C>>, ext: Ref<'_>, exts: Obj, f: Obj) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Environment);
    let v = exts_version(exts.borrow())?;
    sync_version(rt, v)?;
    // `Array.modify` transfers a unique array's element into the callback. Removing the map entry
    // also lets a unique persistent-map path transfer its state without an extra reference.
    let s = if v != 0 && v & (1 << 63) == 0 && exts.is_exclusive() {
        rt.host.exts.versions[v - 1].remove(&ext_idx(ext))
    } else { None };
    let s = match s { Some(s) => s, None => state(rt, ext, v)? };
    let s2 = {
        let _callback = super::meters::pause();
        rt.apply_obj(f, [s.into_obj()])?
    };
    set_owned_version(rt, exts, ext, s2)
}
lean_rt::prim! {
    /// `setStateImpl (σ) (ext : @&) (exts) (s)`.
    fn set_state_impl[C: Core](rt: H<C>, _sigma: Erased, ext: Ref, exts: Obj, s: Obj) -> Obj {
        if lean_states(exts.borrow()) {
            return rt.fallback_fn((Erased, ext, exts, s));
        }
        let _meter = super::meters::enter(super::meters::Kind::Environment);
        set_owned_version(rt, exts, ext, s)
    }
}

lean_rt::prim! {
    /// `evalConstCore (α) (env : @&) (opts : @&) (constName : @&)`: `Except String α`, the value of a nullary
    /// declaration or the closure of a function, from its IR.
    pub(super) fn eval_const[C: Core](rt: H<C>) for lean_rt::overrides::EnvironmentEvalConstCore => (_alpha, env, _opts, name) -> Obj<lean::Except<lean_rt::view::Str, Any>> {
        result_as(eval_const_at(rt, env, name)?)
    }
}

/// `evalConstCore` of `n` in `env` (both borrowed). Evaluation errors are `Except.error` values;
/// interpreter failures remain traps.
pub(super) fn eval_const_at<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, n: Ref<'_, lean::Name>) -> R<Obj> {
    // The functions it runs take their IR from `env` when the runtime lacks it (`Host::resolve`).
    rt.host.eval_envs.push(State::of(env));
    let r = eval_const_in(rt, env, n);
    rt.host.eval_envs.pop();
    r
}

lean_rt::prim! {
    /// Run the environment's `main` with the shell arguments and return its process exit code.
    pub(super) fn run_main[C: Core](rt: H<C>, env: Ref, _opts: Ref, args: Ref, _w: Erased) -> u32 {
        let main = Obj::<lean_rt::views::Name>::of_str("main");
        rt.host.eval_envs.push(State::of(env));
        let result = run_main_in(rt, env, main.borrow(), args);
        rt.host.eval_envs.pop();
        result
    }
}

/// The module's program run once the module is elaborated, as its executable runs: the module's own initializers
/// (`Leap.runMainModuleInits`; its imports' ran with the runtime), then `main` in the module's environment with the
/// shell arguments `args`. Its process exit code; an initializer's error is an uncaught exception, as the executable
/// reports it.
pub(super) fn run_module_main<C: Core>(rt: &mut Rt<H<C>>, args: &[String], app_path: &str) -> R<u32> {
    let module = rt.elab().module;
    let env = environment(rt, module)?;
    let list = args.iter().rev().fold(Obj::scalar(0), |tail, a| Obj::ctor(1, [Obj::string(a), tail], 0));
    let main = Obj::<lean_rt::views::Name>::of_str("main");
    // The process's standard streams, not those the build's commands set up (`#eval`'s isolated streams), written to
    // the process rather than to the command's messages.
    let streams = rt.io.take_streams();
    let to_process = std::mem::replace(&mut rt.host.console_to_process, true);
    // The program's own executable, which a program that runs itself again (`IO.appPath`) runs.
    let toolchain_app = std::mem::replace(&mut rt.io.app_path, app_path.to_owned());
    rt.host.eval_envs.push(env.clone());
    let result = run_inits_and_main(rt, env.ref_handle(), main.borrow(), list.borrow());
    rt.host.eval_envs.pop();
    rt.host.console_to_process = to_process;
    rt.io.app_path = toolchain_app;
    rt.io.set_streams(streams);
    result
}

fn run_inits_and_main<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, main: Ref<'_, lean::Name>, args: Ref<'_>) -> R<u32> {
    let opts = super::options::header(rt)?;
    let opts = opts.borrow();
    rt.initializing += 1;
    let out = lean_rt::calls::run_main_module_inits(rt, env.to_owned(), opts, Erased);
    rt.initializing -= 1;
    if let Err(error) = out?.into_result() {
        let message = lean_rt::calls::io_error_to_string(rt, error)?;
        eprintln!("uncaught exception: {}", message.borrow().as_str());
        return Ok(1);
    }
    run_main_in(rt, env, main, args)
}

fn run_main_in<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, main: Ref<'_, lean::Name>, args: Ref<'_>) -> R<u32> {
    let value = eval_const_in(rt, env, main)?;
    if value.borrow().tag() == 0 {
        return trap("(interpreter) unknown declaration 'main'");
    }
    let f = rt.fun_id_of(main);
    let arity = rt.arity(f).expect("main's loaded IR");
    let action = value.borrow().field(0).to_owned();
    let result: Obj = match arity {
        1 => rt.apply_obj(action, [Obj::scalar(0)])?,
        2 => rt.apply_obj(action, [args.to_owned(), Obj::scalar(0)])?,
        _ => return trap("invalid arity of 'main'"),
    };
    // As a compiled program's `main` does after the user's: the tasks it left running finish first.
    lean_rt::tasks::finish(rt)?;
    if result.borrow().tag() != 0 {
        let error = result.borrow().field(0).to_owned();
        let message = lean_rt::calls::io_error_to_string(rt, error)?;
        eprintln!("uncaught exception: {}", message.borrow().as_str());
        return Ok(1);
    }
    if lean_rt::calls::main_returns_uint32(rt, env.to_owned())? {
        let status = result.borrow().field(0);
        status.is_scalar().then(|| status.unbox()).and_then(|s| u32::try_from(s).ok())
            .ok_or_else(|| Trap("main returned an invalid UInt32".into()))
    } else {
        Ok(0)
    }
}

/// Give the declarations local to this evaluation their own runtime names
/// (`Leap.scopeIRDecls`). They include a lakefile's definitions in Lake's
/// temporary environment and `#eval`'s `_eval` and its closed terms. Returns
/// the persistent name under which to run `n`.
fn load_reachable<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, n: Ref<'_, lean::Name>) -> R<Ref<'static, lean::Name>> {
    let module = rt.elab().module;
    let module_env = environment(rt, module)?;
    let find = |rt: &mut Rt<H<C>>, env: Ref<'_>, m: Ref<'_, lean::Name>| -> R<Option<Obj<lean::IrDecl>>> {
        let d = lean_rt::calls::find_ir_decl(rt, env.to_owned(), m.to_owned())?;
        Ok(d.borrow().get().map(Ref::to_owned))
    };
    let mut seen: rustc_hash::FxHashSet<u32> = Default::default();
    let mut own: Vec<Obj<lean::IrDecl>> = Vec::new();
    // The runtime's function table keeps the names.
    let n = n.lasting();
    let mut todo = vec![n];
    while let Some(m) = todo.pop() {
        let f = rt.fun_id_of(m);
        if !seen.insert(f) {
            continue;
        }
        let decl = find(rt, env, m)?;
        let changed = decl.as_ref().is_some_and(|d| {
            rt.host.exts.resolved_ir.get(&f).is_some_and(|&prev| prev != d.borrow().addr())
        });
        // An import cannot refer to this evaluation's local declarations. Stop at
        // that edge unless the runtime holds another environment's definition.
        // Look up each direct callee once, whether its code has run yet or not.
        if !changed && !m.same(n) && super::file_build() && is_imported_for_eval(rt, env, m)? {
            continue;
        }
        let scoped = changed || (decl.is_some()
            && !env.same(module_env.ref_handle())
            && build_ir_decl(rt, m.erase()).is_none()
            && find(rt, module_env.ref_handle(), m)?.is_none());
        if !scoped && (rt.fns[f as usize].head.is_some() || !<H<C> as lean_rt::interp::Host>::resolve(rt, f)?) {
            continue;
        }
        if let Some(d) = decl {
            if scoped { own.push(d.clone()); }
            // The names it uses stay: the runtime's function table keeps them.
            let uses = lean_rt::calls::ir_uses(rt, env, d)?.persist();
            todo.extend(uses.iter());
        }
    }
    if own.is_empty() {
        return Ok(n);
    }
    let own: Vec<Ref<'static, lean::IrDecl>> = own.into_iter().map(Obj::persist).collect();
    let key = (rt.fun_id_of(n), own.iter().map(|d| d.addr()).collect::<Vec<_>>());
    if let Some(&scoped) = rt.host.exts.eval_scoped.get(&key) {
        return Ok(scoped);
    }
    let k = rt.host.exts.eval_scopes;
    rt.host.exts.eval_scopes += 1;
    let decls = Obj::<lean_rt::view::Array<lean::IrDecl>>::array_of(own.iter().map(|&d| d.to_owned()));
    let out = lean_rt::calls::scope_ir_decls(rt, Obj::<lean_rt::view::Nat>::small(k), decls, n.to_owned())?.persist();
    let (decls, scoped) = (out.fst(), out.snd());
    for d in decls.iter() {
        rt.add_ir_decl(d);
    }
    rt.refuse_signature_errors();
    rt.host.exts.eval_scoped.insert(key, scoped);
    Ok(scoped)
}
/// A `Except String _` error of `msg`.
fn except_error(msg: &str) -> Obj {
    Obj::ctor(0, [Obj::string(msg)], 0)
}

fn pext_idx_by_name<C: Core>(rt: &mut Rt<H<C>>, target: &str) -> R<Option<usize>> {
    let r = lean_rt::calls::pexts_ref(rt)?;
    let pexts = r.borrow().get_owned().erase();
    let pexts = pexts.borrow();
    for k in 0..pexts.array_size() {
        let p = pexts.array_get(k);
        if name_text(p.field(1)) == target {
            return Ok(Some(ext_idx(p.field(0))));
        }
    }
    Ok(None)
}

fn ordinary_ext_state<C: Core>(rt: &mut Rt<H<C>>, env_obj: Ref<'_>, idx: usize) -> R<Option<Option<State>>> {
    let env = Env::resolve(rt, env_obj)?;
    let exts = env.exts();
    if lean_states(exts) || (!rt.host.exts.retired.is_empty() && rt.host.exts.applied.contains_key(&idx)) {
        return Ok(None);
    }
    let v = exts_version(exts)?;
    if v != 0 {
        if v & (1 << 63) != 0
            || rt.host.exts.checked_views.contains_key(&v)
            || rt.host.exts.frozen_lsp_versions.contains(&v)
            || realize::extension_scope(rt, v) != 0
        {
            return Ok(None);
        }
        if rt.host.exts.versions[v - 1].contains_key(&idx) {
            if rt.host.exts.version_records[v - 1].earliest < super::record_revision()
                && rt.host.exts.version_records[v - 1].of(idx) < super::record_revision()
            {
                sync_version(rt, v)?;
            }
            return Ok(Some(rt.host.exts.versions[v - 1].get(&idx).cloned()));
        }
    }
    if pending_records(rt, idx) {
        return Ok(None);
    }
    Ok(Some(rt.host.exts.base.get(&idx).cloned()))
}

fn ordinary_ext_state_addr<C: Core>(rt: &mut Rt<H<C>>, env_obj: Ref<'_>, idx: usize) -> R<Option<Option<usize>>> {
    Ok(ordinary_ext_state(rt, env_obj, idx)?.map(|s| s.map(|st| st.addr())))
}

/// Whether `n` is not defined locally in `env`'s `Lean.IR.declMapExt` (so an already-imported
/// function can be evaluated directly without `ir_get_sorry_dep` / `load_reachable`).
fn ir_decl_map_allows_direct<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, n: Ref<'_, lean::Name>) -> R<bool> {
    let idx = match rt.host.exts.ir_decl_map_ext_idx {
        Some(i) => i,
        None => {
            let Some(i) = pext_idx_by_name(rt, "Lean.IR.declMapExt")? else { return Ok(false); };
            rt.host.exts.ir_decl_map_ext_idx = Some(i);
            i
        }
    };
    let Some(s_env) = ordinary_ext_state(rt, env, idx)? else { return Ok(false); };
    let base_addr = rt.host.exts.base.get(&idx).map(State::addr);
    if s_env.as_ref().map(State::addr) == base_addr {
        return Ok(true);
    }
    let Some(state) = s_env else { return Ok(false); };
    let rebuild = rt.host.exts.ir_decl_map_cache.as_ref().is_none_or(|(cached, _)| cached.addr() != state.addr());
    if rebuild {
        let payload = state.ref_handle().field(1);
        if payload.is_scalar() || payload.num_objs() < 1 {
            return Ok(false);
        }
        let mut names = lean_rt::name::NameSet::default();
        let mut list = payload.field(0);
        while !list.is_scalar() {
            let decl = list.field(0);
            if decl.is_scalar() || decl.num_objs() < 1 {
                return Ok(false);
            }
            let Ok(dname) = decl.field(0).downcast::<lean::Name>() else {
                return Ok(false);
            };
            names.insert(NameKey::of(dname));
            list = list.field(1);
        }
        rt.host.exts.ir_decl_map_cache = Some((state, names));
    }
    let (_, local_names) = rt.host.exts.ir_decl_map_cache.as_ref().expect("ir_decl_map_cache");
    Ok(!local_names.contains(&NameRef(n)))
}

fn is_regular_init_cached<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, f: u32, n: Ref<'_, lean::Name>) -> R<bool> {
    let idx = match rt.host.exts.regular_init_ext_idx {
        Some(i) => Some(i),
        None => {
            let found = pext_idx_by_name(rt, "Lean.regularInitAttr")?;
            if let Some(i) = found { rt.host.exts.regular_init_ext_idx = Some(i); }
            found
        }
    };
    if let Some(idx) = idx && let Some(addr) = ordinary_ext_state_addr(rt, env, idx)? {
        let cur_addr = rt.host.exts.not_regular_init_key.as_ref().map(|o| o.as_ref().map(State::addr));
        if cur_addr != Some(addr) {
            rt.host.exts.not_regular_init.clear();
            let env_checked = Env::resolve(rt, env)?;
            let v = exts_version(env_checked.exts())?;
            let state = if v == 0 {
                rt.host.exts.base.get(&idx).cloned()
            } else {
                rt.host.exts.versions[v - 1].get(&idx).cloned().or_else(|| rt.host.exts.base.get(&idx).cloned())
            };
            rt.host.exts.not_regular_init_key = Some(state);
        }
        if rt.host.exts.not_regular_init.contains(&f) {
            return Ok(false);
        }
        let is_init = regular_init_fn(rt, env, n)?;
        if !is_init {
            rt.host.exts.not_regular_init.insert(f);
        }
        return Ok(is_init);
    }
    regular_init_fn(rt, env, n)
}

/// Whether `n` is an imported constant of `env`'s module (whose IR comes solely from immutable imports,
/// unaffected by local `Lean.IR.declMapExt` entries).
fn is_imported_for_eval<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, n: Ref<'_, lean::Name>) -> R<bool> {
    if !rt.host.has_elab() || rt.elab().module == Name::ANON {
        return Ok(false);
    }
    let checked = Env::resolve(rt, env)?;
    if !checked.engine() || lean_states(checked.exts()) {
        return Ok(false);
    }
    let id = checked.scope();
    if id != 0 && rt.host.exts.realizations.active() != id && realize::context_module(rt, id) != rt.elab().module {
        return Ok(false);
    }
    Ok(current_module_idx(rt, n.erase(), checked.exporting() && checked.is_module())?.is_some())
}

fn eval_const_in<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, n: Ref<'_, lean::Name>) -> R<Obj> {
    let found_f = rt.find_name(n);
    let direct = super::file_build()
        && (rt.host.exts.lane_mode || found_f.is_none_or(|f| !rt.host.exts.resolved_ir.contains_key(&f)))
        && (is_imported_for_eval(rt, env, n)? || ir_decl_map_allows_direct(rt, env, n)?);
    let f = if direct {
        match found_f {
            Some(f) if rt.fns.has_head(f as usize) => f,
            _ => {
                let n = n.to_owned().persist();
                let f = rt.fun_id_of(n);
                if !rt.fns.has_head(f as usize) {
                    <H<C> as lean_rt::interp::Host>::resolve(rt, f)?;
                }
                f
            }
        }
    } else {
        let dep = lean_rt::calls::ir_get_sorry_dep(rt, env.to_owned(), n.to_owned())?;
        if let Some(culprit) = dep.borrow().get() {
            return Ok(except_error(&format!("cannot evaluate code because '{}' uses 'sorry' and/or contains errors", culprit.to_string())));
        }
        let scoped = load_reachable(rt, env, n)?;
        rt.fun_id_of(scoped)
    };
    if !rt.fns.has_head(f as usize) {
        return Ok(except_error(&format!("unknown declaration '{}' (no IR)", n.to_string())));
    }
    if direct && let Some(culprit) = rt.fns.quick_sorry_dep(f as usize) {
        return Ok(except_error(&format!("cannot evaluate code because '{culprit}' uses 'sorry' and/or contains errors")));
    }
    let v = match rt.arity(f).expect("a function with IR") {
        0 if !rt.inits.contains_key(&f)
            && !(direct
                && rt.host.imported_regular_inits_ready
                && (f as usize) < rt.host.imported_fns_len
                && !rt.host.exts.resolved_ir.contains_key(&f)
                && !rt.host.imported_regular_inits.contains(&f))
            && is_regular_init_cached(rt, env, f, n)? => {
            return Ok(except_error(&format!("cannot evaluate `[init]` declaration '{}' in the same module", n.to_string())));
        }
        0 => {
            // An unboxed result is boxed, as Lean's interpreter boxes it for `evalConst`'s caller.
            let ret = rt.fns.quick_return_type(f as usize);
            match ret {
                Some(t @ (lean_rt::ir::Ty::U8 | lean_rt::ir::Ty::U16 | lean_rt::ir::Ty::U32 | lean_rt::ir::Ty::U64 | lean_rt::ir::Ty::USize | lean_rt::ir::Ty::Float | lean_rt::ir::Ty::Float32)) => {
                    let v = rt.call(f, &[])?;
                    State::adopt(lean_rt::interp::box_scalar(&t, v)).into_obj()
                }
                _ => rt.call_objs(f, Vec::new())?,
            }
        }
        _ => {
            // Isolated evaluations may compile a fresh wrapper under a name the runtime has used before.
            let boxed = super::boxed_function(rt, f)?;
            if !direct && boxed != f {
                let name = rt.fns.imported_name(boxed as usize);
                load_reachable(rt, env, name)?;
            }
            super::closure(rt, boxed)?
        }
    };
    Ok(some_obj(v))
}
/// `runInitAttrForMod` for image `image`, imported as `import` (an `EffectiveImport`, borrowed) into `env` (borrowed)
/// under the options `opts` (borrowed): its regular `[init]` initializers that wait for an import
/// (`MetaHost::pending_inits`), on the first import that reaches it, those of the import's phases (`Leap.initsToRun`),
/// in declaration order. The image counts as run from then on (`Leap.markModInitsRun`), as stock counts a module
/// (`interpretedModInits`): an initializer the phases left out never runs, its declaration uninitialized. `Err`: the
/// `IO.Error` the first failing one threw, which ends the import.
fn run_image_initializers<C: Core>(rt: &mut Rt<H<C>>, image: usize, env: Ref<'_>, opts: Ref<'_, lean::Options>, import: Ref<'_, lean::EffectiveImport>) -> R<Result<(), O>> {
    let Some(inits) = rt.host.pending_inits.remove(&image) else { return Ok(Ok(())) };
    let name = rt.host.im.module_name(image);
    let names = Obj::<lean_rt::view::Array<lean::Name>>::array_of(std::iter::once(name.to_owned()));
    let out = lean_rt::calls::mark_mod_inits_run(rt, names.borrow(), Erased)?;
    super::io_value(rt, out, "the imported modules' initializers")?;
    // `Leap.initsToRun` sets `initRuntime := Elab.inServer.get opts || mod.irPhases != .runtime`, so any
    // non-`.runtime` import (tag != 0) runs every regular initializer unconditionally.
    let runs = if import.ir_phases() != 0 {
        None
    } else {
        let decls = Obj::<lean_rt::view::Array<lean::Name>>::array_of(inits.iter().map(|&f| rt.fns.imported_name(f as usize).to_owned()));
        Some(lean_rt::calls::inits_to_run(rt, env.to_owned(), opts, import, decls)?)
    };
    let mut completed = Vec::new();
    for (k, f) in inits.into_iter().enumerate() {
        if let Some(ref runs) = runs && runs.borrow().get(k).is_none_or(|r| r.unbox() == 0) { continue; }
        if let Err(e) = rt.run_pending_init(f)? {
            return Ok(Err(e.into_raw()));
        }
        completed.push(f);
    }
    std::sync::Arc::make_mut(&mut rt.host.initialized_images).push((image, completed));
    Ok(Ok(()))
}

/// Whether `n` has a regular `[init]` initializer in `env` (borrowed): `getRegularInitFnNameFor?`.
fn regular_init_fn<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, n: Ref<'_, lean::Name>) -> R<bool> {
    let init = lean_rt::calls::regular_init_fn_name_for(rt, env.to_owned(), n.to_owned())?;
    Ok(!init.borrow().is_scalar())
}
/// Snapshot the 4 `ST.Ref`s read by `Lean.Parser.ParserExtension.mkInitial`. Holding owned `Obj`
/// references across `run_initializers` prevents FBIP in-place root reuse so pointer equality is exact.
fn parser_init_refs<C: Core>(rt: &mut Rt<H<C>>) -> [Option<Obj>; 4] {
    const NAMES: [&str; 4] = [
        "Lean.Parser.builtinTokenTable",
        "Lean.Parser.builtinSyntaxNodeKindSetRef",
        "Lean.Parser.builtinParserCategoriesRef",
        "Lean.Parser.parserAliasesRef",
    ];
    NAMES.map(|name| {
        let f = rt.find_str(name)?;
        let r = rt.call_objs(f, Vec::new()).ok()?;
        (r.borrow().object_kind() == lean_rt::obj::ObjKind::Ref).then(|| r.borrow().read_ref_cell(false))
    })
}

/// Refresh `Lean.Parser.parserExtension`'s initial `aliases` in place when `[init]` initializers
/// updated only `Lean.Parser.parserAliasesRef` (e.g. `register_parser_alias`), preserving warmed
/// environment- and alias-independent `ParserPrefix`es while evicting any cached materialized states.
/// Returns `true` if updated in place, or `false` if the caller should drop `scoped_imports[&pi]`.
fn refresh_parser_aliases<C: Core>(rt: &mut Rt<H<C>>, pi: usize, new_aliases: Option<Obj>) -> R<bool> {
    let Some(new_aliases) = new_aliases else { return Ok(false) };
    let Ok(new_aliases) = new_aliases.downcast::<lean::TreeImpl<lean::Name, Any>>() else {
        return Ok(false);
    };
    let Some((old_global, old_scoped, old_template, old_add, old_pure)) =
        rt.host.exts.scoped_imports.get(&pi).and_then(|im| {
            let s0 = im.states.get(&0)?;
            Some((
                s0.global.clone(),
                s0.scoped.clone(),
                im.template.clone(),
                im.global_add.clone(),
                im.pure_closures,
            ))
        })
    else {
        return Ok(true);
    };
    let Ok(old_st) = old_global.ref_handle().downcast::<lean::ParserExtensionState>() else {
        return Ok(false);
    };
    let new_global = Obj::<lean::ParserExtensionState>::new(
        old_st.tokens().to_owned(),
        old_st.kinds().to_owned(),
        old_st.categories().to_owned(),
        new_aliases,
    ).erase();
    let t = old_template.ref_handle();
    let mut new_head = t.field(0).field(0).copy_ctor();
    new_head.set(0, new_global.clone());
    let new_stack = Obj::ctor(1, [new_head, t.field(0).field(1).to_owned()], 0);
    let mut new_template = t.copy_ctor();
    new_template.set(0, new_stack);

    let new_global_pure = realize::is_immutable_graph(rt, new_global.borrow());
    let new_pure = if !new_global_pure {
        false
    } else if old_pure {
        true
    } else if let Some(descr) = scoped_descr(rt, pi)? {
        let active = new_template.borrow().field(0).field(0).field(1);
        realize::is_immutable_graph(rt, old_scoped.ref_handle())
            && realize::is_immutable_graph(rt, active)
            && realize::is_immutable_graph(rt, old_add.ref_handle())
            && realize::is_immutable_graph(rt, descr.ref_handle().field(6))
    } else {
        false
    };

    if let Some(imports) = rt.host.exts.scoped_imports.get_mut(&pi) {
        imports.template = State::from(new_template);
        imports.pure_closures = new_pure;
        imports.states.clear();
        imports.states.insert(0, ScopedPrefix {
            global: State::from(new_global),
            scoped: old_scoped,
            deferred: State::from(Obj::scalar(0)),
        });
        imports.finalized.clear();
        imports.published_layer = None;
    }
    Ok(true)
}

/// Lean's `runInitAttrs` on module `module`'s environment: `runInitAttrForMod` for each module of its import closure
/// in import order, an image's regular initializers that wait for an import ([`run_image_initializers`]) or a build
/// module's (`Leap.runModuleInits`, each `[init]` declaration at most once in the process); the images of the startup
/// roots' closure ran theirs when the runtime started (`STARTUP_ROOTS`), as stock's executable runs those of the
/// modules it links. What the initializers register (extensions, attributes) is in the states computed afterwards.
/// `Err`: the `IO.Error` an initializer threw, owned, as `importModules`' error.
pub fn run_initializers<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<Result<(), O>> {
    let env_root = environment(rt, module)?;
    let (header, srcs) = {
        let i = imported(rt, module)?;
        (i.header.clone(), i.srcs.clone())
    };
    let waiting = |rt: &Rt<H<C>>, src: &Src| match src {
        Src::Image(i) => rt.host.pending_inits.contains_key(&(*i as usize)),
        Src::Build(_, id) => !rt.host.exts.artifacts.ran_build_inits.contains(id) && rt.host.exts.artifacts.build_has_regular_init.get(id).copied().unwrap_or(true),
    };
    if !srcs.iter().any(|(src, _)| waiting(rt, src)) {
        return Ok(Ok(()));
    }
    let opts = super::options::header(rt)?;
    let opts = opts.borrow();
    let modules = header.ref_handle().downcast::<lean::EnvironmentHeader>().map_err(Trap)?.modules();
    let registered = registered_extensions(rt)?;
    let parser_refs_before = parser_init_refs(rt);
    rt.initializing += 1;
    let r = (|| {
        for (k, (src, _)) in srcs.iter().enumerate() {
            if !waiting(rt, src) {
                continue;
            }
            let m = modules.get(k).ok_or_else(|| Trap("missing effective import".into()))?;
            if let Src::Image(i) = src {
                let res = run_image_initializers(rt, *i as usize, env_root.ref_handle(), opts, m);
                if let Err(e) = res? {
                    return Ok(Err(e));
                }
                continue;
            }
            let idx = Obj::<lean_rt::view::Nat>::small(k);
            let out = lean_rt::calls::run_module_inits(rt, env_root.clone().into_obj(), opts, m, idx.borrow(), Erased)?;
            // `EST.Out.ok ()` or `EST.Out.error e`.
            if let Some(err) = out.borrow().error() {
                return Ok(Err(err.to_owned().into_raw()));
            }
            // Only record full completion when `mod.irPhases != .runtime`, so a later `meta` or `inServer`
            // import of the same build module still runs any runtime-phase initializers skipped here.
            if let Src::Build(_, id) = src && m.ir_phases() != 0 {
                rt.host.exts.artifacts.ran_build_inits.insert(*id);
            }
        }
        Ok(Ok(()))
    })();
    rt.initializing -= 1;
    // Extensions the initializers registered (`registerSimpleScopedEnvExtension`, `register_simp_attr`'s simp and
    // simproc sets) are recorded, decoded and layered as those registered at startup.
    if registered_extensions(rt)? != registered {
        rt.host.record_exts = None;
        rt.host.exts.decoded = None;
        rt.host.exts.scoped_descrs = None;
        rt.host.exts.summary_merge_fns = None;
        rt.host.exts.record_takers.clear();
    }
    // `updateEnvAttributes`: the attributes they registered join `attributeExtension`'s state, which its
    // `addImportedFn` takes from `attributeMapRef`.
    let p = lean_rt::calls::attribute_extension(rt)?;
    let i = ext_idx(p.borrow().erase().field(0));
    // Lean 4.37: `ParserExtension.mkInitial` captures the 4 builtin/alias refs above. `ParserPrefix`
    // depends only on the first 3 refs (`tokens`, `kinds`, `categories`); `aliases` is supplied at
    // materialization time. Refresh `aliases` in place (preserving warmed `parser_prefixes`) when only
    // `parserAliasesRef` changed, and drop `scoped_imports[&pi]` when any of the first 3 refs changed.
    let parser_refs_after = parser_init_refs(rt);
    let same_ref = |a: &Option<Obj>, b: &Option<Obj>| matches!((a, b), (Some(x), Some(y)) if x.borrow().same(y.borrow()));
    let parser_base_changed = parser_refs_before[..3].iter().zip(&parser_refs_after[..3]).any(|(a, b)| !same_ref(a, b));
    let parser_aliases_changed = !same_ref(&parser_refs_before[3], &parser_refs_after[3]);
    let parser_refs_changed = parser_base_changed || parser_aliases_changed;
    let parser_i = parser_refs_changed.then_some(rt.host.exts.parser_ext_idx).flatten();
    if let Some(pi) = parser_i {
        if parser_base_changed || !refresh_parser_aliases(rt, pi, parser_refs_after[3].clone())? {
            rt.host.exts.scoped_imports.remove(&pi);
        }
        rt.host.exts.lane_scoped_finalized.retain(|&(j, _), _| j != pi);
        rt.host.exts.lane_published_layer.remove(&pi);
    }
    if rt.host.exts.lane_mode {
        rt.host.exts.lane_invalidated_deps.insert(i);
        rt.host.exts.lane_dependency_states.retain(|&(_, j), _| j != i && Some(j) != parser_i);
        if let Some(pi) = parser_i {
            rt.host.exts.lane_invalidated_deps.insert(pi);
        }
    } else {
        rt.host.exts.dependency_states.retain(|&(_, j), _| j != i && Some(j) != parser_i);
    }
    rt.host.exts.imported_states.retain(|&(_, j), _| j != i && Some(j) != parser_i);
    forget_states(rt);
    rt.host.exts.realizations.finish_initializers(module);
    r
}

/// If `decl` is an imported parser declaration with a `Lean.Parser.parserExtension` `OLeanEntry.parser`
/// in its defining module, return its `firstTokens` without evaluating `decl` (matching Lean 4.37's
/// `ParserExtension.mkLazyImportedParser`).
pub(super) fn imported_parser_first_tokens<C: Core>(
    rt: &mut Rt<H<C>>,
    decl: Name,
) -> R<Option<crate::parse::engine::First>> {
    // Use `defining_module_of` rather than `module_of`: in the zygote right after `enter_module_for_restore`,
    // `Elab::module` is `Name::ANON` while `modules.current` still points to the just-restored module; warming
    // that module's parsers in the zygote must still keep them lazy instead of evaluating them eagerly.
    let Some(owner) = rt.elab().m.defining_module_of(decl) else {
        return Ok(None);
    };
    let current = rt.elab().module;
    if owner == current {
        return Ok(None);
    }
    let src_opt = if current != Name::ANON
        && let Ok(imp) = imported(rt, current)
    {
        imp.by_native_module.get(&owner).copied().and_then(|k| {
            let (src, level) = imp.srcs[k];
            level.map(|lvl| (src, lvl == OLeanLevel::Private))
        })
    } else {
        let owner_str = rt.elab().m.st_ref().names.display(owner);
        if let Some(&id) = rt.host.exts.artifacts.module_names.ids.get(owner_str.as_str()) {
            Some((Src::Build(owner, id), true))
        } else if let Some(&i) = rt.host.exts.module_indices.get(owner_str.as_str()) {
            Some((Src::Image(i as u32), true))
        } else {
            None
        }
    };
    let mut arrays: smallvec::SmallVec<[Ref<'static>; 2]> = smallvec::SmallVec::new();
    match src_opt {
        Some((Src::Image(i), private)) => {
            let table = image_entry_table(rt, "Lean.Parser.parserExtension")?;
            if private {
                if let Some(a) = table.get(i as usize, true) {
                    arrays.push(a.get());
                }
            }
            if let Some(a) = table.get(i as usize, false) {
                arrays.push(a.get());
            }
        }
        Some((Src::Build(_, id), private)) => {
            if private {
                let es = module_entries(rt, id, true, "Lean.Parser.parserExtension");
                if es.array_size() > 0 {
                    arrays.push(es);
                }
            }
            let es = module_entries(rt, id, false, "Lean.Parser.parserExtension");
            if es.array_size() > 0 {
                arrays.push(es);
            }
        }
        None => return Ok(None),
    }
    if arrays.is_empty() {
        return Ok(None);
    }
    let target = super::syntax::lean_name_owned(&mut rt.host, decl);
    let target_ref = target.borrow();
    for arr in arrays {
        for idx in 0..arr.array_size() {
            let Ok(scoped) = arr.array_get(idx).downcast::<lean::ScopedEntry<lean::ParserOLeanEntry>>() else {
                continue;
            };
            let entry = match scoped.view() {
                lean::ScopedEntryView::Global(g) => g.field0(),
                lean::ScopedEntryView::Scoped(s) => s.field1(),
            };
            if let lean::ParserOLeanEntryView::Parser(p) = entry.view()
                && lean_rt::name::eq(p.decl_name(), target_ref)
            {
                let names = |l: Ref<'_, lean_rt::view::List<lean_rt::view::Str>>| {
                    l.iter()
                        .map(|t| crate::parse::tokens::TokenStr::new(t.as_str()))
                        .collect::<Vec<_>>()
                };
                let first = match p.first_tokens().view() {
                    lean::FirstTokensView::Epsilon => crate::parse::engine::First::Epsilon,
                    lean::FirstTokensView::Unknown => crate::parse::engine::First::Unknown,
                    lean::FirstTokensView::Tokens(t) => crate::parse::engine::First::Tokens(names(t.field0())),
                    lean::FirstTokensView::OptTokens(t) => crate::parse::engine::First::Opt(names(t.field0())),
                };
                return Ok(Some(first));
            }
        }
    }
    Ok(None)
}

/// First non-empty extension name in a stock `.olean`'s private `ModuleData.entries` that is not yet registered in
/// `persistentEnvExtensionsRef`, or `None` when every non-empty extension in `data` is already registered.
pub(super) fn first_unregistered_stock_ext<C: Core>(
    rt: &mut Rt<H<C>>, data: Ref<'_, lean::ModuleData>,
) -> R<Option<String>> {
    let count = registered_extensions(rt)?;
    if rt.host.exts.registered_ext_names_cache.0 != count {
        let names = extension_names(rt)?.into_values().collect();
        rt.host.exts.registered_ext_names_cache = (count, names);
    }
    let known = &rt.host.exts.registered_ext_names_cache.1;
    for pair in data.entries().iter() {
        if pair.snd().len() == 0 {
            continue;
        }
        let name = lean_rt::name::to_string(pair.fst());
        if !known.contains(&name) {
            return Ok(Some(name));
        }
    }
    Ok(None)
}

/// The names of the registered persistent extensions by extension index.
pub(super) fn extension_names<C: Core>(rt: &mut Rt<H<C>>) -> R<FxHashMap<usize, String>> {
    let r = lean_rt::calls::pexts_ref(rt)?;
    let exts = r.borrow().get_owned().erase();
    let exts = exts.borrow();
    Ok((0..exts.array_size()).map(|k| {
        let p = exts.array_get(k);
        (ext_idx(p.field(0)), name_text(p.field(1)))
    }).collect())
}

/// How many persistent extensions are registered (`persistentEnvExtensionsRef`).
fn registered_extensions<C: Core>(rt: &mut Rt<H<C>>) -> R<usize> {
    let r = lean_rt::calls::pexts_ref(rt)?;
    Ok(r.borrow().get_owned().erase().borrow().array_size())
}

lean_rt::prim! {
    fn register_persistent_extension[C: Core](rt: H<C>) for lean_rt::overrides::RegisterPersistentExtension =>
        (descr, w) -> Obj<lean::EstOut<Any, Any, lean::PersistentEnvExtension<Any, Any, Any>>>
    {
        lean_rt::calls::register_persistent_extension(rt, descr, w)
    }
}

lean_rt::prim! {
    /// `runInit (env) (opts) (decl initDecl)`: run `initDecl`, an `IO` action, its IR from `env`, and keep its value
    /// as `decl`'s.
    pub(super) fn run_init[C: Core](rt: H<C>) for lean_rt::overrides::RunInit => (env, _opts, decl, init, _w) -> Obj<lean::EstOut<Any, Any, Any>> {
        run_init_in(rt, env, decl, init)
    }
}

fn run_init_in<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, decl: Ref<'_, lean::Name>, init: Ref<'_, lean::Name>) -> R<Obj<lean::EstOut<Any, Any, Any>>> {
    rt.host.eval_envs.push(State::of(env));
    let r = (|| {
        let mut fs = [0; 2];
        for (k, n) in [decl, init].into_iter().enumerate() {
            let f = rt.fun_id_of(n);
            if rt.fns[f as usize].head.is_none() && !<H<C> as lean_rt::interp::Host>::resolve(rt, f)? {
                return Ok(Err(format!("unknown declaration '{}' (no IR)", n.to_string())));
            }
            fs[k] = f;
        }
        rt.uninitialized.remove(&fs[0]);
        rt.inits.insert(fs[0], fs[1]);
        rt.init_order.push(fs[0]);
        Ok(match rt.run_inits().pop() {
            None => Ok(()),
            Some(failed) => Err(failed),
        })
    })();
    rt.host.eval_envs.pop();
    Ok(match r? {
        Ok(()) => Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)),
        Err(m) => Obj::<lean_rt::view::IoResult<Any>>::error(lean_rt::calls::io_user_error(rt, Obj::string_of(&m))?),
    })
}

/// `addDecl` of an `inductDecl lparams nparams types isUnsafe` (`a` as `add_decl` takes them) from a command
/// elaborator: the kernel declares the block, whose types, constructors and recursors are the module's constants.
/// An `inductDecl` (borrowed): its universe parameters, parameter count, types with their constructors, and whether
/// it is unsafe.
type InductDecl = (Vec<Name>, InductParams, Vec<(Name, crate::expr::Expr, Vec<(Name, crate::expr::Expr)>)>, bool);

/// An `inductDecl`'s parameter count: an index of the kernel's, or wide, beyond the kernel's index range (`small` when
/// it is still a scalar `Nat`, stock's `is_small`).
enum InductParams {
    Index(u32),
    Wide { small: bool },
}

/// The elements of the `List` `l`.
fn list_elems(mut l: Ref<'_>) -> Vec<Ref<'_>> {
    let mut v = Vec::new();
    while !l.is_scalar() {
        v.push(l.field(0));
        l = l.field(1);
    }
    v
}

fn decode_inductive<C: Core>(rt: &mut Rt<H<C>>, d: Ref<'_>) -> R<InductDecl> {
    let lparams: Vec<Name> = list_elems(d.field(0)).into_iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect();
    let count = d.field(1).downcast::<lean_rt::view::Nat>().map_err(lean_rt::interp::Trap)?;
    let nparams = match count.to_machine() {
        Some(n) => InductParams::Index(n),
        None => InductParams::Wide { small: count.small().is_some() },
    };
    let unsafe_ = d.scalar_field::<u8>(3, 0) != 0;
    let mut types = Vec::new();
    for t in list_elems(d.field(2)) {
        let name = super::syntax::native_name_ref(&mut rt.host, t.field(0));
        let ty = super::handles::to_expr(&mut rt.host, t.field(1))?;
        let mut ctors = Vec::new();
        for k in list_elems(t.field(2)) {
            let cn = super::syntax::native_name_ref(&mut rt.host, k.field(0));
            ctors.push((cn, super::handles::to_expr(&mut rt.host, k.field(1))?));
        }
        types.push((name, ty, ctors));
    }
    Ok((lparams, nparams, types, unsafe_))
}

/// `IO.CancelToken` is an optional token whose `setRef` Lean's `checkInterrupted` reads.
fn cancel_token_set(cancel: Ref<'_>) -> bool {
    // The token's `IO.Ref Bool`.
    !cancel.is_scalar() && cancel.field(0).field(1).as_any_ref().is_some_and(|c| c.get_owned().borrow().unbox() != 0)
}

lean_rt::prim! {
    /// Lean's `addDeclCheck (env) (maxHeartbeats) (maxRecDepth) (decl : @&) (cancelTk? : @&)` (`lean_elab_add_decl`,
    /// under `Environment.addDeclCore`): Lean code adding a declaration to an environment itself.
    pub(super) fn add_decl_check[C: Core](rt: H<C>, env: Obj, max_heartbeats: usize, max_rec_depth: usize, decl: Ref, cancel: Ref) -> Obj {
        let cancelled = || cancel_token_set(cancel);
        let limits = crate::kernel::worker::Limits { heartbeats: max_heartbeats as u64, max_rec_depth: u32::try_from(max_rec_depth).unwrap_or(u32::MAX), cancelled: &cancelled };
        add_decl_to(rt, Env::of(env.borrow())?, decl, true, &limits)
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.Environment.addDeclCore (env) (maxHeartbeats) (maxRecDepth) (decl : @&) (cancelTk? : @&)`
    /// (`lean_add_decl`): `addDeclCheck` on a kernel environment.
    pub(super) fn kernel_add_decl[C: Core](rt: H<C>, env: Obj, max_heartbeats: usize, max_rec_depth: usize, decl: Ref, cancel: Ref) -> Obj {
        let cancelled = || cancel_token_set(cancel);
        let limits = crate::kernel::worker::Limits { heartbeats: max_heartbeats as u64, max_rec_depth: u32::try_from(max_rec_depth).unwrap_or(u32::MAX), cancelled: &cancelled };
        add_decl_to(rt, Env::of(env.borrow())?, decl, true, &limits)
    }
}

lean_rt::prim! {
    /// Lean's `Kernel.Environment.addDeclWithoutChecking (env) (decl : @&)` (`lean_add_decl_without_checking`).
    pub(super) fn kernel_add_decl_without_checking[C: Core](rt: H<C>, env: Obj, decl: Ref) -> Obj {
        add_decl_to(rt, Env::of(env.borrow())?, decl, false, &crate::kernel::worker::Limits::NONE)
    }
}

lean_rt::prim! {
    /// Lean's `Environment.addDeclWithoutChecking (env) (decl : @&)` (`lean_elab_add_decl_without_checking`).
    pub(super) fn add_decl_without_checking[C: Core](rt: H<C>, env: Obj, decl: Ref) -> Obj {
        add_decl_to(rt, Env::of(env.borrow())?, decl, false, &crate::kernel::worker::Limits::NONE)
    }
}

/// Lean code adding the declaration `d` to `env` (both borrowed), an `Environment` or a `Kernel.Environment` (which
/// has no exported view). With `check`, the kernel checks it once (a layer, or an inductive block at once); without, it
/// checks the published constants with the module's (our builds check every declaration). Accepted, its constants are
/// published at a new constants epoch and the environment at that epoch is returned (one that drops it gives them up,
/// `forget_unseen`); refused, the kernel's exception. A saved environment's value (`importEnv?`'s) takes the
/// declaration in its own context (`realize::add_to_saved`).
fn add_decl_to<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, d: Ref<'_>, check: bool, limits: &crate::kernel::worker::Limits) -> R<Obj> {
    realize::add_to_saved(rt, env, |rt| add_decl_here(rt, env, d, check, limits))
}

fn add_decl_here<C: Core>(rt: &mut Rt<H<C>>, env: Env<'_>, d: Ref<'_>, check: bool, limits: &crate::kernel::worker::Limits) -> R<Obj> {
    let outer = if env.engine() {
        let view = hidden_constants(rt, env.epoch());
        Some(rt.elab().m.replace_branch_view(view))
    } else {
        None
    };
    let result = (|| -> R<Obj> {
        super::proof_worker::Owners::submit_prefix(rt)?;
        let added: crate::meta::R<Vec<Name>> = match if d.is_scalar() { 4 } else { d.obj_tag() } {
            0..=3 | 5 => {
                let aux = decode_decls(rt, d)?;
                let mutual = d.obj_tag() == 5;
                if mutual && let Some(report) = mutual_header_error(rt.elab(), &aux) {
                    let ex = super::kernel_exception::exception_object(rt, Some(&report), "")?;
                    return Ok(Obj::ctor(0, [ex], 0));
                }
                // The kernel's check of the declarations' terms.
                if let Some((name, kind, e)) = aux.iter().find_map(|x| rt.elab().lean_const_term_fault(x).map(|(k, e)| (x.name, k, e))) {
                    let ex = super::kernel_exception::decl_term_exception(rt, kind, name, e)?;
                    return Ok(Obj::ctor(0, [ex], 0));
                }
                // A kernel environment (`Kernel.Environment`, six fields) has no exported view.
                let exporting = env.exporting();
                let names: Vec<Name> = aux.iter().map(|x| x.name).collect();
                super::supersede_hidden(rt, &names).map_err(lean_rt::interp::Trap)?;
                let elab = rt.elab();
                (|| {
                    let export = super::LeanExport { exporting, force: false, private_in_public: false };
                    let decls = aux.into_iter().map(|x| elab.prepare_lean_const(x, export)).collect::<crate::meta::R<Vec<_>>>()?;
                    if check {
                        elab.m.check_declaration_batch(&decls.iter().map(|(c, _)| c).collect::<Vec<_>>(), mutual, limits)?;
                    }
                    for (c, export) in decls {
                        if let Err(e) = elab.publish_lean_const(c, export, limits.check_limit()) {
                            elab.m.retract_declarations(&names)?;
                            return Err(e);
                        }
                    }
                    Ok(names)
                })()
            }
            // `quotDecl`, as `environment::add_quot` adds it: nothing when the environment has the primitives.
            4 => {
                let cs = match rt.elab().quotient_primitives() {
                    Ok(cs) => cs,
                    Err(e) => {
                        let text = super::messages::ex_text(rt, &e);
                        let report = rt.elab().m.take_kernel_report();
                        let ex = super::kernel_exception::exception_object(rt, report.as_ref(), &text)?;
                        return Ok(Obj::ctor(0, [ex], 0));
                    }
                };
                let names: Vec<Name> = cs.iter().map(|c| c.name).collect();
                super::supersede_hidden(rt, &names).map_err(lean_rt::interp::Trap)?;
                let elab = rt.elab();
                (|| {
                    if check {
                        elab.m.check_declaration_batch(&cs.iter().collect::<Vec<_>>(), false, limits)?;
                    }
                    for c in cs {
                        if let Err(e) = elab.publish_lean_const(c, crate::modules::Exported::AsIs, limits.check_limit()) {
                            elab.m.retract_declarations(&names)?;
                            return Err(e);
                        }
                    }
                    Ok(names)
                })()
            }
            6 => {
                let (lparams, nparams, types, unsafe_) = decode_inductive(rt, d)?;
                if let Some(refusal) = rt.elab().inductive_term_refusal(&types) {
                    let ex = match refusal {
                        super::InductRefusal::Term(kind, name, e) => super::kernel_exception::decl_term_exception(rt, kind, name, e)?,
                        super::InductRefusal::Other(text) => super::kernel_exception::exception_object(rt, None, &text)?,
                    };
                    return Ok(Obj::ctor(0, [ex], 0));
                }
                match nparams {
                    InductParams::Index(nparams) => rt.elab().add_lean_inductive(lparams, nparams, types, unsafe_),
                    InductParams::Wide { small } => {
                        let text = rt.elab().wide_inductive_refusal(small, &types);
                        let ex = super::kernel_exception::exception_object(rt, None, &text)?;
                        return Ok(Obj::ctor(0, [ex], 0));
                    }
                }
            }
            _ => Err(crate::meta::Ex::error("addDecl: an unknown kind of declaration")),
        };
        match added {
            Ok(names) => {
                let module = rt.elab().module;
                rt.elab().m.limit_pending_declarations(&names, limits.heartbeats, limits.max_rec_depth);
                let installations = installed(rt, names.iter().copied());
                let epoch = rt.host.exts.enter_constants_epoch(module, env.epoch(), &installations);
                let mut out = with_epoch(rt, env, epoch);
                // Lean's `addDeclCheck` changes the kernel environment alone: `Environment.addDeclCore` adds the constants to
                // the collections of `asyncConstsMap` the environment had.
                if env.full() {
                    out.set(3, env.get().field(3).to_owned());
                }
                Ok(Obj::ctor(1, [out], 0))
            }
            Err(e) => {
                let text = super::messages::ex_text(rt, &e);
                let report = rt.elab().m.take_kernel_report();
                let ex = super::kernel_exception::exception_object(rt, report.as_ref(), &text)?;
                Ok(Obj::ctor(0, [ex], 0))
            }
        }
    })();
    if let Some(outer) = outer {
        super::leave_caller(rt, outer);
    }
    result
}

fn add_inductive_decl<C: Core>(rt: &mut Rt<H<C>>, call: AddDecl<'_>, nested_frontend: bool) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    if !(rt.host.command && rt.host.realizing.is_empty() || nested_frontend) {
        return super::boundary::meta_error(rt, "addDecl from Lean code: an inductive type outside a command elaborator");
    }
    let (lparams, nparams, types, unsafe_) = decode_inductive(rt, call.decl)?;
    if let Some(refusal) = rt.elab().inductive_term_refusal(&types) {
        let opts = lean_rt::calls::core_options(rt, call.ctx)?;
        return match refusal {
            super::InductRefusal::Term(kind, name, e) => super::kernel_exception::decl_term_error(rt, kind, name, e, opts.borrow()),
            super::InductRefusal::Other(text) => super::kernel_exception::kernel_error(rt, None, &text, opts.borrow()),
        };
    }
    let nparams = match nparams {
        InductParams::Index(nparams) => nparams,
        InductParams::Wide { small } => {
            let opts = lean_rt::calls::core_options(rt, call.ctx)?;
            let text = rt.elab().wide_inductive_refusal(small, &types);
            return super::kernel_exception::kernel_error(rt, None, &text, opts.borrow());
        }
    };
    if let Err(e) = super::boundary::commit_command_aux(rt, call.ctx, call.state)? {
        return super::boundary::ex_error(rt, e);
    }
    drop(rt.elab().m.take_kernel_report());
    match rt.elab().add_lean_inductive(lparams, nparams, types, unsafe_) {
        Ok(names) => {
            added_constants(rt, &names, call.state)?;
            Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)))
        }
        Err(e) => {
            let Some(report) = rt.elab().m.take_kernel_report() else {
                return super::boundary::ex_error(rt, e);
            };
            let opts = lean_rt::calls::core_options(rt, call.ctx)?;
            super::kernel_exception::kernel_error(rt, Some(&report), "", opts.borrow())
        }
    }
}

lean_rt::prim! {
    /// `mkCasesOnImp (env) (declName)`: the native `casesOn` of the inductive type `declName` of the environment in
    /// force, as a `Declaration.defnDecl`, or `Kernel.Exception.other` with the native error.
    pub(super) fn mk_cases_on_imp[C: Core](rt: H<C>, env: Obj, decl_name: Ref) -> Obj {
        realize::with_environment(rt, Env::of(env.borrow())?, |rt| mk_cases_on(rt, decl_name))
    }
}

fn mk_cases_on<C: Core>(rt: &mut Rt<H<C>>, decl_name: Ref<'_>) -> R<Obj> {
    let n = super::syntax::native_name_ref(&mut rt.host, decl_name);
    let r = rt.elab().mk_cases_on(n);
    Ok(match r {
        Ok(c) => {
            let Kind::Def { value, hints, .. } = c.kind else { unreachable!("casesOn is a definition") };
            let h = &mut rt.host;
            let name = super::syntax::lean_name_owned(h, c.name).erase();
            let lps = names(h, &c.lparams);
            let ty = expr(h, c.ty).erase();
            let cv = Obj::ctor(0, [name, lps, ty], 0);
            let all = names(h, c.all());
            let v = definition_val(cv, expr(h, value).erase(), hints, all, definition_safety(&c));
            Obj::ctor(1, [Obj::ctor(1, [v], 0)], 0)
        }
        Err(e) => {
            let msg = super::messages::ex_text(rt, &e);
            Obj::ctor(0, [Obj::ctor(12, [Obj::string(&msg)], 0)], 0)
        }
    })
}

lean_rt::prim! {
    /// `evalCheckMeta (env) (constName)`: `Except.ok ()`; the meta layer runs whatever IR the environment has.
    pub(super) fn eval_check_meta[C: Core](rt: H<C>, _env: Obj, _const_name: Obj) -> Obj {
        Ok(Obj::ctor(1, [Obj::scalar(0)], 0))
    }
}

// `addDecl (decl) (forceExpose)` in the caller's Core context and state. Commands publish directly into their
// environment. Native term elaboration stages auxiliary declarations until its command publishes them.
lean_rt::prim! {
    fn add_decl[C: Core](rt: H<C>) for lean_rt::overrides::AddDecl => (decl, force_expose, core_context, core_state, _w) -> Obj<lean::EstOut<Any, Any, Any>> {
        let call = AddDecl { decl: decl.borrow(), force_expose, ctx: core_context, state: core_state };
        add_decl_in(rt, call)
    }
}

/// `addDecl (decl) (forceExpose)` in `CoreM`: its arguments, borrowed.
#[derive(Clone, Copy)]
struct AddDecl<'a> {
    decl: Ref<'a>,
    force_expose: bool,
    ctx: Ref<'a, lean::CoreContext>,
    state: CoreRef<'a>,
}

/// Lean's `warnIfUsesSorry (decl)` of `addDecl (decl) (forceExpose)` in the caller's Core context and state (`a`,
/// borrowed), in a snapshot task where `addDecl` checks in a task (`Leap.addDeclWarnIfUsesSorry`): the exception's
/// result when it throws.
fn warn_if_uses_sorry<C: Core>(rt: &mut Rt<H<C>>, call: AddDecl<'_>, marker_id: u64) -> R<Result<bool, Obj<lean_rt::view::IoResult<Any>>>> {
    let r = lean_rt::calls::add_decl_warn_if_uses_sorry(rt, Obj::<lean_rt::view::Nat>::of_u64(marker_id), call.decl.to_owned(), call.ctx, call.state, Erased)?;
    match r.borrow().ok() {
        Some(v) => Ok(Ok(v.unbox() != 0)),
        None => Ok(Err(r.rethrow())),
    }
}

/// `addDecl`, its arguments `a` borrowed. With `Elab.async`, Lean checks a definition, theorem, opaque or axiom in a
/// task (`Core.wrapAsyncAsSnapshot`), whose `mkChild` moves the caller's declaration name generator past a child.
fn add_decl_in<C: Core>(rt: &mut Rt<H<C>>, call: AddDecl<'_>) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let opts = lean_rt::calls::core_options(rt, call.ctx)?;
    let d = call.decl;
    let can_fork = !d.is_scalar() && match d.tag() {
        0..=3 => true,
        5 => {
            let defs = d.field(0);
            !defs.is_scalar() && defs.field(1).is_scalar()
        }
        _ => false,
    };
    let key = lean_rt::name::mk_str(Obj::<lean::Name>::of_str("Elab"), "async");
    let nested_frontend = call.state.with_value(rt, |st| realize::in_import_root(rt, Env::lean(st.env()).scope()));
    let default = !nested_frontend && rt.elab().m.opts().elab_async;
    let async_check = can_fork && super::options::bool_in(opts.borrow(), key.borrow(), default);
    let view = super::enter_caller(rt, call.state);
    let r = realize::with_core_environment(rt, call.state, |rt| {
        if !async_check { super::proof_worker::Owners::submit_prefix(rt)?; }
        add_decl_active(rt, call, opts.borrow(), async_check, nested_frontend)
    });
    super::leave_caller(rt, view);
    let r = r?;
    if async_check {
        advance_decl_ngen(rt, call.state)?;
    }
    Ok(r)
}

/// `compileDecls (decls) (logErrors)` in `CoreM` (all borrowed), run where it is called: under `Elab.async` Lean
/// compiles in a task (`Core.wrapAsyncAsSnapshot`), whose generator forks and snapshot task
/// `Leap.compileDeclsInPlace` makes.
fn compile_decls<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // `decls`, `logErrors`, the Core context and state and the world, after any erased arguments.
    rt.call_borrowing(rt.host.fns.compile_decls_in_place, &a[a.len() - 5..])
}

/// The constants of a definition, theorem, axiom, opaque or mutual-definition `Declaration` (borrowed), as auxiliary
/// declarations exported as the module exports one of its own.
fn decode_decls<C: Core>(rt: &mut Rt<H<C>>, d: Ref<'_>) -> R<Vec<crate::elab::decl::AuxDecl>> {
    let mutual = d.obj_tag() == 5;
    let decls: Vec<Ref<'_>> = if mutual {
        let mut v = Vec::new();
        let mut l = d.field(0);
        while !l.is_scalar() {
            v.push(l);
            l = l.field(1);
        }
        v
    } else {
        vec![d]
    };
    let mut aux = Vec::new();
    for x in decls {
        // A `mutualDefnDecl` lists `DefinitionVal`s, the others hold their value in field 0.
        let (t, v) = if mutual { (1, x.field(0)) } else { (d.obj_tag(), d.field(0)) };
        let cv = v.field(0);
        let name = super::syntax::native_name_ref(&mut rt.host, cv.field(0));
        // SAFETY: a `ConstantVal`'s universe parameters, a `List Name`.
        let lparams = super::scopes::names_of(&mut rt.host, cv.field(1).downcast().map_err(Trap)?);
        let ty = super::handles::to_expr(&mut rt.host, cv.field(2))?;
        // `AxiomVal`: object toConstantVal, scalar isUnsafe; an axiom has no value.
        let value = if t == 0 {
            ty
        } else {
            super::handles::to_expr(&mut rt.host, v.field(1))?
        };
        let mut unsafe_ = false;
        let mut partial = false;
        // `all`: field 3 of a `DefinitionVal`, field 2 of a `TheoremVal` or `OpaqueVal`.
        let all_field = match t {
            0 => None,
            1 => Some(v.field(3)),
            _ => Some(v.field(2)),
        };
        // SAFETY: a declaration value's `all`, a `List Name`.
        let all = match all_field {
            None => crate::env::Block::Alone,
            Some(f) => crate::env::Block::of(name, super::scopes::names_of(&mut rt.host, f.downcast().map_err(Trap)?)),
        };
        let kind = match t {
            0 => {
                unsafe_ = v.scalar_field::<u8>(1, 0) != 0;
                crate::elab::decl::AuxKind::Axiom
            }
            // `DefinitionVal`: objects toConstantVal, value, hints, all; scalar safety (unsafe, safe, partial).
            1 => {
                let safety = v.scalar_field::<u8>(4, 0);
                unsafe_ = safety == 0;
                partial = safety == 2;
                let h = v.field(2);
                let hints = if h.is_scalar() {
                    if h.unbox() == 0 { Hints::Opaque } else { Hints::Abbrev }
                } else {
                    Hints::Regular(h.scalar_field::<u32>(0, 0))
                };
                crate::elab::decl::AuxKind::Def(hints)
            }
            2 => crate::elab::decl::AuxKind::Thm,
            // `OpaqueVal`: objects toConstantVal, value, all; scalar isUnsafe.
            _ => {
                unsafe_ = v.scalar_field::<u8>(3, 0) != 0;
                crate::elab::decl::AuxKind::Opaque
            }
        };
        let exported = rt.elab().aux_export(name, kind);
        aux.push(crate::elab::decl::AuxDecl { name, lparams, ty, value, kind, exported, unsafe_, partial, check_limit: None, kernel_replacement: None, all });
    }
    Ok(aux)
}

/// A raw mutual declaration has one safety annotation and one list of universe parameters for the block.
/// Check the headers before encoding the kernel request, whose constants have unique names.
fn mutual_header_error<C: Core>(elab: &crate::elab::Elab<C>, defs: &[crate::elab::decl::AuxDecl]) -> Option<crate::kernel::report::Report> {
    use crate::kernel::report::{Exception, Report};
    let invalid = |text: &str| Some(Report::without_terms(Exception::Other(text.into())));
    let Some(first) = defs.first() else { return invalid("invalid empty mutual definition") };
    if !first.unsafe_ && !first.partial {
        return invalid("invalid mutual definition, declaration is not tagged as unsafe/partial");
    }
    let names = &elab.m.st_ref().names;
    let mut seen = FxHashSet::default();
    for def in defs {
        if (def.unsafe_, def.partial) != (first.unsafe_, first.partial) {
            return invalid("invalid mutual definition, declarations must have the same safety annotation");
        }
        if def.lparams != first.lparams {
            return invalid("invalid mutual definition, declarations must have the same universe level parameters");
        }
        if !seen.insert(def.name) {
            return invalid(&format!("invalid mutual definition, duplicate declaration name '{}'", names.display(def.name)));
        }
        if elab.m.sees_name_in_view(def.name) {
            return Some(Report::already_declared(names, def.name));
        }
    }
    None
}

enum StagedRefusal {
    DeclarationTerm(Name, usize, crate::expr::Expr),
    Kernel(Option<crate::kernel::report::Report>, String),
}

/// A term or tactic can call `addDecl` with checking forced synchronous. Its declarations are still
/// owned by that term, but the kernel's refusal is returned before the caller continues.
fn check_staged_add_decl<C: Core>(
    rt: &mut Rt<H<C>>, call: AddDecl<'_>, opts: Ref<'_, lean::Options>, aux: &mut Vec<crate::elab::decl::AuxDecl>, mutual: bool,
    limit: crate::kernel::worker::CheckLimit,
) -> R<Option<Obj<lean_rt::view::IoResult<Any>>>> {
    use crate::elab::decl::{AuxDecl, AuxKind};
    let limits = crate::kernel::worker::Limits { heartbeats: limit.heartbeats, max_rec_depth: limit.max_rec_depth, cancelled: &|| false };
    let elab = rt.elab();
    let names: Vec<_> = aux.iter().map(|x| x.name).collect();
    if let [name] = names.as_slice()
        && (elab.m.sees_name_in_view(*name)
            || !elab.m.branch_hides(*name) && elab.aux_decls.iter().any(|d| d.name == *name))
    {
        let report = crate::kernel::report::Report::already_declared(&elab.m.st_ref().names, *name);
        let error = super::kernel_exception::kernel_error(rt, Some(&report), "", opts)?;
        return Ok(Some(error));
    }

    let refusal = if mutual && let Some(report) = mutual_header_error(elab, aux) {
        StagedRefusal::Kernel(Some(report), String::new())
    } else if let Some((name, kind, expr)) = aux.iter().find_map(|x| {
        elab.lean_const_term_fault(x).map(|(kind, expr)| (x.name, kind, expr))
    }) {
        StagedRefusal::DeclarationTerm(name, kind, expr)
    } else {
        let decls: Vec<_> = aux.iter_mut().map(|d| {
            d.ty = elab.m.instantiate_mvars(d.ty);
            d.value = elab.m.instantiate_mvars(d.value);
            d.constant()
        }).collect();
        let batch: Vec<_> = decls.iter().collect();
        if let Err(error) = elab.check_staged_aux(&batch, mutual, &limits) {
            if let Some(reason) = elab.m.kernel_internal_failure() { return trap(reason); }
            let report = elab.m.take_kernel_report();
            StagedRefusal::Kernel(report, super::messages::ex_text(rt, &error))
        } else {
            return Ok(None);
        }
    };

    let elab = rt.elab();
    let at_type = match &aux[..] {
        [d] if !mutual && matches!(d.kind, AuxKind::Def(_) | AuxKind::Thm) => {
            let ty = elab.m.instantiate_mvars(d.ty);
            let st = elab.m.st_ref();
            (!st.ex.has_any_mvar(ty) && !st.has_fvar(ty)).then(|| Const {
                ty, kind: Kind::Axiom, unsafe_: false, ..d.constant()
            })
        }
        _ => None,
    };
    let axiom = if matches!(&refusal, StagedRefusal::Kernel(Some(r), _) if r.exhausted()) {
        None
    } else {
        elab.add_as_axiom_with(&names, at_type, |me, a| me.check_staged_aux(&[a], false, &limits))
    };
    if let Some(reason) = elab.m.kernel_internal_failure() { return trap(reason); }
    let mut retained = None;
    if let Some(axiom) = axiom {
        let name = axiom.name;
        let queued = if let [d] = &mut aux[..] {
            d.kernel_replacement = Some(Box::new(axiom));
            aux.pop().expect("the singleton declaration")
        } else {
            AuxDecl {
                name, lparams: axiom.lparams, ty: axiom.ty, value: axiom.ty,
                kind: AuxKind::Axiom, exported: Exported::AsIs, unsafe_: false,
                partial: false, check_limit: Some(limit), kernel_replacement: None, all: crate::env::Block::Alone,
            }
        };
        supersede_staged(rt, name)?;
        rt.elab().queue_aux_decl(queued);
        retained = Some(name);
    } else if let [d] = &aux[..] {
        rt.elab().add_preliminary_aux(d.constant(), d.exported, crate::meta::aux::Check::Omitted);
        retained = Some(d.name);
    }
    if let Some(name) = retained {
        bind_constants(rt, std::iter::once((name, true)), call.state)?;
    }
    let error = match refusal {
        StagedRefusal::DeclarationTerm(name, kind, term) =>
            super::kernel_exception::decl_term_error(rt, kind, name, term, opts)?,
        StagedRefusal::Kernel(report, text) =>
            super::kernel_exception::kernel_error(rt, report.as_ref(), &text, opts)?,
    };
    Ok(Some(error))
}

fn add_decl_active<C: Core>(rt: &mut Rt<H<C>>, call: AddDecl<'_>, opts: Ref<'_, lean::Options>, async_check: bool, nested_frontend: bool) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let d = call.decl;
    match if d.is_scalar() { 4 } else { d.obj_tag() } {
        0..=3 | 5 => {}
        6 => {
            if let Err(error) = warn_if_uses_sorry(rt, call, 0)? {
                return Ok(error);
            }
            return add_inductive_decl(rt, call, nested_frontend);
        }
        // `quotDecl`: Lean's `addDecl` adds it to the environment (`Environment.addDecl`) and sets that.
        4 => {
            let env = call.state.get_owned().borrow().env().to_owned();
            let r = add_decl_to(rt, Env::of(env.borrow())?, d, true, &crate::kernel::worker::Limits::NONE)?;
            let value = r.borrow().field(0).to_owned();
            if r.borrow().obj_tag() == 0 {
                let e = lean_rt::calls::kernel_error(rt, value, opts.to_owned())?;
                return Ok(Obj::<lean_rt::view::IoResult<Any>>::error(e));
            }
            update_state_environment(rt, call.state, |_, _| value)?;
            return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)));
        }
        _ => return super::boundary::meta_error(rt, "addDecl from Lean code: an unknown kind of declaration"),
    }
    let mut aux = decode_decls(rt, d)?;
    let limit = super::boundary::declaration_limit(rt, opts)?;
    let crate::kernel::worker::CheckLimit { heartbeats, max_rec_depth } = limit;
    let mutual = d.obj_tag() == 5;
    // Constants of these names that an environment Lean code went back from has stay for the environments that have
    // them, superseded where these are bound.
    let added: Vec<Name> = aux.iter().map(|x| x.name).collect();
    super::supersede_hidden(rt, &added).map_err(lean_rt::interp::Trap)?;
    // `warnIfUsesSorry` before the kernel checks the declaration; it logs nothing unless the declaration mentions
    // `sorryAx`. Allocate the async marker ID up front so if `warnIfUsesSorry` emits an async task, it tags that
    // exact same `SnapshotTask` with `marker_id` (`AddDecl.lean:181-198`), keeping warning and refusal together.
    let pre_marker_id = if async_check && !nested_frontend { Some(rt.elab().alloc_decl_kernel_seq()) } else { None };
    let elab = rt.elab();
    let had_sorry_task = if aux.iter().any(|x| elab.has_sorry(x.ty) || elab.has_sorry(x.value)) {
        match warn_if_uses_sorry(rt, call, pre_marker_id.unwrap_or(0))? {
            Ok(pushed) => pushed,
            Err(error) => return Ok(error),
        }
    } else {
        false
    };
    // An attribute's realizations for a declaration the current command hides (its equations) are the native
    // elaborator's. Realizations for an already visible declaration run in the attribute's context and keep their
    // original proofs and export metadata, and the handler's own declarations (`mkAuxLemma`) are added as any
    // command's.
    let older = rt.host.realizing.last().copied().flatten();
    if let Some(attr) = rt.host.adds_native.clone().filter(|_| rt.host.realizing.last() == Some(&None)) {
        let names: Vec<String> = aux.iter().map(|x| rt.elab().m.st_ref().names.display(x.name).to_string()).collect();
        let msg = format!("attribute {attr}: Lean's code adds {}, which must be the native elaborator's", names.join(", "));
        return super::boundary::meta_error(rt, &msg);
    }
    // Command elaboration publishes constants in its environment. A nested frontend publishes and checks them
    // before saving its environment, so later commands can use them in kernel queries and inductive declarations.
    if rt.host.command && rt.host.realizing.is_empty() || nested_frontend {
        let async_check = async_check && !nested_frontend;
        let state = call.state;
        let env = state.get_owned().borrow().env().to_owned();
        // The constants it adds are in that environment's epochs. A command can restore its Lean environment and retry
        // before the enclosing frame returns: the records of what it went back from leave with them, and the engine
        // does not see its constants (`enter_caller`).
        select_constants_epoch(rt, Env::of(env.borrow())?);
        super::layers::select_environment(rt, Env::of(env.borrow())?.epoch(), super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
        // The auxiliary declarations the native elaborator made for the command's Lean code so far are in Lean's
        // environment already, as Lean's `addDecl` of an auxiliary lemma or matcher puts them there.
        if let Err(e) = super::boundary::commit_command_aux(rt, call.ctx, state)? {
            return super::boundary::ex_error(rt, e);
        }
        let force = call.force_expose;
        let exporting = state.with_value(rt, |st| st.env().scalar_field::<u8>(13, 0) != 0);
        let key = Obj::<lean::Name>::of_str("backward.privateInPublic");
        let private_in_public = super::options::bool_in(opts, key.borrow(), false);
        let export = super::LeanExport { exporting, force, private_in_public };
        let names: Vec<Name> = aux.iter().map(|x| x.name).collect();
        // addDecl rejects an existing name before it starts a singleton's check.
        if mutual && let [name] = names.as_slice() && rt.elab().m.sees_name_in_view(*name) {
            let report = crate::kernel::report::Report::already_declared(&rt.elab().m.st_ref().names, *name);
            return super::kernel_exception::kernel_error(rt, Some(&report), "", opts);
        }
        // addAsAxiom checks both fallback types under the original addDecl options.
        let cancel = call.ctx.erase().field(0).field(10);
        let cancelled = || cancel_token_set(cancel);
        let limits = crate::kernel::worker::Limits { heartbeats, max_rec_depth, cancelled: &cancelled };
        let header_error = mutual.then(|| mutual_header_error(rt.elab(), &aux)).flatten();
        if let Some(report) = &header_error && !async_check {
            let recovered = match rt.elab().publish_refused_mutual(&names, &limits) {
                Ok(name) => name,
                Err(e) => return super::boundary::ex_error(rt, e),
            };
            if let Some(name) = recovered {
                added_constants(rt, &[name], state)?;
            }
            return super::kernel_exception::kernel_error(rt, Some(report), "", opts);
        }
        // The kernel refuses a declaration whose terms have metavariables or free variables: now when checking now,
        // else after the command, as `addDeclCore`'s checking task does, the elaborator going on with its preliminary
        // constant and the kernel taking `addAsAxiom`'s replacement.
        let term_fault = aux.iter().find_map(|x| rt.elab().lean_const_term_fault(x).map(|(k, e)| (x.name, k, e)));
        if let Some(text) = match (header_error, term_fault) {
            (Some(report), _) => match report.exception {
                crate::kernel::report::Exception::Other(text) => Some(text),
                _ => return super::kernel_exception::kernel_error(rt, Some(&report), "", opts),
            },
            (None, Some((name, kind, e))) => {
                if !async_check {
                    return super::kernel_exception::decl_term_error(rt, kind, name, e, opts);
                }
                Some(super::kernel_exception::decl_term_text(rt, kind, name, e, opts)?)
            }
            _ => None,
        } {
            let d = aux.into_iter().next().expect("one declaration checked after its command");
            let name = d.name;
            let (marker_id, inherited_log) = if async_check {
                let id = pre_marker_id.unwrap_or_else(|| rt.elab().alloc_decl_kernel_seq());
                let inherited = if !had_sorry_task {
                    let log = state.take_with(rt, |rt, st| {
                        let log = super::messages::LeanMessageLog(lean_rt::calls::core_state_messages(rt, st.borrow())?);
                        Ok((lean_rt::calls::push_core_kernel_check_marker(rt, Obj::<lean_rt::view::Nat>::of_u64(id), st)?, log))
                    })?;
                    Some(log)
                } else {
                    None
                };
                (Some(id), inherited)
            } else {
                (None, None)
            };
            let elab = rt.elab();
            let prev_add_decl = elab.live_add_decl.replace(crate::elab::LiveAddDecl { async_check, marker_id, inherited_log });
            let (c, export, fallback, replacement) = elab.provisional_lean_const(d, export, mutual);
            let pub_res = elab.publish_lean_const(c, export, limits.check_limit());
            elab.live_add_decl = prev_add_decl;
            if let Err(e) = pub_res {
                return super::boundary::meta_error(rt, &format!("{e:?}"));
            }
            rt.elab().m.kernel_refuse(name, text, fallback, replacement);
            added_constants(rt, &[name], state)?;
            return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)));
        }
        let (marker_id, inherited_log) = if async_check {
            let id = pre_marker_id.unwrap_or_else(|| rt.elab().alloc_decl_kernel_seq());
            let inherited = if !had_sorry_task {
                let log = state.take_with(rt, |rt, st| {
                    let log = super::messages::LeanMessageLog(lean_rt::calls::core_state_messages(rt, st.borrow())?);
                    Ok((lean_rt::calls::push_core_kernel_check_marker(rt, Obj::<lean_rt::view::Nat>::of_u64(id), st)?, log))
                })?;
                Some(log)
            } else {
                None
            };
            (Some(id), inherited)
        } else {
            (None, None)
        };
        let elab = rt.elab();
        let prev_add_decl = elab.live_add_decl.replace(crate::elab::LiveAddDecl { async_check, marker_id, inherited_log });
        // The kernel's refusal, which Lean code receives as `throwKernelException`'s error.
        let mut refused = None;
        let result = (|| {
            let decls = aux.into_iter().map(|x| elab.prepare_lean_const(x, export)).collect::<crate::meta::R<Vec<_>>>()?;
            if !async_check {
                // An asynchronous predecessor owns its refusal and its recovery.
                // Keep it out of the synchronous candidate's atomic check.
                elab.m.submit_pending_kernel_declarations()?;
                let batch = decls.iter().map(|(c, _)| c).collect::<Vec<_>>();
                if let Err(e) = elab.m.check_declaration_batch(&batch, mutual, &limits) {
                    if elab.m.kernel_internal_failure().is_some() { return Err(e); }
                    let report = elab.m.take_kernel_report();
                    let exhausted = report.as_ref().is_some_and(crate::kernel::report::Report::exhausted);
                    let recovered = elab.publish_refused(decls, mutual, &limits, exhausted)?;
                    refused = Some((report, recovered));
                    return Err(e);
                }
            }
            for (c, export) in decls {
                if let Err(e) = elab.publish_lean_const(c, export, limits.check_limit()) {
                    elab.m.retract_declarations(&names)?;
                    return Err(e);
                }
            }
            Ok(())
        })();
        elab.live_add_decl = prev_add_decl;
        if let Some(reason) = elab.m.kernel_internal_failure() { return trap(reason); }
        if let Err(e) = result {
            let msg = super::messages::ex_text(rt, &e);
            if let Some((report, recovered)) = refused {
                if let Some(name) = recovered {
                    added_constants(rt, &[name], state)?;
                }
                return super::kernel_exception::kernel_error(rt, report.as_ref(), &msg, opts);
            }
            return super::boundary::meta_error(rt, &msg);
        }
        added_constants(rt, &names, state)?;
        return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)));
    }
    for d in &mut aux {
        d.check_limit = Some(limit);
    }
    let staged_sync = rt.host.realizing.is_empty() && !async_check;
    if staged_sync {
        if let Some(error) = check_staged_add_decl(rt, call, opts, &mut aux, mutual, limit)? {
            return Ok(error);
        }
    } else if mutual && let Some(report) = mutual_header_error(rt.elab(), &aux) {
        return super::kernel_exception::kernel_error(rt, Some(&report), "", opts);
    }
    // Earlier declarations' realizations are module constants in a file build, retaining their original proofs.
    let mut pre_marker_id = pre_marker_id;
    let mut bindings = Vec::with_capacity(aux.len());
    for x in aux {
        let name = x.name;
        let owns_installation = older.is_none() || rt.elab().m.env_get(name).is_none();
        let (marker_id, inherited_log) = if async_check {
            let (id, already_marked) = match pre_marker_id.take() {
                Some(id) => (id, had_sorry_task),
                None => (rt.elab().alloc_decl_kernel_seq(), false),
            };
            let inherited = if !already_marked {
                let log = call.state.take_with(rt, |rt, st| {
                    let log = super::messages::LeanMessageLog(lean_rt::calls::core_state_messages(rt, st.borrow())?);
                    Ok((lean_rt::calls::push_core_kernel_check_marker(rt, Obj::<lean_rt::view::Nat>::of_u64(id), st)?, log))
                })?;
                Some(log)
            } else {
                None
            };
            (Some(id), inherited)
        } else {
            (None, None)
        };
        if let Some(parent) = older {
            let kind = x.const_kind(x.value);
            let needs_reservation = {
                let elab = rt.elab();
                elab.in_file && (elab.async_proof.is_some() || elab.module_file && elab.m.st_ref().names.is_private(x.name))
            };
            let lean_reserved = if needs_reservation {
                let env = call.state.get_owned().borrow().env().to_owned();
                let name = super::syntax::lean_name_owned(&mut rt.host, x.name);
                lean_rt::calls::is_reserved_name(rt, env, name)?
            } else {
                false
            };
            let c = crate::env::Const { name: x.name, lparams: x.lparams, ty: x.ty, kind, unsafe_: x.unsafe_ };
            let elab = rt.elab();
            let prev_add_decl = elab.live_add_decl.replace(crate::elab::LiveAddDecl { async_check, marker_id, inherited_log });
            let add_res = elab.add_realized_const_with_reservation(parent, c, lean_reserved, x.check_limit);
            elab.live_add_decl = prev_add_decl;
            if let Err(e) = add_res {
                return super::boundary::meta_error(rt, &format!("{e:?}"));
            }
        } else {
            let kind = x.kind;
            supersede_staged(rt, name)?;
            let elab = rt.elab();
            let prev_add_decl = elab.live_add_decl.replace(crate::elab::LiveAddDecl { async_check, marker_id, inherited_log });
            elab.queue_aux_decl(x);
            elab.live_add_decl = prev_add_decl;
            if !staged_sync {
                rt.elab().fork_on_add(kind, true);
            }
        }
        bindings.push((name, owns_installation));
    }
    bind_constants(rt, bindings.into_iter(), call.state)?;
    Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)))
}

// `Meta.realizeConst (forConst) (constName) (realize)` and the Meta and Core contexts and states: a memoized
// realization is replayed into the caller's environment, whichever branch made it; otherwise `realize` runs when the
// branch lacks the constant (missing, or taken back with the memo by a restore), in a fresh `Meta.Context` as stock's
// (the default configuration, whatever the caller's transparency, and an empty local context). Stock also gives it a
// fresh Core and Meta state, which a single engine context cannot stand beside; what it adds (through `addDecl`) is the
// same. As stock's, it names auxiliary declarations under the constant's name (`withDeclNameForAuxNaming`, the private
// name under this module for a private constant), and the caller's generator moves past a child (`wrapAsyncAsSnapshot`).
lean_rt::prim! {
    /// `realizeConst (forConst) (constName) (realize : MetaM Unit)` and the Meta and Core contexts and state
    /// references.
    fn realize_const[C: Core](rt: H<C>) for lean_rt::overrides::MetaRealizeConst => (for_const, const_name, realize, meta_context,
        meta_state, core_context, core_state, _w) -> Obj<lean::EstOut<Any, Any, Any>>
    {
        let call = RealizeConst { for_const: for_const.borrow().erase(), const_name: const_name.borrow().erase(), meta_state, core_context, core_state };
        let _ = meta_context;
        realize_const_in(rt, call, realize)
    }
}

/// A primitive's result `o`, checked to be a `T` in its outermost object.
fn result_as<T: lean_rt::verified::Shape>(o: Obj) -> R<Obj<T>> {
    Ok(o.borrow().downcast::<T>().map_err(Trap)?.to_owned())
}

/// `realizeConst (forConst) (constName) (realize)`'s arguments but `realize`, in `MetaM`: borrowed.
#[derive(Clone, Copy)]
struct RealizeConst<'a> {
    for_const: Ref<'a>,
    const_name: Ref<'a>,
    meta_state: Ref<'a, lean_rt::view::StRef<lean::MetaState>>,
    core_context: Ref<'a, lean::CoreContext>,
    core_state: CoreRef<'a>,
}

lean_rt::prim! {
    /// `IO.processCommandsIncrementally (inputCtx) (parserState) (commandState) (old?)`, the frontend run under
    /// `IO.processCommands` (Lake's `lakefile.lean` elaboration, Lean code's own frontend): an independent run whose
    /// name generator starts again, so its metavariable names are its own (`state::isolated`), not those of the
    /// caller or of earlier runs.
    fn process_commands_incrementally[C: Core](rt: H<C>, input: Obj, parser_state: Obj, command_state: Obj, old: Obj,
        w: Erased) -> Obj {
        if old.borrow().is_scalar() {
            return realize::run_in_command_scope(rt, command_state, |rt, command_state| {
                rt.fallback_fn((input, parser_state, command_state, old, w))
            });
        }
        super::state::isolated(rt, |rt| rt.fallback_fn((input, parser_state, command_state, old, w)))
    }
}

/// `realizeConst` of `call` and `realize`.
fn realize_const_in<C: Core>(rt: &mut Rt<H<C>>, call: RealizeConst<'_>, realize: Obj) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    super::layers::prepare_caller(rt, call.core_state)?;
    let view = super::enter_caller(rt, call.core_state);
    let r = realize_const_body(rt, call, realize);
    super::leave_caller(rt, view);
    r
}

/// Restore `extraModUses` on `env1` (both `base.private` and `checked`) back to `env0`'s state.
///
/// In Lean 4.37 (`Lean/ExtraModUses.lean:72`, `Lean/Environment.lean:3207-3300`), `realizeConst`
/// runs in a separate `realizeEnv` whose extension writes never update `env.base`, and replays
/// `extraModUses` onto `env.checked` with `SimplePersistentEnvExtension.replayOfFilter (·.contains ·)
/// (·.insert ·)`, which filters out every entry not already present in the caller's `checked` set.
///
/// Non-13-field kernel environments, Lean-array extension states, and frozen/version-0 states do
/// not occur for a live elaboration `Core.State.env` modified during `realizeConst`, so skipping
/// them cannot leak entries.
///
/// For `checked` (`field(2)`):
/// - Every realization that adds a declaration calls `add_decl` -> `with_epoch` -> `with_env_kernel`,
///   which completes `env1.checked` (`task_result() == Some(k1)`). When `env0.checked` is also
///   completed (`Some(k0)`), we restore `extraModUses` on `k1` from `k0`; when `env0.checked` was
///   pending (`promiseChecked`), `with_env_kernel` branched `k1` from `base.private`, so we restore
///   `extraModUses` on `k1` from `env0.base.private` — keeping `k1`'s realized constants and all
///   other checked extensions intact.
/// - `env1.checked` remains pending (`None`) only when `env0.checked` was pending and no declaration
///   was added (`checked0.epoch() == checked1.epoch()`). In that case, restoring `env0.checked` when
///   `extraModUses` was the only checked extension changed locally drops no constants or other writes.
fn restore_extra_mod_uses<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, mut env1: Obj) -> R<Obj> {
    if env0.num_objs() != 13 || env1.borrow().num_objs() != 13 {
        return Ok(env1);
    }
    let p = match rt.host.exts.extra_mod_uses_ext {
        Some(p) => p,
        None => {
            let Some(f) = rt.find_str("_private.Lean.ExtraModUses.0.Lean.extraModUses") else {
                return Ok(env1);
            };
            let p = rt.call_values(f, Vec::new())?.persist();
            rt.host.exts.extra_mod_uses_ext = Some(p);
            p
        }
    };
    let ext = p.field(0);
    let idx = ext_idx(ext);
    let mut local_only_extra_changed = false;
    let mut same_epoch = false;
    let mut old_local_state: Option<Obj> = None;
    let new_local_exts = {
        let checked0 = Env::of(env0)?;
        let checked1 = Env::of(env1.borrow())?;
        same_epoch = checked0.epoch() == checked1.epoch();
        if !lean_states(checked0.exts()) && !lean_states(checked1.exts()) {
            let (v0, v1) = (exts_version(checked0.exts())?, exts_version(checked1.exts())?);
            if v1 != v0 && v1 != 0 && v1 & (1 << 63) == 0 {
                sync_version(rt, v0)?;
                sync_version(rt, v1)?;
                if realize::version_state(rt, v1, idx) != realize::version_state(rt, v0, idx) {
                    local_only_extra_changed = rt.host.exts.versions[v1 - 1].keys().all(|&k| {
                        k == idx
                            || !rt.host.exts.checked_extensions.contains(&k)
                            || realize::version_state(rt, v1, k) == realize::version_state(rt, v0, k)
                    });
                    let old_state = env_state(rt, ext, v0, checked0)?.into_obj();
                    old_local_state = Some(old_state.clone());
                    Some(set_owned_version(rt, checked1.exts().to_owned(), ext, old_state)?)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        }
    };
    if let Some(new_exts) = new_local_exts {
        let base = env1.borrow().field(0);
        let kernel = replace_field(base.field(0), 3, new_exts);
        env1 = replace_field(env1.borrow(), 0, replace_field(base, 0, kernel));
    }
    if !env0.field(2).same(env1.borrow().field(2)) {
        let new_checked_task = if let Some(k1) = env1.borrow().field(2).task_result() {
            let ce1 = k1.field(3);
            if !lean_states(ce1) {
                let cv1 = exts_version(ce1)?;
                if cv1 != 0 && cv1 & (1 << 63) == 0 {
                    sync_version(rt, cv1)?;
                    if let Some(k0) = env0.field(2).task_result() {
                        let ce0 = k0.field(3);
                        if !lean_states(ce0) {
                            let cv0 = exts_version(ce0)?;
                            if cv1 != cv0 {
                                sync_version(rt, cv0)?;
                                if realize::version_state(rt, cv1, idx) != realize::version_state(rt, cv0, idx) {
                                    let old_state = env_state(rt, ext, cv0, Env::of(k0)?)?.into_obj();
                                    let new_ce = set_owned_version(rt, ce1.to_owned(), ext, old_state)?;
                                    let new_k1 = replace_field(k1, 3, new_ce);
                                    let owner = rt.tasks.owner_id();
                                    Some(Obj::completed_task(new_k1, owner))
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else if let Some(old_state) = old_local_state {
                        // `env0.checked` was pending (`promiseChecked`) and `with_env_kernel`
                        // completed `env1.checked` from `base.private`: strip only `extraModUses`
                        // while preserving realized constants and all other extensions on `k1`.
                        let new_ce = set_owned_version(rt, ce1.to_owned(), ext, old_state)?;
                        let new_k1 = replace_field(k1, 3, new_ce);
                        let owner = rt.tasks.owner_id();
                        Some(Obj::completed_task(new_k1, owner))
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else if same_epoch && local_only_extra_changed {
            Some(env0.field(2).to_owned())
        } else {
            None
        };
        if let Some(new_task) = new_checked_task {
            env1 = replace_field(env1.borrow(), 2, new_task);
        }
    }
    Ok(env1)
}

fn realize_const_body<C: Core>(rt: &mut Rt<H<C>>, call: RealizeConst<'_>, realize: Obj) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    use crate::elab::hygiene;
    let n = super::syntax::native_name_ref(&mut rt.host, call.const_name);
    let core_state = call.core_state;
    // On the caller's branch already (Lean's `containsOnBranch`): nothing to realize or report.
    if !rt.elab().realizes_native(n) && !core_state.with_value(rt, |st| hidden(rt, Env::lean(st.env()), n)) {
        return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)));
    }
    // The memoized realization, replayed into the caller's environment: its constants and records are the ones the
    // first request made, whichever branch asks.
    if let Some(memo) = rt.elab().memoized_realization(n) {
        let made = memo.consts.clone();
        let snapshot = rt.elab().command.realized_by.snapshot(&n);
        replayed_constants(rt, &made, core_state)?;
        if let Some(replays) = rt.host.realization_ext_replays.get(&n).cloned() {
            let cur_env = core_state.get_owned().borrow().env().to_owned();
            let next_env = apply_realization_ext_replays(rt, cur_env, &made, &replays)?;
            update_state_environment(rt, core_state, |_, _| next_env)?;
        }
        // What the realization logged, reported to this request as to the first.
        if let Some(task) = snapshot {
            let replayed = lean_rt::calls::replay_realization_snapshot(rt, core_state.get_owned(), task)?;
            core_state.update_in_place(rt, |_, _| Ok((replayed, ())))?;
        }
        // An enclosing realization's constants include them.
        rt.elab().replayed.extend(made.iter().copied());
        {
            let e = rt.elab();
            e.note_realized(n);
            for &c in made.iter() { e.note_realized(c); }
        }
        advance_decl_ngen(rt, core_state)?;
        return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)));
    }
    if !rt.elab().realizes_native(n) {
        return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)));
    }
    let for_const = super::syntax::native_name_ref(&mut rt.host, call.for_const);
    if let Err(error) = rt.elab().check_realization_owner(for_const, Some(n)) {
        return super::boundary::ex_error(rt, error);
    }
    let meta_ctx = lean_rt::calls::fresh_meta_context(rt, Obj::scalar(0))?;
    let older = !rt.elab().m.is_hidden(for_const);
    let again = rt.elab().m.find(n).is_some();
    let env0 = core_state.with_value(rt, |st| State::of(st.env()));
    let caller_gen = core_state.with_value(rt, |st| st.aux_decl_n_gen().to_owned());
    let prefix = {
        let e = rt.elab();
        if e.m.st_ref().names.is_private(n) { e.mk_private_name(n) } else { n }
    };
    // The realization logs in a state of its own, reported as a snapshot task of the caller's (`realizeAndReport`).
    let outer = core_state.get_owned();
    let outer_async_ctx = outer.borrow().env().field(4).to_owned();
    let prev_stack = if outer_async_ctx.borrow().is_scalar() {
        Obj::scalar(0)
    } else {
        outer_async_ctx.borrow().field(0).field(1).to_owned()
    };
    let realizing_stack = Obj::ctor(1, [call.const_name.to_owned(), prev_stack], 0);
    let realizing_async_ctx = Obj::ctor(1, [Obj::ctor(0, [Obj::scalar(0), realizing_stack], 0)], 0);
    // The first request runs the realization, later requests replay it.
    // Neither consumes any of the caller's macro scopes.
    let mut begun = lean_rt::calls::realization_state(rt, outer.clone())?.into_mut();
    begun.set_next_macro_scope(Obj::<lean_rt::view::Nat>::small(hygiene::FIRST_SCOPE as usize));
    core_state.update_in_place(rt, |_, _| Ok((begun.into_obj(), ())))?;
    update_state_environment(rt, core_state, |_, env| replace_field(env, 4, realizing_async_ctx))?;
    let prefix = super::syntax::lean_name_owned(&mut rt.host, prefix);
    let nil = Obj::<lean_rt::view::List<lean_rt::view::Nat>>::list_of(std::iter::empty());
    super::boundary::set_core_decl_ngen(rt, core_state, Obj::<lean_rt::views::DeclNameGenerator>::new(prefix, Obj::<lean_rt::view::Nat>::small(1), nil))?;
    let is_outermost = rt.host.realizing.is_empty();
    rt.host.realizing.push(older.then_some(for_const));
    let info_enabled = std::mem::replace(&mut rt.elab().info.enabled, false);
    let hb = rt.elab().m.enter_realization_heartbeats();
    let init_hb = rt.elab().m.hb_core_init();
    let mut realize_ctx = call.core_context.to_owned().into_mut();
    realize_ctx.update_to_cold(|cold| {
        let mut cold = cold.into_mut();
        cold.set_quot_context(Obj::<lean::Name>::anonymous_impl());
        cold.set_curr_macro_scope(Obj::<lean_rt::view::Nat>::small(hygiene::FRONTEND_SCOPE as usize));
        cold.set_init_heartbeats(Obj::<lean_rt::view::Nat>::of_u64(init_hb));
        cold.into_obj()
    });
    let realize_ctx = realize_ctx.into_obj();
    let args = [meta_ctx.erase(), call.meta_state.to_owned().erase(), realize_ctx.clone().erase(), core_state.to_owned().erase(), Obj::scalar(0)];
    let start = rt.elab().realization_start();
    let layer = super::layers::enter(rt);
    let start_env_len = rt.elab().m.env().len();
    rt.elab().realizing.push(for_const);
    rt.elab().realizing_env_len.push(start_env_len);
    let outer_scope = std::mem::replace(&mut rt.elab().command_scope, hygiene::FRONTEND_SCOPE);
    let r: R<Obj<lean_rt::view::IoResult<Any>>> = hygiene::with_realization_scope(|| rt.apply_obj(realize, args));
    rt.elab().command_scope = outer_scope;
    rt.elab().realizing_env_len.pop();
    rt.elab().realizing.pop();
    let mut snapshot = None;
    let ended = lean_rt::calls::end_realization_state(rt, outer.clone(), core_state.get_owned(), realize_ctx, Erased);
    let r = (|| {
        match ended {
            Ok(s) => {
                let mut s = s.into_mut();
                s.set_next_macro_scope(outer.borrow().next_macro_scope().to_owned());
                let s = s.into_obj();
                core_state.update_in_place(rt, |_, _| Ok((s.clone(), ())))?;
                let env1 = {
                    let cur = core_state.get_owned().borrow().env().to_owned();
                    let cur = replace_field(cur.borrow(), 4, outer_async_ctx);
                    restore_extra_mod_uses(rt, env0.ref_handle(), cur)?
                };
                update_state_environment(rt, core_state, |_, _| env1)?;
                lean_rt::calls::realization_snapshot(rt, outer.borrow(), s.borrow()).and_then(|task| {
                    if let Some(t) = task.borrow().get() {
                        snapshot = Some(t.to_owned());
                    }
                    r
                })
            }
            Err(e) => Err(e),
        }
    })();
    rt.elab().m.leave_realization_heartbeats(hb);
    rt.elab().info.enabled = info_enabled;
    rt.host.realizing.pop();
    let realized = r.as_ref().is_ok_and(|o| o.borrow().obj_tag() == 0);
    let advanced = super::boundary::set_core_decl_ngen(rt, core_state, caller_gen).and_then(|()| advance_decl_ngen(rt, core_state));
    rt.elab().note_realized(n);
    let result = (|| {
        advanced?;
        let r = r?;
        if r.borrow().obj_tag() != 0 {
            return Ok(r);
        }
        drop(r);
        if rt.elab().m.find(n).is_none() {
            let s = format!("Lean.Meta.realizeConst: {} was not added to the environment", rt.elab().m.st_ref().names.display(n));
            return super::boundary::meta_error(rt, &s);
        }
        // Command runners capture their extension changes together when the command returns.
        if super::file_build() && !rt.host.command && !again {
            let env1 = core_state.get_owned().borrow().env().to_owned();
            let changed = changed_extensions(rt, env0.ref_handle(), Env::of(env1.borrow())?)?;
            let taken: Vec<_> = changed.into_iter().filter(|(name, _, _)|
                matches!(name.as_str(), "Lean.Meta.congrKindsExt" | "Lean.Meta.funIndInfoExt" | "Lean.defeqAttr" | "Lean.backwardDefeqAttr")
            ).collect();
            if !taken.is_empty() {
                let records = super::new_records(rt, &env0, env1.borrow(), &taken)?;
                let pairs: Vec<(String, Obj<lean_rt::view::Array<Any>>)> = records.borrow().iter()
                    .map(|pair| (pair.fst().as_str().to_owned(), pair.snd().to_owned())).collect();
                drop(records);
                for (record, entries) in pairs {
                    let elab = rt.elab();
                    let record = crate::record::Record::from_json(&mut elab.m.st().names, &crate::json::J::parse(&record))
                        .map_err(|e| lean_rt::interp::Trap(format!("realization metadata: {e}")))?;
                    // An enclosing realization can include a nested realization's same map entry.
                    if !elab.effects.entries.contains(&record) && let Some(logged) = elab.take_lean_record(record, &entries) {
                        retain_record_entries(rt, &logged, entries)?;
                    }
                }
            }
        }
        Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(Obj::scalar(0)))
    })();
    super::layers::leave_into(rt, layer, core_state)?;
    let (ext_replays, real_exts) = if realized {
        let env1 = core_state.get_owned().borrow().env().to_owned();
        let replays = capture_realization_ext_replays(rt, env0.ref_handle(), env1.borrow())?;
        let exts = Env::of(env1.borrow()).ok().map(|e| e.exts().to_owned());
        (replays, exts)
    } else {
        (Vec::new(), None)
    };
    drop(env0);
    // The realization's constants and records, the metadata just taken among them, are its memo.
    if realized {
        if is_outermost {
            rt.elab().record_realized_kernel_group(&start);
        }
        let fresh: Vec<Name> = if real_exts.is_some() {
            let e = rt.elab();
            std::iter::once(n)
                .chain(e.effects.consts.get(start.consts..).unwrap_or_default().iter().map(|c| c.name))
                .chain(e.aux_decls.get(start.aux_decls..).unwrap_or_default().iter().map(|d| d.name))
                .collect()
        } else {
            Vec::new()
        };
        rt.elab().memoize_realization(n, start, snapshot);
        if !ext_replays.is_empty() {
            rt.host.realization_ext_replays.insert(n, ext_replays);
        }
        let e = rt.elab();
        let made = e.command.realized_by[&n].consts.clone();
        for &m in made.iter() {
            e.note_realization_owner(m, for_const);
            e.note_realized(m);
        }
        if let Some(real_exts) = real_exts {
            for m in fresh {
                rt.host.realization_exts.insert(m, real_exts.clone());
            }
        }
    }
    result
}

/// The generator of the Core state `state` (borrowed) moved past a child (`wrapAsync`'s `mkChild`).
pub(super) fn advance_decl_ngen<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>) -> R<()> {
    let (prefix, idx, parents) = state.with_value(rt, |st| {
        let g = st.aux_decl_n_gen();
        (g.name_prefix().to_owned(), g.idx().small(), g.parent_idxs().to_owned())
    });
    let Some(idx) = idx else {
        return trap("a declaration name generator's index beyond a small number");
    };
    super::boundary::set_core_decl_ngen(rt, state, Obj::<lean_rt::views::DeclNameGenerator>::new(prefix, Obj::<lean_rt::view::Nat>::small(idx + 1), parents))
}

/// Attribute registration changes an IO reference. Retaining its value makes identity an exact key even
/// for the reference's copy-on-write maps; the sorted arrays depend only on that map and immutable globals.
fn registry_array<C: Core>(rt: &mut Rt<H<C>>, source_name: &str) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let f = rt.current();
    let source = if let Some(cached) = rt.host.exts.registries.get(&f) {
        cached.source
    } else {
        rt.find_str(source_name).expect("attribute registry reference")
    };
    let reference = rt.call_objs(source, Vec::new())?;
    let input = State::from(reference.borrow().as_any_ref().ok_or_else(|| lean_rt::interp::Trap("registry ref".into()))?.get_owned());
    drop(reference);
    if let Some(cached) = rt.host.exts.registries.get(&f)
        && cached.input == input
    {
        return Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(cached.output.clone().into_obj()));
    }
    // `EIO`'s result, owned.
    let result = rt.call_ir_values(f, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))])?;
    let result: Obj<lean_rt::view::IoResult<Any>> = result.downcast().map_err(Trap)?;
    if let Some(v) = result.borrow().ok() {
        let output = State::of(v);
        rt.host.exts.registries.insert(f, RegistryArray { source, input, output });
    }
    Ok(result)
}

lean_rt::prim! {
    fn simp_sets[C: Core](rt: H<C>, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        registry_array(rt, "Lean.Meta.simpExtensionMapRef")
    }
}

lean_rt::prim! {
    fn simproc_sets[C: Core](rt: H<C>, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        registry_array(rt, "Lean.Meta.Simp.simprocExtensionMapRef")
    }
}

lean_rt::prim! {
    fn grind_extensions[C: Core](rt: H<C>, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        registry_array(rt, "Lean.Meta.Grind.extensionMapRef")
    }
}

lean_rt::prim! {
    /// `importModules (imports) (opts) (trustLevel) (plugins) (leakEnv) (loadExts) (level) (arts)` in a running program:
    /// the environment of `imports` among the build's modules, a context of its own ([`realize::import_root_environment`]).
    /// There are no `.olean` files to load: plugins and import artifacts are refused, and no region is mapped, so
    /// `Environment.freeRegions` frees none.
    fn import_modules[C: Core](rt: H<C>, imports: Obj, opts: Obj, trust_level: u32, plugins: Obj, _leak_env: u8,
        load_exts: u8, level: u8, arts: Obj, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        import_modules_in(rt, imports.borrow(), opts.borrow(), trust_level, plugins.borrow(), load_exts != 0, level, arts.borrow())
    }
}

lean_rt::prim! {
    /// `mkEmptyEnvironment (trustLevel)` in a running program: the engine's environment of no imports, a context of its
    /// own as `importModules`' (Duper's `main` builds its problem's environment from it). Lean's would hold Lean's own
    /// constant map and extension states, which the engine does not take.
    fn mk_empty_environment[C: Core](rt: H<C>, trust_level: u32, _w: Erased) -> Obj<lean_rt::view::IoResult<Any>> {
        if rt.initializing > 0 {
            return Ok(Obj::<lean_rt::view::IoResult<Any>>::error(user_error("environment objects cannot be created during initialization")));
        }
        let opts = lean_rt::calls::options_empty(rt)?;
        match import_root_of(rt, (Vec::new(), OLeanLevel::Private, trust_level, false), opts.borrow().erase())? {
            Ok(env) => Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(env)),
            Err(e) => Ok(Obj::<lean_rt::view::IoResult<Any>>::error(State::adopt(e).into_obj())),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn import_modules_in<C: Core>(rt: &mut Rt<H<C>>, imports: Ref<'_>, opts: Ref<'_>, trust_level: u32, plugins: Ref<'_>, load_exts: bool, level: u8,
    arts: Ref<'_>) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let fail = |message: String| Ok(Obj::<lean_rt::view::IoResult<Any>>::error(user_error(&message)));
    if plugins.array_size() != 0 {
        return fail("importModules: leap loads no plugins".into());
    }
    if !arts.is_scalar() {
        return fail("importModules: leap reads no import artifacts".into());
    }
    let level = match level {
        0 => OLeanLevel::Exported,
        1 => OLeanLevel::Server,
        2 => OLeanLevel::Private,
        _ => return trap("importModules: an import level that is not an `OLeanLevel`"),
    };
    let mut list = Vec::new();
    for i in 0..imports.array_size() {
        let import = imports.array_get(i);
        let module = import.field(0);
        if module.is_scalar() {
            return fail("import failed, trying to import module with anonymous name".into());
        }
        let flag = |k: usize| import.scalar_field::<u8>(1, k) != 0;
        let (all, exported, meta) = (flag(0), flag(1), flag(2));
        list.push((super::syntax::native_name_ref(&mut rt.host, module), exported, all, meta));
    }
    // As Lean's `withImporting` runs the import: with the importing flag set, and the initializers' permission
    // (`enableInitializersExecution`) used up, whatever the import's outcome.
    let importing = lean_rt::calls::importing_ref(rt)?;
    let run_initializers = lean_rt::calls::run_initializers_ref(rt)?;
    // Both are `IO.Ref Bool`.
    let enabled = run_initializers.borrow().get_owned().erase().borrow().unbox() != 0;
    if load_exts && !enabled {
        return fail("`enableInitializersExecution` must be run before calling `importModules (loadExts := true)`".into());
    }
    // `IO.Ref.set`: the value taken, then the new one put.
    let set = |rt: &mut Rt<H<C>>, r: &Obj<lean_rt::view::StRef<Any>>, v: bool| {
        r.borrow().swap(rt, Obj::scalar(v as usize)).map(drop)
    };
    set(rt, &importing, true)?;
    let result = import_root_of(rt, (list, level, trust_level, load_exts), opts);
    set(rt, &importing, false)?;
    set(rt, &run_initializers, false)?;
    match result? {
        Ok(env) => Ok(Obj::<lean_rt::view::IoResult<Any>>::ok(env)),
        Err(e) => Ok(Obj::<lean_rt::view::IoResult<Any>>::error(State::adopt(e).into_obj())),
    }
}

/// `IO.userError message`.
fn user_error(message: &str) -> Obj {
    Obj::ctor(18, [Obj::string(message)], 0)
}

/// [`user_error`], its reference handed over.
fn user_error_raw(message: &str) -> O {
    user_error(message).into_raw()
}

/// The environment of import root `key` (`import_modules`): its context's again, or a new root's; an import Lean
/// reports as an error, as its `IO.Error`, owned.
fn import_root_of<C: Core>(rt: &mut Rt<H<C>>, key: realize::ImportKey, opts: Ref<'_>) -> R<Result<Obj, O>> {
    let env = match realize::reused_import_root(rt, &key, opts)? {
        Some(env) => env,
        None => {
            rt.host.exts.import_roots += 1;
            let root_name = Obj::<lean::Name>::of_str(&format!("_leap_import_root_{}", rt.host.exts.import_roots));
            let root = super::syntax::native_name_ref(&mut rt.host, root_name.borrow());
            let import_root = match rt.elab().m.import_root(root, &key.0, key.1 != OLeanLevel::Private, key.1 == OLeanLevel::Server) {
                Ok(r) => r,
                Err(crate::core::ImportRootError::Unknown(m)) => {
                    let m = rt.elab().m.st_ref().names.display(m);
                    return Ok(Err(user_error_raw(&format!("unknown module '{m}': not among the build's modules"))));
                }
                Err(crate::core::ImportRootError::Current(m)) => {
                    let m = rt.elab().m.st_ref().names.display(m);
                    return Ok(Err(user_error_raw(&format!("importModules: the imports reach {m}, the module the program is"))));
                }
                Err(crate::core::ImportRootError::NotLoaded(m)) => {
                    let m = rt.elab().m.st_ref().names.display(m);
                    return Ok(Err(user_error_raw(&format!("importModules: {m} is not loaded in this process, which imports only its own modules' dependencies"))));
                }
            };
            let names = |rt: &mut Rt<H<C>>, v: &[(Name, bool)]| -> Vec<(String, bool)> {
                v.iter().map(|&(n, private)| (rt.elab().m.st_ref().names.display(n), private)).collect()
            };
            let (view, order) = (names(rt, &import_root.view), names(rt, &import_root.order));
            // A module of the dependencies is imported from its image: one this process did not load (a build loads
            // those its modules import) has no entries here.
            module_indices(rt);
            let root_text = rt.elab().m.st_ref().names.display(root);
            if let Some((m, _)) = view.iter().find(|(m, _)| *m != root_text && !rt.host.exts.module_indices.contains_key(m) && !super::is_build_module(m)) {
                return Ok(Err(user_error_raw(&format!("importModules: {m} is not loaded in this process, which imports only its own modules' dependencies"))));
            }
            match realize::import_root_environment(rt, root, import_root.environment, &view, &order, key, opts)? {
                Ok(env) => env,
                Err(e) => return Ok(Err(e)),
            }
        }
    };
    Ok(Ok(env))
}

fn native_const_added_gen<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, name: Ref<'_>) -> R<usize> {
    if !rt.host.has_elab() {
        return Ok(0);
    }
    let checked = Env::of(env)?;
    if !checked.engine() {
        return Ok(0);
    }
    realize::with_environment(rt, checked, |rt| {
        let n = super::syntax::native_name_ref(&mut rt.host, name);
        if hidden(rt, checked, n) {
            return Ok(0);
        }
        let m = &rt.elab().m;
        let base = m.module_base_len();
        Ok(m.env().index_of(n).filter(|&i| i >= base && m.module_of(n).is_none()).map_or(0, |i| i - base + 1))
    })
}

lean_rt::prim! {
    /// `Lean.Environment.constAddedGen (env : @&) (n : @&) : Nat`.
    fn const_added_gen[C: Core](rt: H<C>, env: Ref, name: Ref) -> Obj {
        let cur: Obj = rt.fallback_fn((env, name))?;
        let cur_n = cur.borrow().downcast::<lean_rt::view::Nat>().ok()
            .and_then(|n| n.to_machine::<usize>()).unwrap_or(0);
        if cur_n != 0 {
            return Ok(cur);
        }
        let g = native_const_added_gen(rt, env, name)?;
        Ok(Obj::<lean_rt::view::Nat>::small(g).erase())
    }
}

lean_rt::prim! {
    /// `Lean.Environment.registerConstAdded (env : Environment) (n : Name) : Environment`.
    fn register_const_added[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        if native_const_added_gen(rt, env.borrow(), name.borrow())? != 0 {
            return Ok(env);
        }
        rt.fallback_fn((env, name))
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    compiler::register(rt);
    let ps: &[(&str, Typed<H<C>>)] = &[
        ("Leap.simpSets", simp_sets::<C>()),
        ("Leap.simprocSets", simproc_sets::<C>()),
        ("Leap.grindExtensions", grind_extensions::<C>()),
        ("Lean.Environment.find?", find::<C>()),
        ("Lean.Kernel.Environment.find?", kernel_find::<C>()),
        ("Lean.importModules", import_modules::<C>()),
        ("Lean.mkEmptyEnvironment", mk_empty_environment::<C>()),
        ("Lean.Elab.IO.processCommandsIncrementally", process_commands_incrementally::<C>()),
        ("Lean.Environment.contains", contains::<C>()),
        ("Lean.Environment.findConstVal?", find_const_val::<C>()),
        ("Lean.Environment.findTask", find_task::<C>()),
        ("Lean.Environment.findAsync?", find_async::<C>()),
        ("Lean.Environment.isImportedConst", is_imported_const::<C>()),
        ("Lean.Environment.containsOnBranch", is_imported::<C>()),
        ("Lean.Environment.getModuleIdxFor?", module_idx::<C>()),
        ("Lean.Environment.getModuleIdx?", module_idx_of_name::<C>()),
        ("Lean.Kernel.isDiagnosticsEnabled", kernel_diag::<C>()),
        ("Lean.Environment.enableRealizationsForConst", realize::enable::<C>()),
        ("Lean.Environment.constAddedGen", const_added_gen::<C>()),
        ("Lean.Environment.registerConstAdded", register_const_added::<C>()),
        ("Lean.Environment.replayConsts", replay_consts::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateImpl", get_state_impl::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe", get_state_unsafe::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe._redArg", get_state_unsafe_red_arg::<C>()),
        ("_private.Lean.Elab.App.0.Lean.Elab.Term.reverseFieldLookup", reverse_field_lookup::<C>()),
        ("Leap.throwDottedNoExpectedType", throw_dotted_no_expected_type::<C>()),
        ("Lean.PersistentEnvExtension.getState._redArg", persistent_state::<C>()),
        ("Lean.SimplePersistentEnvExtension.getState._redArg", simple_state::<C>()),
        ("Lean.PersistentEnvExtension.getModuleEntries._redArg", get_module_entries::<C>()),
        ("Lean.PersistentEnvExtension.getModuleIREntries._redArg", get_module_ir_entries::<C>()),
        ("Lean.MapDeclarationExtension.find?._redArg", map_declaration_find::<C>()),
        ("Lean.EnumAttributes.getValue._redArg", enum_attributes_get_value::<C>()),
        ("Lean.MapDeclarationExtension.contains._redArg", map_declaration_contains::<C>()),
        ("Lean.TagDeclarationExtension.isTagged", tag_declaration_contains::<C>()),
        ("Lean.TagAttribute.hasTag", attribute_has_tag::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl", modify_state_impl::<C>()),
        ("_private.Lean.Environment.0.Lean.EnvExtension.setStateImpl", set_state_impl::<C>()),
    ];
    for &(n, f) in ps {
        rt.over_typed(n, f);
    }
    rt.over_sig(register_persistent_extension::<C>());
    rt.over_sig(realize::isolated::<C>());
    rt.over_sig(original_kind::<C>());
    rt.over_sig(add_decl::<C>());
    rt.over_sig(realize_const::<C>());
    // Their bodies serve each arity they are called at.
    rt.over("Std.DHashMap.Internal.Raw₀.contains", realize::modules_contains, Own::Borrow);
    rt.over("Lean.compileDecls", compile_decls, Own::Borrow);
    rt.over("_private.Lean.Environment.0.Lean.Kernel.Environment.add", kernel_env_add, Own::Borrow);
    for n in ["Lean.ParametricAttribute.getParamFromExt?", "Lean.ParametricAttribute.getParamFromExt?._redArg"] {
        rt.over(n, parametric_attribute_get, Own::Borrow);
    }
    let specialized: &[(&str, Prim<H<C>>)] = &[
        ("Lean.Environment.realizeValue", realize::value),
        ("Lean.ConstMap.find?", smap_find),
        ("Lean.ConstMap.find?'", smap_find),
        ("Lean.ConstMap.contains", smap_contains),
        ("Lean.SMap.find?", smap_find),
        ("Lean.SMap.find?'", smap_find),
        ("Lean.SMap.contains", smap_contains),
    ];
    for (n, f) in specialized {
        rt.over_specialized(n, *f, Own::Borrow);
    }
    for n in ["Lean.ConstMap.insert", "Lean.SMap.insert", "Lean.SMap.insert'"] {
        rt.over_specialized(n, smap_insert, Own::Decl);
    }
    maps::register(rt);
}

#[cfg(test)]
#[path = "env_tests.rs"]
mod tests;

#[cfg(test)]
mod import_tests {
    use super::*;

    #[test]
    fn find_memo_answers_only_under_the_stamp_of_its_entry() {
        let mut st = crate::env::Store::empty();
        let x = st.names.of("A.x");
        let mut m = crate::meta::Meta::new(st, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        let mut memo = FindMemo::default();
        let bindings = Bindings::default();
        let (name, value) = (Obj::<lean::Name>::of_str("A.x").erase(), Obj::ctor(0, [], 0));
        let stamp = |memo: &mut FindMemo, m: &crate::meta::Meta, b: &Bindings| {
            let (found, revision) = m.find_revision();
            if memo.stamped(found, revision, b) { memo.generation } else { memo.restamp(found.clone(), revision, b.clone()) }
        };
        let g = stamp(&mut memo, &m, &bindings);
        let name_ref = name.borrow();
        memo.insert(name_ref, &bindings, false, g, State::of(value.borrow()));
        assert_eq!(stamp(&mut memo, &m, &bindings), g);
        let i = memo.get(name_ref, &bindings, false, g).expect("the entry");
        assert!(memo.entries[i].value.ref_handle().same(value.borrow()));
        // A form made for the entry goes with it.
        memo.entries[i].forms[Form::Info as usize] = Some(State::from(some_obj(value.clone())));
        assert_eq!(memo.get(name_ref, &bindings, true, g), None);
        // A constants map with other bindings.
        let mut bound = bindings.clone();
        bound.insert(x.0, Binding::new(x, 1, None));
        assert_eq!(memo.get(name_ref, &bound, false, g), None);
        // Other bindings in force, and back to the entry's: the entry stays stale.
        let g1 = stamp(&mut memo, &m, &bound);
        let g2 = stamp(&mut memo, &m, &bindings);
        assert!(g < g1 && g1 < g2);
        assert_eq!(memo.get(name_ref, &bindings, false, g2), None);
        // Another engine state.
        memo.insert(name_ref, &bindings, false, g2, State::of(value.borrow()));
        m.set_hidden_names(&[x]);
        let g3 = stamp(&mut memo, &m, &bindings);
        assert!(g3 > g2);
        assert_eq!(memo.get(name_ref, &bindings, false, g3), None);
        // A new declaration's record of found constants.
        memo.insert(name_ref, &bindings, false, g3, State::of(value.borrow()));
        m.reset();
        assert!(stamp(&mut memo, &m, &bindings) > g3);
        memo.clear();
    }

    #[test]
    fn epoch_cache_eviction_keeps_borrowed_maps_until_their_environment_dies() {
        let mut exts = Exts::default();
        let version = exts.push_version(Default::default(), 0);
        let map = Obj::ctor(0, [version.erase()], 0);
        let map_addr = map.borrow().addr();
        let cache = lean_rt::obj::Holder::default();
        cache.keep(map.clone());
        let payload = Constants {
            bindings: Default::default(),
            epoch_scope: 7,
            extra: None,
            materialized: std::cell::Cell::new((0, map_addr)),
            imported: imported_consts_handle(&exts, Persistent::empty_array().get()),
            async_consts: std::array::from_fn(|_| std::cell::Cell::new((0, 0))),
            cache,
            retired: exts.retired_objects.clone(),
            live: exts.live_epochs.clone(),
            _scope: None,
        };
        *exts.live_epochs.borrow_mut().entry(realize::epoch(7)).or_insert(0) += 1;
        let consts = Obj::<lean_rt::containers::External<Constants>>::new(payload).erase();
        let consts_at = consts.borrow().addr();
        let saved = State::from(Obj::ctor(0, [consts], 0));
        exts.envs.insert(0, saved.clone());
        exts.module_constant_map = Some((0, 7, 0, State::from(map)));
        exts.clear_envs();
        exts.module_constant_map = None;
        assert!(exts.retired_objects.borrow().is_empty());
        assert_eq!(constants_data(saved.ref_handle().field(0)), 7);
        // Lean's own constant map, of an environment Lean code made.
        let lean_map = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0)], 0);
        assert_eq!(constants_data(lean_map.borrow()), 0);
        drop(lean_map);
        assert_eq!(saved.ref_handle().field(0).addr(), consts_at);
        assert_eq!(constants_ref(saved.ref_handle().field(0)).materialized.get().1, map_addr);
        drop(saved);
        assert!(exts.live_epochs.borrow().is_empty());
        assert_eq!(exts.retired_objects.borrow().iter().map(|o| o.ref_handle().addr()).collect::<Vec<_>>(), [map_addr]);
        assert!(exts.free_versions.is_empty());
        exts.end_declaration();
        assert!(exts.retired_objects.borrow().is_empty());
        assert_eq!(exts.free_versions, [1]);
    }

    #[test]
    fn extension_entry_index_preserves_first_match_and_absence() {
        let make = |n: &str, value: usize| Obj::ctor(0, [Obj::<lean::Name>::of_str(n).erase(), Obj::scalar(value)], 0);
        let entries = Obj::array([make("A", 1), make("B", 2), make("A", 3)].into_iter());
        let root = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), entries], 0);
        let index = Images::index_entries(root.borrow().field(lean_rt::region::module_data::ENTRIES));
        for name in ["A", "B", "missing"] {
            assert_eq!(index.get(name).map(|es| es.addr()), Images::entries(root.borrow(), name).map(|es| es.addr()));
        }
    }

    /// Whether `a` and `b` are equal values: the same constructors, scalars, arrays, closures, strings and numbers.
    pub(super) fn same(a: Ref<'_>, b: Ref<'_>) -> bool {
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            if a.same(b) { continue; }
            if a.is_scalar() || b.is_scalar() { return false; }
            match (a.object_kind(), b.object_kind()) {
                (ObjKind::Ctor(t), ObjKind::Ctor(u)) => {
                    let n = a.num_objs();
                    if t != u || n != b.num_objs() || a.scalars() != b.scalars() { return false; }
                    for i in 0..n { todo.push((a.field(i), b.field(i))); }
                }
                (ObjKind::Array, ObjKind::Array) => {
                    if a.array_size() != b.array_size() { return false; }
                    for i in 0..a.array_size() { todo.push((a.array_get(i), b.array_get(i))); }
                }
                (ObjKind::Closure, ObjKind::Closure) => {
                    if a.closure_info() != b.closure_info() { return false; }
                    todo.extend(a.children().zip(b.children()));
                }
                (ObjKind::String, ObjKind::String) => if a.str() != b.str() { return false },
                (ObjKind::BigNum, ObjKind::BigNum) => {
                    let big = |n: Ref<'_>| n.downcast::<lean_rt::view::Nat>().expect("a number").big();
                    if big(a) != big(b) { return false; }
                }
                (t, u) if t != u => return false,
                _ => panic!("unexpected extension data"),
            }
        }
        true
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn declaration_extension_queries_match_lean_on_imported_and_local_names() {
        use lean_rt::typed::Arg;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut e, |rt| {
                let env_root = environment(rt, Name::ANON).unwrap();
                let env = env_root.ref_handle();
                let lt = rt.find_str("Lean.Name.quickLt").unwrap();
                rt.fns[lt as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[lt as usize].host = false;
                for (ext_name, pair) in [("Lean.projectionFnInfoExt", true), ("Lean.noConfusionExt", true), ("Lean.auxRecExt", false), ("Lean.protectedExt", false)] {
                    let ext_f = rt.find_str(ext_name).expect("declaration extension");
                    let ext = rt.call_objs(ext_f, Vec::new()).unwrap();
                    let queries: &[(&str, Typed<MetaHost<Native>>, bool)] = if pair { &[
                        ("Lean.MapDeclarationExtension.find?._redArg", map_declaration_find::<Native>(), false),
                        ("Lean.MapDeclarationExtension.contains._redArg", map_declaration_contains::<Native>(), true),
                    ] } else { &[("Lean.TagDeclarationExtension.isTagged", tag_declaration_contains::<Native>(), true)] };
                    for &(query, native, boolean) in queries {
                        let f = rt.find_str(query).unwrap();
                        for name in ["Prod.fst", "Prod.snd", "Lean.Environment.base", "Nat.noConfusion", "Nat.casesOn", "Nat.add", "Nat.rec", "DeclarationExtensionTest.absent"] {
                            let name = Obj::<lean::Name>::of_str(name);
                            let mk_args = |level: u64| {
                                use lean_rt::typed::Value;
                                let (e0, e1, e2) = (Value::Obj(ext.clone()), Value::Obj(env.to_owned()), Value::Obj(name.clone().erase()));
                                let z = Value::Obj(Obj::scalar(0));
                                if !pair || boolean { vec![e0, e1, e2, z] }
                                else { vec![e0, e1, e2, z, Value::Scalar(level)] }
                            };
                            for level in 0..3 {
                                assert_eq!(rt.arity(f), Some(mk_args(level).len()));
                                if boolean {
                                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                                    rt.fns[f as usize].host = false;
                                    let expected = rt.call_values_scalar(f, mk_args(level)).unwrap();
                                    rt.fns[f as usize].kind = lean_rt::interp::Kind::prim(native.imp, Own::Typed(native.sig));
                                    rt.fns[f as usize].host = true;
                                    let actual = rt.call_values_scalar(f, mk_args(level)).unwrap();
                                    assert_eq!(actual, expected, "{ext_name} {query}");
                                } else {
                                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                                    rt.fns[f as usize].host = false;
                                    let expected = rt.call_values(f, mk_args(level)).unwrap();
                                    rt.fns[f as usize].kind = lean_rt::interp::Kind::prim(native.imp, Own::Typed(native.sig));
                                    rt.fns[f as usize].host = true;
                                    let actual = rt.call_values(f, mk_args(level)).unwrap();
                                    assert!(same(actual.borrow(), expected.borrow()), "{ext_name} {query}");
                                }
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn constant_cache_preserves_visibility_and_replaced_declarations() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let name = e.m.st.names.of("CacheTest.identity");
            let prop = e.m.st.prop();
            let var = e.m.st.bvar(0);
            let ty = e.m.st.pi(Name::ANON, crate::expr::BI::Default, prop, prop);
            let value = e.m.st.lam(Name::ANON, crate::expr::BI::Default, prop, var);
            e.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, crate::modules::Exported::AsIs);
            let original = e.m.env.get(&e.m.st, name).unwrap().clone();
            layer.rt.with_test_elab(&mut e, |rt| {
                let full = constant_info(&mut rt.host, name).unwrap();
                assert_eq!(full.ref_handle().obj_tag(), 1);
                let env = environment(rt, Name::ANON).unwrap();
                let query = super::super::syntax::lean_name_owned(&mut rt.host, name);
                let query = query.borrow().erase();
                assert_eq!(environment_contains(rt, Env::lean(env.ref_handle()), query, false).unwrap(), 1);
                assert_eq!(environment_contains(rt, Env::lean(env.ref_handle()), query, false).unwrap(), 1);
                rt.elab().command.async_realized.insert(name);
                assert_eq!(environment_contains(rt, Env::lean(Env::lean(env.ref_handle()).get()), query, true).unwrap(), 0);
                assert_eq!(environment_contains(rt, Env::lean(Env::lean(env.ref_handle()).get()), query, false).unwrap(), 1);
                rt.elab().branch_realized.insert(name);
                assert_eq!(environment_contains(rt, Env::lean(Env::lean(env.ref_handle()).get()), query, true).unwrap(), 1);
                rt.elab().command.async_realized.clear();
                rt.elab().branch_realized.clear();
                rt.elab().m.aux.push(crate::env::Const { kind: Kind::Axiom, ..original }, crate::modules::Exported::AsIs);
                let axiom = constant_info(&mut rt.host, name).unwrap();
                assert_eq!(axiom.ref_handle().obj_tag(), 0);
                rt.elab().m.aux.clear();
                rt.host.hs.end_declaration();
                enter_module(rt, &[], &[], |_| true);
                assert_eq!(constant_info(&mut rt.host, name).map(|c| c.addr()), Some(full.addr()));
                rt.elab().m.set_hidden_names(&[name]);
                assert!(constant_info(&mut rt.host, name).is_none());
                rt.elab().m.set_hidden_names(&[]);
                rt.elab().m.env.forget(name);
                rt.elab().m.add_const(crate::env::Const { name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                let replacement = constant_info(&mut rt.host, name).unwrap();
                assert_eq!(replacement.ref_handle().obj_tag(), 0);
                let replacement_ty = replacement.ref_handle().field(0).field(0).field(2);
                let actual = super::super::handles::to_expr(&mut rt.host, replacement_ty).unwrap();
                assert_eq!(actual, rt.elab().m.st.persist(prop).unwrap());
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn summary_exporters_capture_their_scoped_extensions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let rt = &mut layer.rt;
            let registered = lean_rt::calls::pexts_ref(rt).unwrap().borrow().get_owned();
            let ext = |name: &str| registered.borrow().iter()
                .find(|p| name_text(p.name().erase()) == name).expect("test extension");
            let exporter = summary_exporter(rt);
            for name in ["Lean.Meta.instanceExtension", "Lean.Meta.simpExtension"] {
                let main = ext(name);
                let summary = ext(&format!("{name}.moduleSummary"));
                let captured = summarized_extension(exporter, summary.export_entries_fn()).unwrap();
                assert_eq!(ext_idx(captured.field(0)), ext_idx(main.to_env_extension().erase()));
                assert!(summarized_extension(exporter, main.export_entries_fn()).is_none());
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn scoped_prefix_replays_deferred_entries_against_the_completed_state() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            // The IR comes from the toolchain. Give evalConstCheck the matching declaration types.
            let tactics = ["Lean.Elab.Tactic.evalSkip", "Lean.Elab.Tactic.evalDone", "Lean.Elab.Tactic.evalAssumption"];
            let tactic = e.m.st.names.of("Lean.Elab.Tactic.Tactic");
            let ty = e.m.st.cnst(tactic, &[]);
            for decl in tactics {
                let name = e.m.st.names.of(decl);
                e.m.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
            }
            layer.rt.with_test_elab(&mut e, |rt| {
                let registered = lean_rt::calls::pexts_ref(rt).unwrap().borrow().get_owned().erase();
                let registered = registered.borrow();
                let ext = |name: &str| (0..registered.array_size()).map(|k| registered.array_get(k))
                    .find(|p| name_text(p.field(1)) == name).expect("test extension");
                let env = environment(rt, Name::ANON).unwrap();
                let opts = lean_rt::calls::options_empty(rt).unwrap();
                let ctx = Obj::ctor(0, [env.into_obj(), opts.erase()], 0);
                let first = rt.host.exts.imports.extend(0, ImportSource::Image(0, false));
                let second = rt.host.exts.imports.extend(first, ImportSource::Image(1, false));
                let ns = Obj::<lean::Name>::of_str("ImportTest");
                let scoped = |e| Obj::<lean::ScopedEntry<Any>>::scoped(ns.clone(), e).erase();
                let global = |e| Obj::<lean::ScopedEntry<Any>>::global(e).erase();

                // A lazy scoped parser captures the category table of the complete global fold.
                let p = ext("Lean.Parser.parserExtension");
                let i = ext_idx(p.field(0));
                let descr = scoped_descr(rt, i).unwrap().unwrap();
                let to_entry = descr.ref_handle().field(3);
                let parser = |cat, name| {
                    let info = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), Obj::<lean::FirstTokens>::unknown().erase()], 0);
                    Obj::<lean::ParserExtensionEntry>::parser(cat, Obj::of_str(name), true,
                        Obj::ctor(0, [info, Obj::scalar(0)], 0), Obj::small(1024)).erase()
                };
                fn captures(root: Ref<'_>, categories: Ref<'_>) -> usize {
                    let mut todo = vec![root];
                    let mut thunks = FxHashSet::default();
                    while let Some(node) = todo.pop() {
                        if let GraphNode::Thunk = node.graph_node() {
                            let (_, fun) = node.cell_contents().unwrap();
                            assert!(fun.unwrap().borrow().children().any(|o| o.same(categories)));
                            thunks.insert(node.addr());
                        } else {
                            todo.extend(node.children());
                        }
                    }
                    thunks.len()
                }
                let entry = parser(Obj::of_str("term"), "ImportTest.parser");
                let category = Obj::<lean::ParserExtensionEntry>::category(Obj::of_str("newCategory"), Obj::of_str("ImportTest.newCategory"), 0);
                let a = Obj::array([scoped(rt.apply_obj(to_entry.to_owned(), [entry]).unwrap())].into_iter()).persist();
                let b = Obj::array([global(rt.apply_obj(to_entry.to_owned(), [category.erase()]).unwrap())].into_iter()).persist();
                let image = |_: &mut Rt<H<Native>>, m: usize, _| Ok([a, b][m]);
                let mut previous: Option<Obj> = None;
                for target in [first, second] {
                    let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), target, image).unwrap();
                    let key = rt.host.exts.cached_entry_key(i, target).unwrap();
                    let prefix = &rt.host.exts.scoped_imports[&i].states[&key];
                    let deferred = prefix.deferred.ref_handle();
                    assert!(deferred.field(0).same(a.array_get(0)) && deferred.field(1).is_scalar());
                    let categories = prefix.global.ref_handle().downcast::<lean::ParserExtensionState>().unwrap().categories();
                    assert!(!previous.as_ref().is_some_and(|p| p.borrow().same(categories.erase())));
                    assert_eq!(captures(got.ref_handle().field(1), categories.erase()), 1);
                    previous = Some(categories.erase().to_owned());
                }

                // Both lazy parsers see the category declared in the saved prefix. Inserting
                // the first parser updates its tables without changing the second parser's view.
                let third = rt.host.exts.imports.extend(second, ImportSource::Image(2, false));
                let cat = Obj::<lean::Name>::of_str("newCategory");
                let parsers = ["ImportTest.one", "ImportTest.two"].map(|name| {
                    global(rt.apply_obj(to_entry.to_owned(), [parser(cat.clone(), name)]).unwrap())
                });
                let c = Obj::array(parsers.into_iter()).persist();
                let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), third,
                    |_, m, _| Ok([a, b, c][m])).unwrap();
                let state = got.ref_handle().field(0).field(0).field(0).downcast::<lean::ParserExtensionState>().unwrap();
                let (_, category) = super::super::phm::phm_find(state.categories(), lean_rt::name::hash(cat.borrow()),
                    |k| Ok::<_, std::convert::Infallible>(lean_rt::name::eq(cat.borrow(), k))).unwrap().unwrap();
                assert_eq!(captures(category.tables().leading_parsers().erase(), previous.unwrap().borrow()), 2);

                // A keyed cache hit after a miss must not be inserted ahead of the deferred entry.
                let p = ext("Lean.Elab.Tactic.tacticElabAttribute");
                let i = ext_idx(p.field(0));
                let descr = scoped_descr(rt, i).unwrap().unwrap();
                let [_, decode, _] = scoped_globals(rt, descr.ref_handle()).unwrap();
                assert!(decode.same(descr.ref_handle().field(2)));
                assert_eq!(Some(decode.closure_info().unwrap().0), rt.host.exts.keyed_decls_decode_fn);
                let alpha = |decl| Obj::ctor(0, [ns.clone().erase(), Obj::<lean::Name>::of_str(decl).erase()], 0);
                let a = Obj::array([scoped(alpha(tactics[0])), scoped(alpha(tactics[1]))].into_iter()).persist();
                let b = Obj::array([scoped(alpha(tactics[2]))].into_iter()).persist();
                for entry in [a.array_get(0), b.array_get(0)] {
                    let value = entry.field(1);
                    let out = rt.apply_obj(decode.to_owned(), [Obj::scalar(0), value.to_owned(), ctx.clone(), Obj::scalar(0)]).unwrap();
                    let decoded = est_value_obj(rt, out, "keyed decode").unwrap();
                    rt.host.exts.cached_keyed_decodes.insert((i, value.addr()), State::from(decoded));
                }
                let image = |_: &mut Rt<H<Native>>, m: usize, _| Ok([a, b][m]);
                let mut tail = None;
                for target in [first, second] {
                    let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), target, image).unwrap();
                    let key = rt.host.exts.cached_entry_key(i, target).unwrap();
                    let deferred = rt.host.exts.scoped_imports[&i].states[&key].deferred.ref_handle();
                    if target == first {
                        assert!(deferred.field(0).same(a.array_get(1)) && deferred.field(1).is_scalar());
                        tail = Some(deferred.addr());
                    } else {
                        assert!(deferred.field(0).same(b.array_get(0)));
                        assert_eq!(Some(deferred.field(1).addr()), tail);
                    }
                    let entries = Obj::array([a, b].into_iter().take(if target == first { 1 } else { 2 }).map(|x| x.to_owned()));
                    let out = rt.apply_obj(p.field(2).to_owned(), [entries, ctx.clone(), Obj::scalar(0)]).unwrap();
                    let expected = est_value_obj(rt, out, "keyed import").unwrap();
                    assert!(same(got.ref_handle().field(1), expected.borrow().field(1)));
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn imported_prefixes_preserve_reader_units_and_fraction() {
        use lean_rt::prims::sys::thunk_force;
        use lean_rt::view::Array;
        use crate::units::{self, Path};
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut e, |rt| {
                let names = || Obj::array_of(["Prefix.a", "Prefix.b"].into_iter().map(|name| {
                    Obj::array_of(std::iter::once(Obj::<lean::Name>::of_str(name)))
                }));
                let imported = rt.with_imported_thunks(|rt| lean_rt::calls::imported_extra_consts(rt, names())).unwrap();
                let local = lean_rt::calls::imported_extra_consts(rt, names()).unwrap();
                let lean::ImportedTreeView::Lazy(root) = imported.borrow().tree().view() else { panic!("shared root") };
                let lean::ImportedTreeView::Lazy(own) = local.borrow().tree().view() else { panic!("local root") };
                assert!(root.children().is_imported_thunk());
                assert!(!own.children().is_imported_thunk());

                // Flush a nonzero fraction before a first force. The next
                // store probe must cross exactly the same boundary on reuse.
                for _ in 0..2 {
                    rt.elab().m.set_heartbeats(0);
                    let cost = units::cost();
                    units::unit(Path::Store);
                    units::unit(Path::Store);
                    let before = rt.elab().m.heartbeats();
                    let paths = units::by_path();
                    let children = thunk_force(rt, root.children()).unwrap();
                    let children = children.borrow().downcast::<Array<lean::ImportedTree<Any>>>().unwrap();
                    let mut children = children.iter();
                    let child = children.next().unwrap();
                    assert!(children.next().is_none());
                    let lean::ImportedTreeView::Lazy(prefix) = child.view() else { panic!("shared prefix") };
                    assert!(prefix.children().is_imported_thunk());
                    assert_eq!(thunk_force(rt, prefix.children()).unwrap().borrow().array_size(), 2);
                    assert_eq!(rt.elab().m.heartbeats(), before);
                    assert_eq!(units::by_path(), paths);
                    units::unit(Path::Store);
                    assert_eq!(rt.elab().m.heartbeats(), (units::cost() - cost) / 1000);
                }
                let before = rt.elab().m.heartbeats();
                let first = thunk_force(rt, own.children()).unwrap();
                let charged = rt.elab().m.heartbeats();
                assert!(charged > before);
                let again = thunk_force(rt, own.children()).unwrap();
                assert!(first.borrow().same(again.borrow()));
                assert_eq!(rt.elab().m.heartbeats(), charged);
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parser_prefix_materializes_distinct_env_bound_thunks_and_publishes_escaped() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut e, |rt| {
                let registered = lean_rt::calls::pexts_ref(rt).unwrap().borrow().get_owned().erase();
                let registered = registered.borrow();
                let p = (0..registered.array_size()).map(|k| registered.array_get(k))
                    .find(|p| name_text(p.field(1)) == "Lean.Parser.parserExtension").expect("parserExtension");
                let i = ext_idx(p.field(0));
                let descr = scoped_descr(rt, i).unwrap().unwrap();
                let to_entry = descr.ref_handle().field(3);
                let global = |e| Obj::<lean::ScopedEntry<Any>>::global(e).erase();
                let ns = Obj::<lean::Name>::of_str("PrefixTest");
                let scoped = |e| Obj::<lean::ScopedEntry<Any>>::scoped(ns.clone(), e).erase();

                let cat = Obj::<lean::Name>::of_str("prefixCat");
                let mk_parser = |name: &str, ft: Obj<lean::FirstTokens>| {
                    let info = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), ft.erase()], 0);
                    Obj::<lean::ParserExtensionEntry>::parser(
                        cat.clone(),
                        Obj::<lean::Name>::of_str(name),
                        true,
                        Obj::ctor(0, [info, Obj::scalar(0)], 0),
                        Obj::small(1024),
                    ).erase()
                };
                let multi_ft = Obj::<lean::FirstTokens>::tokens(Obj::list_of([
                    Obj::<lean_rt::view::Str>::string_of("("),
                    Obj::<lean_rt::view::Str>::string_of("["),
                ].into_iter()));
                let img = Obj::array([
                    global(rt.apply_obj(to_entry.to_owned(), [Obj::<lean::ParserExtensionEntry>::token(Obj::<lean_rt::view::Str>::string_of("prefixTok")).erase()]).unwrap()),
                    global(rt.apply_obj(to_entry.to_owned(), [Obj::<lean::ParserExtensionEntry>::kind(Obj::<lean::Name>::of_str("PrefixTest.kind")).erase()]).unwrap()),
                    global(rt.apply_obj(to_entry.to_owned(), [Obj::<lean::ParserExtensionEntry>::category(cat.clone(), Obj::<lean::Name>::of_str("PrefixTest.cat"), 0).erase()]).unwrap()),
                    global(rt.apply_obj(to_entry.to_owned(), [mk_parser("PrefixTest.multi", multi_ft)]).unwrap()),
                    global(rt.apply_obj(to_entry.to_owned(), [mk_parser("PrefixTest.eps", Obj::<lean::FirstTokens>::epsilon())]).unwrap()),
                    scoped(rt.apply_obj(to_entry.to_owned(), [mk_parser("PrefixTest.scoped", Obj::<lean::FirstTokens>::unknown())]).unwrap()),
                ].into_iter()).persist();
                // Simulate a certified `.olean` image entry array.
                drop(realize::imported_state(rt, img, Ref::scalar(0)).unwrap());

                let layer_id = rt.host.exts.imports.extend(0, ImportSource::Image(0, false));
                let env1 = environment(rt, Name::ANON).unwrap();
                let opts1 = lean_rt::calls::options_empty(rt).unwrap().erase();
                let opts2 = Obj::ctor(1, [Obj::ctor(0, [Obj::<lean::Name>::of_str("prefixOpt").erase(), Obj::ctor(0, [Obj::string("v")], 0)], 0), opts1.clone()], 0);
                let ctx1 = Obj::ctor(0, [env1.clone().into_obj(), opts1.clone()], 0);
                let ctx2 = Obj::ctor(0, [env1.into_obj(), opts2.clone()], 0);

                let (s1, purity1) = scoped_state(rt, p, descr.ref_handle(), ctx1.borrow(), layer_id, |_, _, _| Ok(img)).unwrap();
                let (s2, purity2) = scoped_state(rt, p, descr.ref_handle(), ctx2.borrow(), layer_id, |_, _, _| Ok(img)).unwrap();
                // Parser thunks capture the environment, including its realization context ref.
                assert_eq!(purity1, ImportPurity::EscapedWithRefs);
                assert_eq!(purity2, ImportPurity::EscapedWithRefs);

                let _pub1 = ImportState { entries: None, payload: s1.clone(), scoped_layer: Some(layer_id), is_scoped: true, previous: None, purity: purity1 }.publish(rt, i).unwrap();
                let _pub2 = ImportState { entries: None, payload: s2.clone(), scoped_layer: Some(layer_id), is_scoped: true, previous: None, purity: purity2 }.publish(rt, i).unwrap();

                let extract_thunks = |root: Ref<'_>, want_opts: Ref<'_>| -> FxHashSet<usize> {
                    let mut todo = vec![root];
                    let mut out = FxHashSet::default();
                    while let Some(n) = todo.pop() {
                        if let GraphNode::Thunk = n.graph_node() {
                            assert_eq!(n.cell_context(), lean_rt::obj::ESCAPED_CONTEXT);
                            let (_, fun) = n.cell_contents().unwrap();
                            let f = fun.unwrap();
                            assert!(n.is_imported_thunk());
                            assert!(f.borrow().children().any(|c| c.same(want_opts)));
                            out.insert(n.addr());
                        } else {
                            todo.extend(n.children());
                        }
                    }
                    out
                };
                let t1 = extract_thunks(s1.ref_handle(), opts1.borrow());
                let t2 = extract_thunks(s2.ref_handle(), opts2.borrow());
                // 3 parsers total: multi (shared across "(" and "["), eps, and scoped.
                assert_eq!(t1.len(), 3);
                assert_eq!(t2.len(), 3);
                // Distinct materializations must share ZERO thunks.
                assert!(t1.is_disjoint(&t2));

                // Generic IR fallback (`parser_lazy_fns = None`): must also keep `ctx`-bound parser
                // thunks out of shared prefix/finalized/dependency caches so `opts1` and `opts2` stay distinct.
                let saved_lazy_fns = rt.host.exts.parser_lazy_fns.take();
                rt.host.exts.scoped_imports.get_mut(&i).unwrap().parser_prefixes.clear();
                let states_before = rt.host.exts.scoped_imports[&i].states.len();
                let (g1, g_purity1) = scoped_state(rt, p, descr.ref_handle(), ctx1.borrow(), layer_id, |_, _, _| Ok(img)).unwrap();
                let (g2, g_purity2) = scoped_state(rt, p, descr.ref_handle(), ctx2.borrow(), layer_id, |_, _, _| Ok(img)).unwrap();
                assert_eq!(rt.host.exts.scoped_imports[&i].states.len(), states_before);
                assert!(rt.host.exts.scoped_imports[&i].finalized.is_empty());
                assert!(!rt.host.exts.dependency_states.contains_key(&(layer_id, i)));
                let gpub1 = ImportState { entries: None, payload: g1, scoped_layer: Some(layer_id), is_scoped: true, previous: None, purity: g_purity1 }.publish(rt, i).unwrap();
                let gpub2 = ImportState { entries: None, payload: g2, scoped_layer: Some(layer_id), is_scoped: true, previous: None, purity: g_purity2 }.publish(rt, i).unwrap();
                let gt1 = extract_thunks(gpub1.ref_handle(), opts1.borrow());
                let gt2 = extract_thunks(gpub2.ref_handle(), opts2.borrow());
                assert_eq!(gt1.len(), 3);
                assert_eq!(gt2.len(), 3);
                assert!(gt1.is_disjoint(&gt2));
                rt.host.exts.parser_lazy_fns = saved_lazy_fns;

                // Cached `import_state` (checked/frozen reads) must be evicted on `forget_states` /
                // `forget_import_option_states` so initializer changes or new header options rebuild fresh state.
                let ext = p.field(0);
                let cached_is1 = import_state(rt, ext).unwrap();
                assert!(rt.host.exts.import_states.contains_key(&i));
                rt.host.exts.scoped_imports.remove(&i);
                forget_states(rt);
                assert!(!rt.host.exts.import_states.contains_key(&i));
                let cached_is2 = import_state(rt, ext).unwrap();
                assert!(rt.host.exts.import_states.contains_key(&i));
                assert!(!cached_is1.ref_handle().same(cached_is2.ref_handle()));
                forget_import_option_states(rt);
                assert!(!rt.host.exts.import_states.contains_key(&i));
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parser_alias_refresh_preserves_warmed_prefixes_and_updates_materialized_aliases() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut e, |rt| {
                let registered = lean_rt::calls::pexts_ref(rt).unwrap().borrow().get_owned().erase();
                let p = (0..registered.borrow().array_size())
                    .map(|k| registered.borrow().array_get(k))
                    .find(|p| name_text(p.field(1)) == "Lean.Parser.parserExtension")
                    .expect("parserExtension");
                let i = ext_idx(p.field(0));
                let descr = scoped_descr(rt, i).unwrap().expect("scoped descriptor");
                let env_root = environment(rt, Name::ANON).unwrap();
                let opts = lean_rt::calls::options_empty(rt).unwrap().erase();
                let ctx = Obj::ctor(0, [env_root.ref_handle().to_owned(), opts], 0);
                let global = |e| Obj::<lean::ScopedEntry<Any>>::global(e).erase();
                let term_cat = Obj::<lean::Name>::of_str("term");
                let tok_entry = Obj::<lean::ParserOLeanEntry>::token(Obj::string_of("alias_refresh_tok")).erase();
                let parser_entry = Obj::<lean::ParserOLeanEntry>::parser(
                    term_cat,
                    Obj::<lean::Name>::of_str("AliasRefreshTest.p"),
                    true,
                    Obj::<lean::FirstTokens>::unknown(),
                    Obj::small(1024),
                ).erase();
                let img_tok = Obj::array([global(tok_entry)].into_iter()).persist();
                let img_parser = Obj::array([global(parser_entry)].into_iter()).persist();
                let layer_tok = rt.host.exts.imports.extend(0, ImportSource::Image(0, false));
                let layer_parser = rt.host.exts.imports.extend(layer_tok, ImportSource::Image(1, false));
                let image = |_: &mut Rt<H<Native>>, m: usize, _| Ok([img_tok, img_parser][m]);

                // Warm both an empty-parser prefix (`states` + `parser_prefixes`) and a parser-bearing prefix.
                let (_, purity_tok) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_tok, image).unwrap();
                let (s_before, purity_before) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_parser, image).unwrap();
                assert_eq!(purity_tok, ImportPurity::Pure);
                assert_eq!(purity_before, ImportPurity::EscapedWithRefs);
                let key_parser = rt.host.exts.cached_entry_key(i, layer_parser).unwrap();
                assert!(rt.host.exts.scoped_imports[&i].parser_prefixes.contains_key(&key_parser));
                assert!(rt.host.exts.scoped_imports[&i].states.len() >= 2);
                assert!(!rt.host.exts.scoped_imports[&i].finalized.is_empty());

                let old_aliases = rt.host.exts.scoped_imports[&i].states[&0]
                    .global.ref_handle()
                    .downcast::<lean::ParserExtensionState>().unwrap()
                    .aliases().to_owned();
                let pure_aliases = Obj::<lean::TreeImpl<lean::Name, Any>>::inner(
                    Obj::small(1),
                    Obj::<lean::Name>::of_str("AliasRefreshTest.pureAlias"),
                    Obj::scalar(0),
                    Obj::<lean::TreeImpl<lean::Name, Any>>::leaf(),
                    Obj::<lean::TreeImpl<lean::Name, Any>>::leaf(),
                ).erase();
                assert!(!pure_aliases.borrow().same(old_aliases.borrow().erase()));

                // Updating only `aliases` preserves warmed `parser_prefixes`, evicts non-zero `states`/`finalized`,
                // and materializes the preserved prefix with the new `aliases` inside both state and thunks.
                assert!(refresh_parser_aliases(rt, i, Some(pure_aliases.clone())).unwrap());
                assert!(rt.host.exts.scoped_imports[&i].parser_prefixes.contains_key(&key_parser));
                assert_eq!(rt.host.exts.scoped_imports[&i].states.len(), 1);
                assert!(rt.host.exts.scoped_imports[&i].finalized.is_empty());
                assert!(rt.host.exts.scoped_imports[&i].pure_closures);
                assert!(rt.host.exts.scoped_imports[&i].template.ref_handle()
                    .field(0).field(0).field(0)
                    .downcast::<lean::ParserExtensionState>().unwrap()
                    .aliases().erase().same(pure_aliases.borrow()));

                let (s_after, purity_after) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_parser, image).unwrap();
                assert_eq!(purity_after, ImportPurity::EscapedWithRefs);
                let st_after = s_after.ref_handle().field(0).field(0).field(0)
                    .downcast::<lean::ParserExtensionState>().unwrap();
                assert!(st_after.aliases().erase().same(pure_aliases.borrow()));
                let st_before = s_before.ref_handle().field(0).field(0).field(0)
                    .downcast::<lean::ParserExtensionState>().unwrap();
                assert!(st_before.aliases().erase().same(old_aliases.borrow().erase()));

                let count_thunks_capturing = |root: Ref<'_>, want: Ref<'_>| -> usize {
                    let mut todo = vec![root];
                    let mut thunks = FxHashSet::default();
                    while let Some(n) = todo.pop() {
                        if let GraphNode::Thunk = n.graph_node() {
                            let (_, fun) = n.cell_contents().unwrap();
                            assert!(fun.unwrap().borrow().children().any(|c| c.same(want)));
                            thunks.insert(n.addr());
                        } else {
                            todo.extend(n.children());
                        }
                    }
                    thunks.len()
                };
                assert_eq!(count_thunks_capturing(s_after.ref_handle(), pure_aliases.borrow()), 1);

                // Impure `aliases` (containing a local Ref cell) must clear `pure_closures` and skip `Escaped`,
                // and a subsequent pure `aliases` must restore `pure_closures`.
                let local_cell = Obj::new_cell_in(lean_rt::obj::REF, Obj::scalar(0), Obj::scalar(0), 1);
                let impure_aliases = Obj::<lean::TreeImpl<lean::Name, Any>>::inner(
                    Obj::small(1),
                    Obj::<lean::Name>::of_str("AliasRefreshTest.impureAlias"),
                    local_cell,
                    Obj::<lean::TreeImpl<lean::Name, Any>>::leaf(),
                    Obj::<lean::TreeImpl<lean::Name, Any>>::leaf(),
                ).erase();
                assert!(refresh_parser_aliases(rt, i, Some(impure_aliases.clone())).unwrap());
                assert!(!rt.host.exts.scoped_imports[&i].pure_closures);
                assert!(rt.host.exts.scoped_imports[&i].parser_prefixes.contains_key(&key_parser));
                // Extending a retained pure token-only prefix with another token-only layer after an impure
                // alias refresh must NOT certify the checkpoint `global` containing `impure_aliases`, while
                // keeping the alias-independent `ParserPrefix` itself pure for later pure-alias reuse.
                let tok2_entry = Obj::<lean::ParserOLeanEntry>::token(Obj::string_of("alias_refresh_tok_2")).erase();
                let img_tok2 = Obj::array([global(tok2_entry)].into_iter()).persist();
                let layer_tok2 = rt.host.exts.imports.extend(layer_tok, ImportSource::Image(2, false));
                let image3 = |_: &mut Rt<H<Native>>, m: usize, _| Ok([img_tok, img_parser, img_tok2][m]);
                let (_, purity_tok2_impure) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_tok2, image3).unwrap();
                assert_eq!(purity_tok2_impure, ImportPurity::Unknown);
                let key_tok2 = rt.host.exts.cached_entry_key(i, layer_tok2).unwrap();
                assert!(rt.host.exts.scoped_imports[&i].parser_prefixes[&key_tok2].pure);
                let saved_tok2_global = rt.host.exts.scoped_imports[&i].states[&key_tok2].global.clone();
                assert!(!realize::is_certified(rt, saved_tok2_global.ref_handle()));

                let (s_impure, purity_impure) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_parser, image3).unwrap();
                assert_eq!(purity_impure, ImportPurity::Unknown);
                assert_eq!(count_thunks_capturing(s_impure.ref_handle(), impure_aliases.borrow()), 1);

                assert!(refresh_parser_aliases(rt, i, Some(pure_aliases.clone())).unwrap());
                rt.host.exts.dependency_states.retain(|&(_, j), _| j != i);
                assert!(rt.host.exts.scoped_imports[&i].pure_closures);
                assert!(rt.host.exts.scoped_imports[&i].parser_prefixes[&key_tok2].pure);
                let (s_tok2_pure, purity_tok2_pure) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_tok2, image3).unwrap();
                assert_eq!(purity_tok2_pure, ImportPurity::Pure);
                assert!(s_tok2_pure.ref_handle().field(0).field(0).field(0)
                    .downcast::<lean::ParserExtensionState>().unwrap()
                    .aliases().erase().same(pure_aliases.borrow()));
                let (_, purity_restored) = scoped_state(rt, p, descr.ref_handle(), ctx.borrow(), layer_parser, image3).unwrap();
                assert_eq!(purity_restored, ImportPurity::EscapedWithRefs);

                // Missing or wrong-typed `new_aliases` returns `Ok(false)` so the caller drops `scoped_imports`.
                assert!(!refresh_parser_aliases(rt, i, None).unwrap());
                assert!(!refresh_parser_aliases(rt, i, Some(Obj::string_of("not a tree").erase())).unwrap());
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn scoped_import_prefixes_equal_lean_import_callback() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut e, |rt| {
                let registered = lean_rt::calls::pexts_ref(rt).unwrap().borrow().get_owned().erase();
                for extension in [".Lean.Meta.Grind.symbolPrioExt", "reducibilityExtra"] {
                    let registered = registered.borrow();
                    let p = (0..registered.array_size()).map(|k| registered.array_get(k))
                        .find(|p| name_text(p.field(1)).ends_with(extension)).expect("test extension");
                    let i = ext_idx(p.field(0));
                    let descr = scoped_descr(rt, i).unwrap().expect("scoped descriptor");
                    let env_root = environment(rt, Name::ANON).unwrap();
                    let opts = lean_rt::calls::options_empty(rt).unwrap();
                    let ctx = Obj::ctor(0, [env_root.ref_handle().to_owned(), opts.erase()], 0);
                    let ctx = ctx.borrow();
                    let symbol = Obj::<lean::Name>::of_str("ImportTest.symbol").erase();
                    let ns = Obj::<lean::Name>::of_str("ImportTest.scoped").erase();
                    let entry = |tag, at: usize| Obj::ctor(tag, [Obj::ctor(0, [symbol.clone(), Obj::scalar(at)], 0)], 0);
                    // The entry arrays live for the test, as an image's do.
                    let a = Obj::array([entry(0, 0), Obj::ctor(1, [ns.clone(), Obj::ctor(0, [symbol.clone(), Obj::scalar(2)], 0)], 0)].into_iter()).persist();
                    let b = Obj::array([entry(0, 1)].into_iter()).persist();
                    let first = rt.host.exts.imports.extend(0, ImportSource::Image(0, false));
                    let second = rt.host.exts.imports.extend(first, ImportSource::Image(1, false));
                    let alternate = rt.host.exts.imports.extend(0, ImportSource::Image(0, true));
                    let gap = rt.host.exts.imports.extend(alternate, ImportSource::Image(2, false));
                    let after_gap = rt.host.exts.imports.extend(gap, ImportSource::Image(1, true));
                    let reverse = rt.host.exts.imports.extend(0, ImportSource::Image(1, false));
                    let reverse = rt.host.exts.imports.extend(reverse, ImportSource::Image(0, false));
                    let dependency_entries = [a, b, Persistent::empty_array().get()];
                    let image = |_: &mut Rt<H<Native>>, m: usize, _| Ok(dependency_entries[m]);
                    let add = p.field(2);
                    let reference = |rt: &mut Rt<H<Native>>, arrays: &[Ref<'static>], what: &str| {
                        let entries = Obj::array(arrays.iter().map(|&es| es.to_owned()));
                        let out = rt.apply_obj(add.to_owned(), [entries, ctx.to_owned(), Obj::scalar(0)]).unwrap();
                        est_value_obj(rt, out, what).unwrap()
                    };
                    let mut first_state: Option<State> = None;
                    for (target, arrays) in [(first, vec![a]), (second, vec![a, b]), (alternate, vec![a]),
                        (after_gap, vec![a, b]), (reverse, vec![b, a])] {
                        rt.host.exts.dependency_layer = target;
                        let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx, target, image).unwrap();
                        if target == first { first_state = Some(got.clone()); }
                        if target == alternate { assert_eq!(Some(got.addr()), first_state.as_ref().map(|s| s.addr())); }
                        let expected = reference(rt, &arrays, "reference import");
                        assert!(same(got.ref_handle(), expected.borrow()));
                    }
                    assert_eq!(rt.host.exts.scoped_imports[&i].states.len(), 4);
                    assert_eq!(rt.host.exts.scoped_imports[&i].finalized.len(), 3);
                    let mut prefixes = vec![0];
                    for k in 0..128 {
                        let next = rt.host.exts.imports.extend(*prefixes.last().unwrap(), ImportSource::Image(k % 2, false));
                        prefixes.push(next);
                    }
                    let branch = rt.host.exts.imports.extend(prefixes[99], ImportSource::Image(0, true));
                    for (target, count, extra) in [(prefixes[128], 128, false), (prefixes[103], 103, false), (branch, 99, true)] {
                        let mut arrays: Vec<_> = (0..count).map(|k| if k % 2 == 0 { a } else { b }).collect();
                        if extra { arrays.push(a); }
                        let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx, target, image).unwrap();
                        let expected = reference(rt, &arrays, "reference long import");
                        assert!(same(got.ref_handle(), expected.borrow()));
                    }
                    assert!(rt.host.exts.scoped_imports[&i].states.len() < 12);
                    let extension = name_text(p.field(1));
                    let ext_id = rt.host.exts.artifacts.ext_names.intern(&extension);
                    let module = rt.host.exts.intern_module("ImportTest.project");
                    rt.host.exts.artifacts.module_entries.insert(module, [Box::from([(ext_id, Persistent::of(b).unwrap())]), Box::from([]), Box::from([])]);
                    let project = rt.host.exts.imports.extend(second, ImportSource::Entries(module, false));
                    let (got, _) = scoped_state(rt, p, descr.ref_handle(), ctx, project, image).unwrap();
                    let dependency = rt.host.exts.dependency_states[&(second, i)].addr();
                    let expected = reference(rt, &[a, b, b], "reference project import");
                    rt.host.exts.forget_project_imports();
                    assert_eq!(rt.host.exts.dependency_states[&(second, i)].addr(), dependency);
                    assert!(!rt.host.exts.dependency_states.contains_key(&(project, i)));
                    assert!(same(got.ref_handle(), expected.borrow()));
                    let (rebuilt, _) = scoped_state(rt, p, descr.ref_handle(), ctx, project, image).unwrap();
                    assert!(same(rebuilt.ref_handle(), expected.borrow()));
                }
            });
        }).unwrap().join().unwrap();
    }
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn sorted_extension_registries_follow_reference_updates() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            for (name, source) in [
                ("Leap.simpSets", "Lean.Meta.simpExtensionMapRef"),
                ("Leap.simprocSets", "Lean.Meta.Simp.simprocExtensionMapRef"),
                ("Leap.grindExtensions", "Lean.Meta.Grind.extensionMapRef"),
            ] {
                let f = rt.find_str(name).unwrap();
                let source = rt.find_str(source).unwrap();
                let reference = rt.call_objs(source, Vec::new()).unwrap();
                let cell = reference.borrow().as_any_ref().unwrap();
                let original = cell.get_owned();
                for phase in 0..3 {
                    if phase == 1 {
                        // A registry with no registered attributes, retaining its bucket count.
                        let mut empty = original.borrow().copy_ctor();
                        empty.set(0, Obj::scalar(0));
                        let n = original.borrow().field(1).array_size();
                        empty.set(1, Obj::array((0..n).map(|_| Obj::scalar(0))));
                        drop(cell.swap(rt, empty).unwrap());
                    } else if phase == 2 {
                        drop(cell.swap(rt, original.clone()).unwrap());
                    }
                    let expected = rt.call_ir_values(f, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
                    let expected = est_value_obj(rt, expected, "sorted registry").unwrap();
                    for _ in 0..2 {
                        let actual = rt.call_values(f, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
                        let actual = est_value_obj(rt, actual, "cached sorted registry").unwrap();
                        let (x, y) = (expected.borrow(), actual.borrow());
                        assert_eq!(x.array_size(), y.array_size());
                        for j in 0..x.array_size() {
                            let (a, b) = (x.array_get(j), y.array_get(j));
                            assert!(lean_rt::name::eq(a.field(0).downcast().unwrap(), b.field(0).downcast().unwrap()));
                            assert!(a.field(1).same(b.field(1)));
                        }
                        assert!(rt.host.exts.registries[&f].input.ref_handle().same(cell.get_owned().borrow()));
                        // A consumer may update its returned array without changing the cached one.
                        let returned = actual.borrow().downcast::<lean_rt::view::Array<Any>>().unwrap().to_owned();
                        drop(actual);
                        if returned.borrow().len() > 0 { drop(returned.set(0, Obj::scalar(0))); }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    fn project_imports_keep_import_order_and_visibility_without_the_current_module() {
        let mut exts = Exts::default();
        let [a, b, current] = ["A", "B", "Current"].map(|name| exts.intern_module(name));
        let order = [(b, false), (a, true), (current, true)];
        let view = vec![(a, true), (current, false), (b, false)];
        let names = &exts.artifacts.module_names.names;
        assert_eq!(project_imports(view.clone(), &order, names), [(b, false), (a, true)]);
        assert_eq!(project_imports(vec![(a, true), (b, false)], &order, names), [(b, false), (a, true)]);
        assert_eq!(project_imports(view, &[], names), [(a, true), (b, false), (current, false)]);
        assert!(project_imports(vec![(current, true)], &order, names).is_empty());
    }

    #[test]
    fn decl_entry_memo_separates_keys_and_clears_cleanly() {
        let n1 = Obj::<lean::Name>::of_str("Foo.bar");
        let n2 = Obj::<lean::Name>::of_str("Foo.baz");
        let v1 = Obj::scalar(7);
        let mut memo = DeclEntryMemo::default();
        assert!(memo.slots.is_empty());
        assert!(memo.get(n1.borrow().erase(), (10 << 2) | (DeclarationKeys::Names as usize)).is_none());

        let k_names = (10 << 2) | (DeclarationKeys::Names as usize);
        let k_sorted = (10 << 2) | (DeclarationKeys::SortedPairs as usize);
        let k_other_ext = (11 << 2) | (DeclarationKeys::Names as usize);
        memo.insert(n1.borrow().erase(), k_names, Some(Constant::of(v1.borrow())));
        memo.insert(n2.borrow().erase(), k_names, None);

        assert!(memo.get(n1.borrow().erase(), k_names).and_then(|o| o).is_some_and(|c| c.ref_handle().same(v1.borrow())));
        assert!(matches!(memo.get(n2.borrow().erase(), k_names), Some(None)));
        assert!(memo.get(n1.borrow().erase(), k_sorted).is_none());
        assert!(memo.get(n1.borrow().erase(), k_other_ext).is_none());

        memo.clear();
        assert!(memo.filled.is_empty());
        assert!(memo.get(n1.borrow().erase(), k_names).is_none());
        assert!(memo.get(n2.borrow().erase(), k_names).is_none());

        // `Exts` memo invalidation tracks `(module, owners_revision, project)` and clears via `clear_decl_entries_cache`.
        let mut exts = Exts::default();
        let m1 = Name(1);
        let m2 = Name(2);
        exts.insert_decl_entry_memo(m1, n1.borrow().erase(), k_names, Some(Constant::of(v1.borrow())));
        assert!(exts.decl_entry_memo_valid(m1));
        assert!(!exts.decl_entry_memo_valid(m2));
        exts.artifacts.owners_revision += 1;
        assert!(!exts.decl_entry_memo_valid(m1));
        exts.insert_decl_entry_memo(m1, n1.borrow().erase(), k_names, None);
        assert!(exts.decl_entry_memo_valid(m1));
        exts.project = Shared::from(vec![(ModuleId(0), true)]);
        assert!(!exts.decl_entry_memo_valid(m1));
        exts.insert_decl_entry_memo(m1, n1.borrow().erase(), k_names, Some(Constant::of(v1.borrow())));
        exts.clear_decl_entries_cache();
        assert!(!exts.decl_entry_memo_valid(m1));
        assert!(exts.decl_entries_memo.filled.is_empty());
    }

    #[test]
    fn module_idx_memos_follow_the_view_and_owners_revision() {
        let mut exts = Exts::default();
        let module = Name(1);
        let first = exts.project.clone();
        let second = Shared::from(vec![(ModuleId(3), false)]);
        exts.select_module_idx_memo(module);
        exts.module_idx_memo.as_mut().unwrap().answers.insert(2, Some(5));
        exts.project = second.clone();
        exts.select_module_idx_memo(module);
        assert!(exts.module_idx_memo.as_ref().unwrap().answers.is_empty());
        exts.module_idx_memo.as_mut().unwrap().answers.insert(2, None);
        exts.project = first;
        exts.select_module_idx_memo(module);
        assert_eq!(exts.module_idx_memo.as_ref().unwrap().answers[&2], Some(5));
        exts.project = second;
        exts.select_module_idx_memo(module);
        assert_eq!(exts.module_idx_memo.as_ref().unwrap().answers[&2], None);
        exts.select_module_idx_memo(Name(2));
        assert!(exts.module_idx_memo.as_ref().unwrap().answers.is_empty());
        exts.artifacts.owners_revision += 1;
        exts.select_module_idx_memo(module);
        assert!(exts.module_idx_memo.as_ref().unwrap().answers.is_empty());
        assert!(exts.previous_idx_memo.is_none());
    }

    #[test]
    fn cached_ir_decls_keep_the_first_exact_name_across_growth_and_collisions() {
        let mut exts = Exts::default();
        let name = || lean_rt::name::mk_str(Obj::<lean::Name>::anonymous_impl(), "decl");
        let probe = name();
        let collision = Obj::<lean::Name>::str_impl(lean_rt::name::hash(probe.borrow()),
            Obj::<lean::Name>::anonymous_impl(), Obj::<lean_rt::view::Str>::string_of("other"));
        let first = Obj::ctor(0, [name().erase()], 0).persist();
        let other = Obj::ctor(0, [collision.erase()], 0).persist();
        exts.cache_ir_decl(first);
        assert!(exts.cached_ir_decl(other.field(0)).is_none());
        exts.cache_ir_decl(other);
        for i in 0..128 {
            let n = lean_rt::name::mk_num(Obj::<lean::Name>::anonymous_impl(), i);
            exts.cache_ir_decl(Obj::ctor(0, [n.erase()], 0).persist());
        }
        exts.cache_ir_decl(Obj::ctor(0, [name().erase()], 0).persist());
        assert_eq!(exts.build_ir_cache.len(), 130);
        assert!(exts.cached_ir_decl(probe.borrow().erase()).unwrap().same(first));
        assert!(exts.cached_ir_decl(other.field(0)).unwrap().same(other));
        exts.build_ir_cache.clear();
        assert!(exts.cached_ir_decl(probe.borrow().erase()).is_none());
    }

    #[test]
    fn ir_owner_keys_match_dotted_declarations() {
        use lean_rt::name::{anonymous, mk_num, mk_str};
        let mut name = anonymous().to_owned();
        assert_eq!(ir_name_key_ref(name.borrow().erase()), ir_name_key(b"[anonymous]"));
        let mut text = String::new();
        for i in 0..48 {
            if i != 0 { text.push('.'); }
            name = mk_num(name, i);
            text.push_str(&i.to_string());
            name = mk_str(name, "f.β");
            text.push_str(".f.β");
            assert_eq!(ir_name_key_ref(name.borrow().erase()), ir_name_key(text.as_bytes()));
        }
    }

    #[test]
    fn ir_owners_single_multi_and_lane_layering() {
        assert_eq!(std::mem::size_of::<(IrNameKey, u32)>(), 20);
        let mut owners = IrOwners::default();
        let k_a = ir_name_key(b"Foo.a");
        let k_b = ir_name_key(b"Foo.b");
        let k_c = ir_name_key(b"Foo.c");
        owners.insert("Foo.a", ModuleId(1));
        owners.insert("Foo.a", ModuleId(1)); // idempotent
        owners.insert("Foo.b", ModuleId(2));
        owners.insert("Foo.b", ModuleId(3));
        assert_eq!(owners.get(k_a).unwrap().as_slice(), &[ModuleId(1)]);
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(2), ModuleId(3)]);

        // Remove module 2 before fork.
        owners.remove_module(ModuleId(2));
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3)]);
        owners.insert("Foo.b", ModuleId(4));
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3), ModuleId(4)]);

        // Freeze for a forked lane: zygote maps become read-only and lane inserts shadow without mutating zygote.
        owners.layer_for_lane();
        assert_eq!(owners.zygote.len(), 2);
        assert!(owners.own.is_empty());
        assert_eq!(owners.get(k_a).unwrap().as_slice(), &[ModuleId(1)]);
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3), ModuleId(4)]);

        owners.insert("Foo.a", ModuleId(5));
        owners.insert("Foo.b", ModuleId(6));
        owners.insert("Foo.c", ModuleId(7));
        assert_eq!(owners.get(k_a).unwrap().as_slice(), &[ModuleId(1), ModuleId(5)]);
        assert_eq!(owners.get(k_b).unwrap().as_slice(), &[ModuleId(3), ModuleId(4), ModuleId(6)]);
        assert_eq!(owners.get(k_c).unwrap().as_slice(), &[ModuleId(7)]);
        // Zygote layer stayed completely untouched.
        assert_eq!(owners.zygote.len(), 2);
        assert_eq!(owners.zygote_multi.len(), 1);
        assert_eq!(owners.zygote_multi[0], vec![ModuleId(3), ModuleId(4)]);
    }

    #[test]
    fn exts_import_cache_lane_layering() {
        let mut exts = Exts::default();
        let dep1 = exts.imports.extend(0, ImportSource::Image(0, false));
        let dep2 = exts.imports.extend(dep1, ImportSource::Image(1, false));
        let proj = exts.imports.extend(dep2, ImportSource::Entries(ModuleId(0), false));
        exts.dependency_state_insert((dep1, 10), State::adopt(bx(100)));
        exts.dependency_state_insert((dep2, 20), State::adopt(bx(200)));
        exts.cache_entry_key(10, dep1, 7);
        exts.entry_sources.push((0, Ref::scalar(1), 1));
        assert_eq!(exts.dependency_state_get((dep1, 10)).map(|s| s.addr()), Some(bx(100) as usize));
        assert_eq!(exts.cached_entry_key(10, dep1), Some(7));

        exts.imports.freeze();
        exts.layer_for_lane();
        // Lane writes go to overlays; zygote tables stay untouched.
        exts.dependency_state_insert((dep1, 10), State::adopt(bx(101)));
        exts.dependency_state_insert((proj, 10), State::adopt(bx(103)));
        exts.cache_entry_key(10, dep2, 9);
        exts.lane_entry_sources.push((1, Ref::scalar(2), 2));
        assert_eq!(exts.dependency_state_get((dep1, 10)).map(|s| s.addr()), Some(bx(101) as usize));
        assert_eq!(exts.dependency_state_get((dep2, 20)).map(|s| s.addr()), Some(bx(200) as usize));
        assert_eq!(exts.dependency_state_get((proj, 10)).map(|s| s.addr()), Some(bx(103) as usize));
        assert_eq!(exts.cached_entry_key(10, dep1), Some(7));
        assert_eq!(exts.cached_entry_key(10, dep2), Some(9));
        let source = |key| { let (parent, entries, depth) = exts.entry_source(key); (parent, entries.addr(), depth) };
        assert_eq!(source(1), (0, bx(1) as usize, 1));
        assert_eq!(source(2), (1, bx(2) as usize, 2));
        assert_eq!(exts.dependency_states.len(), 2);
        assert_eq!(exts.dependency_states[&(dep1, 10)].addr(), bx(100) as usize);
        assert_eq!(exts.entry_sources.len(), 1);

        // Per-extension invalidation hides zygote entries for that extension without mutating zygote.
        exts.lane_invalidated_deps.insert(20);
        assert_eq!(exts.dependency_state_get((dep2, 20)).map(|s| s.addr()), None);
        assert_eq!(exts.dependency_state_get((dep1, 10)).map(|s| s.addr()), Some(bx(101) as usize));
        assert_eq!(exts.dependency_states.len(), 2);

        // `forget_project_imports` in lane mode drops project layers and retains non-project lane overlays.
        exts.forget_project_imports();
        assert_eq!(exts.dependency_state_get((dep1, 10)).map(|s| s.addr()), Some(bx(101) as usize));
        assert_eq!(exts.dependency_state_get((proj, 10)).map(|s| s.addr()), None);
        assert_eq!(exts.dependency_states.len(), 2);

        // `lane_ignore_zygote_deps` hides all zygote dependency states without mutating zygote.
        exts.lane_ignore_zygote_deps = true;
        exts.lane_dependency_states.clear();
        assert_eq!(exts.dependency_state_get((dep1, 10)).map(|s| s.addr()), None);
        exts.dependency_state_insert((dep1, 10), State::adopt(bx(300)));
        assert_eq!(exts.dependency_state_get((dep1, 10)).map(|s| s.addr()), Some(bx(300) as usize));
        assert_eq!(exts.dependency_states.len(), 2);
    }

    #[test]
    fn pending_module_entries_lane_layering_and_overwrite() {
        let mut exts = Exts::default();
        let m1 = exts.intern_module("Test.Mod1");
        let m2 = exts.intern_module("Test.Mod2");
        let p1 = PendingModuleEntries {
            path: std::path::PathBuf::from("/tmp/m1.oleap"),
            offset: 4096,
            len: 8192,
            hash: [1u8; 32],
            immutable: Some(true),
        };
        let p2 = PendingModuleEntries {
            path: std::path::PathBuf::from("/tmp/m2.oleap"),
            offset: 8192,
            len: 4096,
            hash: [2u8; 32],
            immutable: Some(false),
        };
        exts.artifacts.pending_module_entries.insert(m1, p1);
        exts.artifacts.pending_module_entries.insert(m2, p2);
        assert!(exts.artifacts.module_entries.get(&m1).is_none());
        assert_eq!(exts.artifacts.pending_module_entries.get(&m1).unwrap().offset, 4096);

        // Freeze for a forked lane: pending descriptors stay read-only in zygote layer,
        // and lane-mapped entries insert into lane `own` layer without mutating zygote.
        exts.layer_for_lane();
        assert_eq!(exts.artifacts.pending_module_entries.get(&m1).unwrap().offset, 4096);
        assert_eq!(exts.artifacts.pending_module_entries.get(&m2).unwrap().offset, 8192);

        let empty_parts: [ModuleEntryPart; 3] = [Box::new([]), Box::new([]), Box::new([])];
        exts.artifacts.module_entries.insert(m1, empty_parts);
        assert!(exts.artifacts.module_entries.get(&m1).is_some());
        assert!(exts.artifacts.module_entries.get(&m2).is_none());

        // Overwriting a module in lane mode shadows its pending descriptor.
        let p1_new = PendingModuleEntries {
            path: std::path::PathBuf::from("/tmp/m1_new.oleap"),
            offset: 16384,
            len: 4096,
            hash: [3u8; 32],
            immutable: Some(true),
        };
        exts.artifacts.module_entries.remove_own(&m1);
        exts.artifacts.pending_module_entries.insert(m1, p1_new);
        assert!(exts.artifacts.module_entries.get(&m1).is_none());
        assert_eq!(exts.artifacts.pending_module_entries.get(&m1).unwrap().offset, 16384);
    }

    #[test]
    fn cold_entry_classification_and_lane_layering() {
        for ext in [
            "Lean.Compiler.LCNF.monoExt",
            "Lean.Compiler.LCNF.baseExt",
            "Lean.Compiler.LCNF.impureSigExt",
            "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
            "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
            "Lean.Compiler.inlineAttrs",
            "Lean.declRangeExt",
            "Lean.docStringExt",
            "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
            "Lean.versoDocStringExt",
            "Lean.Meta.completionBlackListExt",
        ] {
            assert!(is_cold_entry_ext(ext), "expected cold: {ext}");
        }
        for ext in [
            "Lean.Meta.simpExtension",
            "Lean.Meta.Match.Extension.extension",
            "Lean.Meta.Grind.grindExt",
            "Lean.builtinInitAttr",
            "Lean.regularInitAttr",
            "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
            "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt",
            "Lean.IR.declMapExt",
            SPEC_CACHE_EXT,
        ] {
            assert!(!is_cold_entry_ext(ext), "expected hot: {ext}");
        }

        // `split_entries` places `SPEC_CACHE_EXT` in `hot` (never `cold` / `cold_exts`), keeps
        // other LCNF extensions in `cold`, and splits `Lean.IR.declMapExt` only when requested.
        let mk_pair = |name: &str, payload: usize| {
            let n = Obj::<lean::Name>::of_str(name).erase();
            let arr = Obj::array([Obj::scalar(payload)].into_iter());
            Obj::ctor(0, [n, arr], 0)
        };
        let entries = Obj::array([
            mk_pair(SPEC_CACHE_EXT, 1),
            mk_pair("Lean.Compiler.LCNF.monoExt", 2),
            mk_pair("Lean.IR.declMapExt", 3),
            mk_pair("Lean.Meta.simpExtension", 4),
        ].into_iter());
        let names_of = |arr: Ref<'_>| -> Vec<String> {
            (0..arr.array_size()).map(|i| name_text(arr.array_get(i).field(0))).collect()
        };
        let (hot, cold, cold_exts, decl_map) = split_entries(entries.borrow(), true);
        assert_eq!(names_of(hot.borrow()), vec!["Lean.Meta.simpExtension", SPEC_CACHE_EXT]);
        assert_eq!(names_of(cold.expect("cold entries").borrow()), vec!["Lean.Compiler.LCNF.monoExt"]);
        assert_eq!(cold_exts, vec!["Lean.Compiler.LCNF.monoExt"]);
        assert_eq!(names_of(decl_map.expect("decl map").borrow()), vec!["Lean.IR.declMapExt"]);

        let (hot_mod, cold_mod, cold_exts_mod, decl_map_mod) = split_entries(entries.borrow(), false);
        assert_eq!(names_of(hot_mod.borrow()), vec!["Lean.IR.declMapExt", "Lean.Meta.simpExtension", SPEC_CACHE_EXT]);
        assert_eq!(names_of(cold_mod.expect("cold entries").borrow()), vec!["Lean.Compiler.LCNF.monoExt"]);
        assert_eq!(cold_exts_mod, vec!["Lean.Compiler.LCNF.monoExt"]);
        assert!(decl_map_mod.is_none());

        let mut exts = Exts::default();
        let m1 = exts.intern_module("Test.Cold1");
        let mono_id = exts.artifacts.ext_names.intern("Lean.Compiler.LCNF.monoExt");
        exts.artifacts.pending_module_cold_entries.insert(m1, StoredPendingIr {
            path: std::path::PathBuf::from("/tmp/cold1.oleap"),
            offset: 8192,
            len: 4096,
            hash: [9u8; 32],
            immutable: Some(true),
            exts: Some(Box::new([mono_id])),
        });
        exts.layer_for_lane();
        assert_eq!(exts.artifacts.pending_module_cold_entries.get(&m1).unwrap().offset, 8192);
        assert!(exts.artifacts.module_cold_entries.get(&m1).is_none());
        exts.artifacts.module_cold_entries.insert(m1, [Box::new([]), Box::new([]), Box::new([])]);
        assert!(exts.artifacts.module_cold_entries.get(&m1).is_some());
    }

/// The 23 Lean 4.37 core extensions verified to ignore `importedEntries` with no direct readers;
/// kept as a constant so both unit tests and the live-toolchain registration test check the exact same list.
#[cfg(test)]
pub(super) const VERIFIED_IGNORED_IMPORT_EXTS: &[&str] = &[
    "_private.Lean.ExtraModUses.0.Lean.extraModUses",
    "_private.Lean.ExtraModUses.0.Lean.isExtraRevModUseExt",
    "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt",
    "Lean.Linter.deprecatedAttr",
    "envLinterSnapshotExt",
    "Lean.Linter.lintLogExt",
    "Lean.Linter.codeQualityLogExt",
    "Lean.Doc.deferredCheckExt",
    "Lean.Meta.eqnOptionsExt",
    "Lean.Meta.structuralRecArgPosExt",
    "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
    "recExt",
    "Lean.Meta.recursorAttribute",
    "Lean.auxParentProjInfoExt",
    "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
    "Lean.protectedExt",
    "Lean.regularInitAttr",
    "Lean.builtinInitAttr",
    "Lean.Compiler.specializeAttr",
    "Lean.externAttr",
    "Lean.Compiler.implementedByAttr",
    "Lean.exportAttr",
    "Lean.Server.userRpcProcedures",
];

    #[test]
    fn ignores_imported_entries_covers_verified_core_exts_only() {
        for &ext in VERIFIED_IGNORED_IMPORT_EXTS {
            assert!(ignores_imported_entries(ext), "expected ignored: {ext}");
        }
        // Extensions whose `.importedEntries` is read directly by Lean core or Batteries must not be skipped.
        for ext in [
            SPEC_CACHE_EXT,
            "Lean.Parser.Tactic.Doc.tacticAlternativeExt",
            "Lean.Parser.Tactic.Doc.knownTacticTagExt",
            "Lean.Parser.Term.Doc.recommendedSpellingByNameExt",
            "Batteries.Tactic.HelpCmd.libraryNoteExt",
        ] {
            assert!(!ignores_imported_entries(ext), "must not ignore: {ext}");
        }
    }

    #[test]
    fn built_state_stamp_detects_lazy_base_and_version_updates() {
        let mut exts = Exts::default();
        let stamp_base = exts.base.clone();
        assert!(exts.base.ptr_eq(&stamp_base));
        // Lazily materializing an extension state into `base` changes the persistent map root.
        exts.base.insert(7, State::from(Obj::scalar(1)));
        assert!(!exts.base.ptr_eq(&stamp_base));

        exts.versions.push(ExtensionStates::default());
        let stamp_ver = exts.versions[0].clone();
        assert!(exts.versions[0].ptr_eq(&stamp_ver));
        exts.versions[0].insert(7, State::from(Obj::scalar(2)));
        assert!(!exts.versions[0].ptr_eq(&stamp_ver));
    }

    #[test]
    fn ir_part_loaded_tracks_transitive_meta_and_module_flag() {
        use crate::modules::{EffectiveImport, IrPhases};
        let eff = |import_all, is_meta, needs_ir_trans, has_data| EffectiveImport {
            module: 0,
            import_all,
            is_exported: false,
            is_meta,
            ir_phases: IrPhases::All,
            has_data,
            needs_ir_trans,
        };
        // Private non-meta direct import also reached via a transitive meta import:
        // `is_meta` is false, but `needs_ir_trans` is true so Lean loads its `.ir`.
        let trans_meta = eff(false, false, true, true);
        assert!(ir_part_loaded(&trans_meta, false, true, true));
        assert!(!ir_part_loaded(&trans_meta, false, false, true));
        // A `module` file written with `writeIR := false` has no separate `.ir` part, so Lean falls back to `.olean`.
        assert!(!ir_part_loaded(&trans_meta, false, true, false));
        // Plain private import with no transitive meta reach: `.ir` is only loaded above exported level.
        let plain_private = eff(false, false, false, true);
        assert!(!ir_part_loaded(&plain_private, false, true, true));
        assert!(ir_part_loaded(&plain_private, true, true, true));
        assert!(!ir_part_loaded(&plain_private, true, false, true));
        assert!(!ir_part_loaded(&plain_private, true, true, false));
        // `import all` and IR-only imports load `.ir` when the target is a `module` file with a separate IR part.
        let import_all = eff(true, false, false, true);
        assert!(ir_part_loaded(&import_all, false, true, true));
        assert!(!ir_part_loaded(&import_all, false, false, true));
        assert!(!ir_part_loaded(&import_all, false, true, false));
        let ir_only = eff(false, false, true, false);
        assert!(ir_part_loaded(&ir_only, false, true, true));
        assert!(!ir_part_loaded(&ir_only, false, true, false));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn scoped_identity_decode_matches_lean_ir() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                type Native = crate::meta::Meta;
                super::super::set_imports(&["Lean".into()]);
                let mut el = crate::elab::Elab::new(Native::new(
                    crate::env::Store::empty(),
                    crate::env::Env::new(Vec::new()),
                    Default::default(),
                ));
                let mut meta = super::super::Meta::enter(&mut el).expect("meta layer");
                let rt = &mut meta.rt;
                ensure_scoped_descrs(rt).expect("scoped descrs");

                let r = lean_rt::calls::scoped_exts_ref(rt).unwrap();
                let registered = r.borrow().get_owned().erase();
                let mut identity_global = 0usize;
                let mut non_identity_global = 0usize;
                let mut saw_congr = false;
                let mut saw_csimp = false;
                let mut saw_parser = false;
                let mut saw_macro = false;
                let mut csimp_pair: Option<(usize, Obj, Obj)> = None;
                for k in 0..registered.borrow().array_size() {
                    let scoped = registered.borrow().array_get(k);
                    let descr = scoped.field(0);
                    let ext = scoped.field(1);
                    let ext_name = name_text(ext.field(1));
                    let Some([_, decode, _]) = scoped_globals(rt, descr) else { continue };
                    let is_id = is_identity_import_m_decode(rt, decode);
                    if is_id {
                        identity_global += 1;
                    } else {
                        non_identity_global += 1;
                    }
                    match ext_name.as_str() {
                        "Lean.Meta.congrExtension" => {
                            saw_congr = true;
                            assert!(is_id, "congrExtension global decode should be identity");
                            assert!(is_identity_import_m_decode(rt, descr.field(2)), "congrExtension scoped decode should be identity");
                        }
                        "Lean.Compiler.CSimp.ext" => {
                            saw_csimp = true;
                            assert!(is_id, "CSimp.ext global decode should be identity");
                            assert!(is_identity_import_m_decode(rt, descr.field(2)), "CSimp.ext scoped decode should be identity");
                            csimp_pair = Some((ext_idx(ext.field(0)), ext.to_owned(), descr.to_owned()));
                        }
                        "Lean.Parser.parserExtension" => {
                            saw_parser = true;
                            assert!(!is_id, "parserExtension global decode must not be identity");
                        }
                        "Lean.Elab.macroAttribute" => {
                            saw_macro = true;
                            assert!(!is_id, "macroAttribute global decode must not be identity");
                        }
                        _ => {}
                    }
                }
                eprintln!(
                    "scoped global decoders: identity={identity_global} non_identity={non_identity_global}"
                );
                assert!(saw_congr && saw_csimp && saw_parser && saw_macro);
                assert!(identity_global >= 10, "expected many SimpleScopedEnvExtensions, got {identity_global}");

                // Differential check on `Lean.Compiler.CSimp.ext`: fast path vs generic `decode` call.
                let (i, ext_obj, descr_obj) = csimp_pair.expect("CSimp.ext");
                let env0 = environment(rt, Name::ANON).unwrap();
                let opts = lean_rt::calls::options_empty(rt).unwrap();
                let ctx = Obj::ctor(0, [env0.into_obj(), opts.erase()], 0);
                let mk_entry = |a, b, c| {
                    Obj::ctor(
                        0,
                        [
                            Obj::<lean::Name>::of_str(a).erase(),
                            Obj::<lean::Name>::of_str(b).erase(),
                            Obj::<lean::Name>::of_str(c).erase(),
                        ],
                        0,
                    )
                };
                let g1 = Obj::<lean::ScopedEntry<Any>>::global(mk_entry("Test.f1", "Test.g1", "Test.thm1")).erase();
                let g2 = Obj::<lean::ScopedEntry<Any>>::global(mk_entry("Test.f2", "Test.g2", "Test.thm2")).erase();
                let s1 = Obj::<lean::ScopedEntry<Any>>::scoped(
                    Obj::<lean::Name>::of_str("TestNS"),
                    mk_entry("Test.sf", "Test.sg", "Test.sthm"),
                )
                .erase();
                let arr = Obj::array([g1, s1, g2].into_iter()).persist();
                let target = rt.host.exts.imports.extend(0, ImportSource::Image(999_001, false));
                let (fast, fast_p) = scoped_state(rt, ext_obj.borrow(), descr_obj.borrow(), ctx.borrow(), target, |_, _, _| Ok(arr)).unwrap();

                // Reset cached state and force `identity_global_decode = false`, `identity_scoped_decode = false`, `direct_add_fn = None`.
                rt.host.exts.dependency_states.clear();
                rt.host.exts.lane_scoped_finalized.clear();
                {
                    let imp = rt.host.exts.scoped_imports.get_mut(&i).unwrap();
                    assert_eq!(imp.identity_global_decode, Some(true));
                    assert_eq!(imp.identity_scoped_decode, Some(true));
                    assert!(imp.direct_add_fn.is_some());
                    imp.identity_global_decode = Some(false);
                    imp.identity_scoped_decode = Some(false);
                    imp.direct_add_fn = None;
                    imp.finalized.clear();
                    imp.states.retain(|&k, _| k == 0);
                }
                let (slow, slow_p) = scoped_state(rt, ext_obj.borrow(), descr_obj.borrow(), ctx.borrow(), target, |_, _, _| Ok(arr)).unwrap();
                assert_eq!(matches!(fast_p, ImportPurity::Pure), matches!(slow_p, ImportPurity::Pure));
                assert!(same(fast.ref_handle(), slow.ref_handle()), "fast scoped_state must match generic decode");

                // A redirected `_redArg` (`Kind::Expand` with `host == false`) must be rejected even if its
                // retained IR body looks like an identity.
                let [_, csimp_decode, _] = scoped_globals(rt, descr_obj.borrow()).expect("CSimp.ext globals");
                let csimp_decode = csimp_decode.to_owned();
                let (decode_f, _, _) = csimp_decode.borrow().closure_info().expect("CSimp.ext decode closure");
                let prev_kind = std::mem::replace(
                    &mut rt.fns[decode_f as usize].kind,
                    lean_rt::interp::Kind::Expand(0),
                );
                let prev_host = std::mem::replace(&mut rt.fns[decode_f as usize].host, false);
                let rejected = !is_identity_import_m_decode(rt, csimp_decode.borrow());
                rt.fns[decode_f as usize].kind = prev_kind;
                rt.fns[decode_f as usize].host = prev_host;
                assert!(rejected, "Kind::Expand with host == false must not be certified as identity");
                assert!(is_identity_import_m_decode(rt, csimp_decode.borrow()));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn namespaces_fold_matches_alter_visibility_and_prefix_extension() {
        fn collect_bucket(mut b: Ref<'_, lean::AssocList<lean::Name, Any>>) -> Vec<(String, usize)> {
            let mut out = Vec::new();
            while let lean::AssocListView::Cons(c) = b.view() {
                out.push((name_text(c.key().erase()), c.value().unbox()));
                b = c.tail();
            }
            out
        }
        fn bucket_of(name: Ref<'_, lean::Name>, mask: usize) -> usize {
            let h = lean_rt::name::hash(name);
            let fold = h ^ (h >> 32);
            ((fold ^ (fold >> 16)) as usize) & mask
        }

        // Empty case: capacity 0 -> 1 empty bucket, size 0, stage1 = false.
        let empty_buckets = vec![Obj::<lean::AssocList<lean::Name, Any>>::nil()];
        let empty_smap = finish_namespaces_smap(0, empty_buckets);
        assert!(!empty_smap.borrow().field0());
        assert_eq!(empty_smap.borrow().field1().size().small(), Some(0));
        assert_eq!(empty_smap.borrow().field1().buckets().len(), 1);

        // Two names that collide in a 2-bucket table, plus a third name.
        let a = Obj::<lean::Name>::of_str("NsA");
        let b = Obj::<lean::Name>::of_str("NsB");
        let c = Obj::<lean::Name>::of_str("NsC");
        let d = Obj::<lean::Name>::of_str("NsD");
        let m1 = Obj::array([a.clone().erase(), b.clone().erase()].into_iter());
        let m2 = Obj::array([b.clone().erase(), c.clone().erase()].into_iter());
        let m3 = Obj::array([a.clone().erase(), c.clone().erase(), d.clone().erase()].into_iter());

        // Fresh fold over [(m1, private), (m2, public), (m3, private)]:
        // - NsA: private then private -> private (0)
        // - NsB: private then public  -> upgraded to public (1) at its original bucket position
        // - NsC: public  then private -> stays public (1)
        // - NsD: private              -> private (0)
        let cap: usize = 2 + 2 + 3;
        let num_buckets = ((cap * 4) / 3).next_power_of_two();
        let mask = num_buckets - 1;
        let mut fresh_b = vec![Obj::<lean::AssocList<lean::Name, Any>>::nil(); num_buckets];
        let mut fresh_sz = 0usize;
        assert!(fold_namespace_entries(
            &mut fresh_b,
            &mut fresh_sz,
            mask,
            &[(m1.borrow(), 0), (m2.borrow(), 1), (m3.borrow(), 0)],
        ));
        assert_eq!(fresh_sz, 4);
        let fresh_smap = finish_namespaces_smap(fresh_sz, fresh_b);

        // Prefix fold [(m1, 0), (m2, 1)] cloned and extended with [(m3, 0)] must be structurally identical.
        let mut pref_b = vec![Obj::<lean::AssocList<lean::Name, Any>>::nil(); num_buckets];
        let mut pref_sz = 0usize;
        assert!(fold_namespace_entries(&mut pref_b, &mut pref_sz, mask, &[(m1.borrow(), 0), (m2.borrow(), 1)]));
        let pref_smap = finish_namespaces_smap(pref_sz, pref_b);
        let mut ext_b: Vec<_> = pref_smap.borrow().field1().buckets().iter().map(|x| x.to_owned()).collect();
        let mut ext_sz = pref_sz;
        assert!(fold_namespace_entries(&mut ext_b, &mut ext_sz, mask, &[(m3.borrow(), 0)]));
        let ext_smap = finish_namespaces_smap(ext_sz, ext_b);

        // Upgrading a `.private` entry (`NsA`) to `.public` on a cloned prefix must copy on write and
        // leave `pref_smap` untouched (`NsA` stays private `0` in `pref_smap`).
        let mut upg_b: Vec<_> = pref_smap.borrow().field1().buckets().iter().map(|x| x.to_owned()).collect();
        let mut upg_sz = pref_sz;
        assert!(fold_namespace_entries(&mut upg_b, &mut upg_sz, mask, &[(m1.borrow(), 1)]));
        let upg_smap = finish_namespaces_smap(upg_sz, upg_b);

        assert_eq!(ext_sz, fresh_sz);
        for idx in 0..num_buckets {
            assert_eq!(
                collect_bucket(fresh_smap.borrow().field1().buckets().get(idx).unwrap()),
                collect_bucket(ext_smap.borrow().field1().buckets().get(idx).unwrap()),
            );
        }
        // Check exact final visibilities.
        let lookup = |n: Ref<'_, lean::Name>| -> Option<usize> {
            let bkt = fresh_smap.borrow().field1().buckets().get(bucket_of(n, mask)).unwrap();
            collect_bucket(bkt).into_iter().find(|(k, _)| k == &name_text(n.erase())).map(|(_, v)| v)
        };
        assert_eq!(lookup(a.borrow()), Some(0));
        assert_eq!(lookup(b.borrow()), Some(1));
        assert_eq!(lookup(c.borrow()), Some(1));
        assert_eq!(lookup(d.borrow()), Some(0));
        // Prefix snapshot itself was not mutated by extending `ext_b` or upgrading `upg_b`.
        let pref_lookup = |n: Ref<'_, lean::Name>| -> Option<usize> {
            let bkt = pref_smap.borrow().field1().buckets().get(bucket_of(n, mask)).unwrap();
            collect_bucket(bkt).into_iter().find(|(k, _)| k == &name_text(n.erase())).map(|(_, v)| v)
        };
        let upg_lookup = |n: Ref<'_, lean::Name>| -> Option<usize> {
            let bkt = upg_smap.borrow().field1().buckets().get(bucket_of(n, mask)).unwrap();
            collect_bucket(bkt).into_iter().find(|(k, _)| k == &name_text(n.erase())).map(|(_, v)| v)
        };
        assert_eq!(pref_lookup(a.borrow()), Some(0));
        assert_eq!(upg_lookup(a.borrow()), Some(1));
        assert_eq!(pref_lookup(d.borrow()), None);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn namespaces_ext_state_matches_lean_add_imported_fn() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                type Native = crate::meta::Meta;
                super::super::set_imports(&["Lean".into()]);
                let mut layer = super::super::Meta::<Native>::load().expect("meta image");
                let mut e = crate::elab::Elab::new(Native::new(
                    crate::env::Store::empty(),
                    crate::env::Env::new(Vec::new()),
                    crate::info::Info::default(),
                ));
                layer.rt.with_test_elab(&mut e, |rt| {
                    let exts_ref = rt.find_str("Lean.persistentEnvExtensionsRef").expect("persistentEnvExtensionsRef");
                    let cell = rt.call_objs(exts_ref, vec![]).unwrap();
                    let exts = cell.borrow().read_ref_cell(false);
                    let p = (0..exts.borrow().array_size())
                        .map(|k| exts.borrow().array_get(k))
                        .find(|p| name_text(p.field(1)) == NAMESPACES_EXT)
                        .expect("namespacesExt")
                        .to_owned();
                    let i = ext_idx(p.borrow().field(0));
                    let module = rt.elab().module;
                    let image_table = image_entry_table(rt, NAMESPACES_EXT).unwrap();
                    let env_root = environment(rt, module).unwrap();
                    let opts = super::super::options::header(rt).unwrap().erase();
                    let ctx = Obj::ctor(0, [env_root.into_obj(), opts], 0);

                    // Reference: Lean 4.37's `namespacesExt.addImportedFn`.
                    let ordered = lean_entries(
                        rt,
                        module,
                        i,
                        EntrySource::Declarations,
                        NAMESPACES_EXT,
                        image_table.present(),
                        |rt, m| Ok(visible_image_entries(rt, m, &image_table)),
                        |_| Vec::new(),
                    ).unwrap();
                    let add = p.borrow().field(2).to_owned();
                    let out = rt.apply_obj(add, [ordered, ctx, Obj::scalar(0)]).unwrap();
                    let lean_st = est_value_obj(rt, out, "namespacesExt lean state").unwrap();

                    // Fast Rust builder (cold miss -> populates cache, then warm hit).
                    rt.host.exts.namespaces_cache.clear();
                    let (fast1, purity1) = namespaces_ext_state(rt, module, &image_table, |_| Vec::new()).unwrap().expect("fast build");
                    assert_eq!(purity1, ImportPurity::Pure);
                    assert_eq!(rt.host.exts.namespaces_cache.len(), 1);
                    assert!(!rt.host.exts.namespaces_cache[0].smap.ref_handle().is_persistent(), "evictable cache entries must stay normally owned");
                    let (fast2, purity2) = namespaces_ext_state(rt, module, &image_table, |_| Vec::new()).unwrap().expect("cached build");
                    assert_eq!(purity2, ImportPurity::Pure);
                    assert!(fast2.borrow().same(fast1.borrow()), "exact cache hit must reuse SMap");

                    // Structural equality across stage1, size, every bucket's AssocList, and map2.
                    let l_smap = lean_st.borrow().downcast::<lean::SMap<lean::Name, Any>>().unwrap();
                    let f_smap = fast1.borrow().downcast::<lean::SMap<lean::Name, Any>>().unwrap();
                    assert_eq!(f_smap.field0(), l_smap.field0());
                    assert_eq!(f_smap.field1().size().small(), l_smap.field1().size().small());
                    assert_eq!(f_smap.field1().buckets().len(), l_smap.field1().buckets().len());
                    for b in 0..l_smap.field1().buckets().len() {
                        let mut lb = l_smap.field1().buckets().get(b).unwrap();
                        let mut fb = f_smap.field1().buckets().get(b).unwrap();
                        loop {
                            match (lb.view(), fb.view()) {
                                (lean::AssocListView::Nil, lean::AssocListView::Nil) => break,
                                (lean::AssocListView::Cons(lc), lean::AssocListView::Cons(fc)) => {
                                    assert!(lean_rt::name::eq(lc.key(), fc.key()), "bucket {b} key mismatch");
                                    assert_eq!(lc.value().unbox(), fc.value().unbox(), "bucket {b} vis mismatch");
                                    lb = lc.tail();
                                    fb = fc.tail();
                                }
                                _ => panic!("bucket {b} length mismatch"),
                            }
                        }
                    }
                    assert!(same(f_smap.field2().erase(), l_smap.field2().erase()), "map2 mismatch");
                });
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn import_built_mru_touches_and_evicts_lru() {
        let project = crate::shared::Shared::from(Vec::new());
        let order = crate::shared::Shared::from(Vec::new());
        let mk_view = |layer: usize| ImportView {
            module: Name::ANON,
            project: project.clone(),
            order: order.clone(),
            visible: None,
            main_module: None,
            layers: [layer, 0, 0, 0],
        };
        let mut views = Vec::new();
        for k in 0..MAX_IMPORT_BUILT_VIEWS {
            ensure_import_built(&mut views, mk_view(k));
        }
        assert_eq!(views.len(), MAX_IMPORT_BUILT_VIEWS);
        // Touching the oldest view promotes it to MRU (tail).
        touch_import_built(&mut views, 0);
        assert_eq!(views.last().unwrap().view.layers[0], 0);
        // Inserting a new view evicts the LRU entry (1), keeping the touched view (0).
        ensure_import_built(&mut views, mk_view(MAX_IMPORT_BUILT_VIEWS));
        assert_eq!(views.len(), MAX_IMPORT_BUILT_VIEWS);
        assert!(views.iter().any(|b| b.view.layers[0] == 0));
        assert!(!views.iter().any(|b| b.view.layers[0] == 1));
        assert_eq!(views.last().unwrap().view.layers[0], MAX_IMPORT_BUILT_VIEWS);
        // Re-ensuring an existing view promotes it without growing the table.
        ensure_import_built(&mut views, mk_view(2));
        assert_eq!(views.len(), MAX_IMPORT_BUILT_VIEWS);
        assert_eq!(views.last().unwrap().view.layers[0], 2);
    }

    #[test]
    fn build_indirect_mod_use_state_handles_expansions_duplicates_and_malformed() {
        let mk_entry = |kind: &str, decl: &str| {
            Obj::ctor(0, [Obj::string(kind), Obj::<lean::Name>::of_str(decl).erase()], 0)
        };
        let empty = Persistent::empty_array().to_obj();
        let mod0 = Obj::array((0..18).map(|i| mk_entry("simp", &format!("Ind.d{i}"))));
        let mod2 = Obj::array([
            mk_entry("instance", "Ind.d3"),
            mk_entry("simp", "Ind.d17"),
            mk_entry("grind", "Ind.d18"),
        ].into_iter());
        let mod4 = Obj::array([
            mk_entry("simp", "Ind.d3"),
            mk_entry("instance", "Ind.d3"),
        ].into_iter());
        let ordered = Obj::array([mod0, empty.clone(), mod2, empty, mod4].into_iter());
        let st = build_indirect_mod_use_state(ordered.borrow()).unwrap();
        assert!(st.borrow().field(0).is_scalar() && st.borrow().field(0).unbox() == 0);
        let raw = st.borrow().field(1).downcast::<lean::HashMapRaw<lean::Name, Any>>().unwrap();
        assert_eq!(raw.size().to_machine::<usize>(), Some(19));
        // 19 entries -> (19 * 4) / 3 = 25 > 16 -> expanded to 32 buckets.
        assert_eq!(raw.buckets().len(), 32);
        let find_mods = |name: &str| -> Option<Vec<usize>> {
            let key = Obj::<lean::Name>::of_str(name);
            let h = lean_rt::name::hash(key.borrow());
            let fold = h ^ (h >> 32);
            let idx = ((fold ^ (fold >> 16)) as usize) & (raw.buckets().len() - 1);
            let mut cur = raw.buckets().get(idx).unwrap();
            while let lean::AssocListView::Cons(c) = cur.view() {
                if lean_rt::name::eq(c.key(), key.borrow()) {
                    let arr = c.value().downcast::<lean_rt::view::Array<Any>>().unwrap();
                    return Some(arr.iter().map(Ref::unbox).collect());
                }
                cur = c.tail();
            }
            None
        };
        assert_eq!(find_mods("Ind.d0"), Some(vec![0]));
        assert_eq!(find_mods("Ind.d3"), Some(vec![0, 2, 4, 4]));
        assert_eq!(find_mods("Ind.d17"), Some(vec![0, 2]));
        assert_eq!(find_mods("Ind.d18"), Some(vec![2]));
        assert_eq!(find_mods("Ind.absent"), None);

        // Malformed entry returns None.
        let bad = Obj::array([Obj::array([Obj::ctor(0, [Obj::string("k"), Obj::scalar(9)], 0)].into_iter())].into_iter());
        assert!(build_indirect_mod_use_state(bad.borrow()).is_none());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn indirect_mod_use_ext_matches_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = environment(rt, Name::ANON).unwrap().into_obj();
                let ctx = Obj::ctor(0, [env, Obj::scalar(0)], 0);
                let ext_fn = rt.find_str(INDIRECT_MOD_USE_EXT).unwrap();
                let p = rt.call_values(ext_fn, Vec::new()).unwrap();
                let add_imp = p.borrow().field(2).to_owned();
                let mk_entry = |kind: &str, decl: &str| {
                    Obj::ctor(0, [Obj::string(kind), Obj::<lean::Name>::of_str(decl).erase()], 0)
                };
                let empty = Persistent::empty_array().to_obj();
                let m0 = Obj::array((0..22).map(|i| mk_entry("simp", &format!("IRInd.d{i}"))));
                let m2 = Obj::array((15..26).map(|i| mk_entry("inst", &format!("IRInd.d{i}"))));
                let m3 = Obj::array([
                    mk_entry("grind", "IRInd.d17"),
                    mk_entry("simp", "IRInd.d17"),
                    mk_entry("simp", "IRInd.d0"),
                ].into_iter());
                for ordered in [
                    Obj::array(std::iter::empty()),
                    Obj::array([m0, empty.clone(), m2, m3].into_iter()),
                ] {
                    let ir_out = rt.apply_obj(add_imp.clone(), [ordered.clone(), ctx.clone(), Obj::scalar(0)]).unwrap();
                    let ir_st = est_value_obj(rt, ir_out, "indirectModUseExt addImportedFn").unwrap();
                    let ru_st = build_indirect_mod_use_state(ordered.borrow()).unwrap();
                    assert!(ir_st.borrow().field(0).is_scalar() && ir_st.borrow().field(0).unbox() == 0);
                    assert!(ru_st.borrow().field(0).is_scalar() && ru_st.borrow().field(0).unbox() == 0);
                    let ir_m = ir_st.borrow().field(1).downcast::<lean::HashMapRaw<lean::Name, Any>>().unwrap();
                    let ru_m = ru_st.borrow().field(1).downcast::<lean::HashMapRaw<lean::Name, Any>>().unwrap();
                    assert_eq!(ir_m.size().to_machine::<usize>(), ru_m.size().to_machine::<usize>());
                    assert_eq!(ir_m.buckets().len(), ru_m.buckets().len());
                    fn same_bucket(
                        a: Ref<'_, lean::AssocList<lean::Name, Any>>,
                        b: Ref<'_, lean::AssocList<lean::Name, Any>>,
                    ) -> bool {
                        match (a.view(), b.view()) {
                            (lean::AssocListView::Nil, lean::AssocListView::Nil) => true,
                            (lean::AssocListView::Cons(x), lean::AssocListView::Cons(y)) => {
                                let xa = x.value().downcast::<lean_rt::view::Array<Any>>().unwrap();
                                let ya = y.value().downcast::<lean_rt::view::Array<Any>>().unwrap();
                                lean_rt::name::eq(x.key(), y.key())
                                    && xa.len() == ya.len()
                                    && xa.iter().zip(ya.iter()).all(|(u, v)| u.same(v))
                                    && same_bucket(x.tail(), y.tail())
                            }
                            _ => false,
                        }
                    }
                    for (ab, bb) in ir_m.buckets().iter().zip(ru_m.buckets().iter()) {
                        assert!(same_bucket(ab, bb), "indirectModUseExt bucket mismatch");
                    }
                    realize::certify_pure_root(rt, ru_st.borrow());
                }
            });
        }).unwrap().join().unwrap();
    }
}

/// Field `i` of the environment's external object `o` of kind `k`, materialized on first projection, which `o` keeps:
/// borrowed as long as it.
pub(super) fn handle_field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize, k: usize) -> R<Ref<'a>> {
    match k {
        // The constants map (`ConstMap`): `map₁` (`ImportedConsts ConstantInfo`), and `map₂` (current module's `PHashMap`).
        K_CONSTS if i == 0 => Ok(constants_ref(o).imported.ref_handle()),
        K_CONSTS if i == 1 => module_constant_map(rt, o),
        // `ImportedConsts ConstantInfo`: field 0 is `cache?` (`none`), field 1 is `tree` (materialized lazily).
        K_IMPORTED_CONSTS if i == 0 => Ok(Ref::scalar(0)),
        K_IMPORTED_CONSTS if i == 1 => Ok(o.external::<ImportedConstsHandle>().unwrap().get().materialize(rt)?.tree().erase()),
        // `Environment.importedExtraConsts` (`ImportedConsts Unit`): field 0 is `cache?` (`none`), field 1 is `tree`.
        K_MODULES if i == 0 => Ok(Ref::scalar(0)),
        K_MODULES if i == 1 => Ok(realize::handle_const2modidx(rt, o)?.field(1)),
        // An artifact image's `ModuleData`.
        K_MODULE_DATA => module_data_field(rt, o, i),
        // A collection of `Environment.asyncConstsMap`.
        K_ASYNC_CONSTS => async_consts_field(rt, o, i),
        reader::K_SAVED_REALIZATION => reader::realization_field(rt, o, i),
        _ => trap(format!("projection of an external object of kind {k}")),
    }
}

/// The scalar field at offset 0 of the environment's external object `o` of kind `k`, when it has one.
pub(super) fn handle_scalar<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>, k: usize) -> Option<u64> {
    match k {
        K_MODULE_DATA => Some(module_data_is_module(rt, o)),
        _ => None,
    }
}
