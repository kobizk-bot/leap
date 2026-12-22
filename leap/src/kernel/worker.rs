//! The file build's kernel process. Requests carry self-contained declarations, retaining metadata for readback.
//! The kernel environment survives requests; decoded elaborator terms live only for one request. Inductive
//! recursors return to the elaborator for binder-name reconstruction.
use super::{Diagnostic, Kernel};
use crate::build::write::Writer;
use crate::env::{Const, Env, Hints, Block, Kind, Store};
use crate::expr::Expr;
use crate::name::{Name, Part};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::process::{Child, Command, Stdio};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub(crate) enum Component { Str(String), Num(u64) }
pub(crate) type WireName = Vec<Component>;

/// Keep the dependency registry in its wire format. Forks, image loads and retries can
/// forward a module's names without retaining a separate allocation per component.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct HiddenNames(std::sync::Arc<[u8]>);

impl Serialize for HiddenNames {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        bytes::serialize(&self.0, s)
    }
}

impl<'de> Deserialize<'de> for HiddenNames {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Self(bytes::deserialize(d)?.into()))
    }
}

impl From<Vec<WireName>> for HiddenNames {
    fn from(names: Vec<WireName>) -> Self {
        if names.is_empty() { return Self::default(); }
        Self(bincode::serialize(&names).expect("encode exported names").into())
    }
}

impl HiddenNames {
    pub(crate) fn is_empty(&self) -> bool { self.0.is_empty() }

    fn register(&self, input: &mut leap_kernel::parse::Input, module: u32) -> Result<(), String> {
        if self.is_empty() { return Ok(()); }
        let names: Vec<WireName> = bincode::deserialize(&self.0).map_err(|e| format!("exported names for module {module}: {e}"))?;
        let keys: Vec<_> = names.iter().map(|n| kernel_name(input, n)).collect();
        input.register_unexposed_defs(module, &keys).map_err(|e| e.to_string())
    }
}

pub(crate) type HiddenByModule = im::OrdMap<u32, HiddenNames>;

fn name(st: &Store, n: Name) -> WireName {
    wire_name(&st.names, n)
}

pub(crate) fn wire_name(names: &crate::name::Names, n: Name) -> WireName {
    names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => Component::Str(names.sym_str(s).into()),
        Part::Num(n) => Component::Num(n),
    }).collect()
}

fn intern(st: &mut Store, n: WireName) -> Name {
    n.into_iter().fold(Name::ANON, |p, c| match c {
        Component::Str(s) => st.names.str(p, &s),
        Component::Num(n) => st.names.num(p, n),
    })
}

/// A module as the kernel's artifact sections name it: the build's index of the module and its name, its direct
/// imports in source order, repeats included (each import's index and the BLAKE3 of its kernel section), and the
/// partial definitions of its imports it sees as axioms (each its owner and name, or in a [`BootstrapSections`] its
/// index in the set's list).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeModule<A = (u32, WireName)> {
    pub index: u32,
    pub name: String,
    pub imports: Vec<(u32, crate::artifact::Hash)>,
    pub(crate) partial_axioms: Vec<A>,
    pub(crate) expose_all: bool,
    pub(crate) expose_private_of: Vec<u32>,
    /// Non-partial definitions owned by this module that are exported as axioms (registered after import).
    pub(crate) unexposed_defs: HiddenNames,
}

impl NativeModule {
    fn with_kernel<T>(&self, input: &mut leap_kernel::parse::Input,
        f: impl FnOnce(&mut leap_kernel::parse::Input, &leap_kernel::parse::artifact::Module<'_>) -> T,
    ) -> T {
        let partial_axioms: Vec<_> = self.partial_axioms.iter().map(|(owner, name)| (*owner, kernel_name(input, name))).collect();
        self.with_kernel_axioms(input, &partial_axioms, f)
    }
}

impl<A> NativeModule<A> {
    fn with_kernel_axioms<T>(&self, input: &mut leap_kernel::parse::Input, partial_axioms: &[(u32, leap_kernel::term::Name)],
        f: impl FnOnce(&mut leap_kernel::parse::Input, &leap_kernel::parse::artifact::Module<'_>) -> T,
    ) -> T {
        let imports: Vec<leap_kernel::parse::artifact::Import> = self.imports.iter()
            .map(|&(module, hash)| leap_kernel::parse::artifact::Import { module, hash }).collect();
        f(input, &leap_kernel::parse::artifact::Module {
            index: self.index,
            name: &self.name,
            toolchain: crate::artifact::toolchain(),
            imports: &imports,
            partial_axioms,
            expose_all: self.expose_all,
            expose_private_of: &self.expose_private_of,
        })
    }
}

/// The dependencies' bootstrap sections in replay order ([`BuildKernel::write_bootstrap_image`]), with the partial
/// definitions the set's modules export as axioms listed once: each module names those it sees as axioms by their index
/// in `partial_axioms`.
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct BootstrapSections {
    pub partial_axioms: Vec<(u32, WireName)>,
    pub(crate) unexposed_defs: HiddenByModule,
    pub sections: Vec<(NativeModule<u32>, SectionAt)>,
}

/// A failed image write cannot be repaired by replaying the build worker. Keep it distinct from
/// losing the kernel process or a failure while replaying the sections, including across the wire.
#[derive(Debug, Serialize, Deserialize)]
pub enum BootstrapImageError {
    Kernel(String),
    Internal(String),
    Write(String),
}

impl From<leap_kernel::error::Error> for BootstrapImageError {
    fn from(e: leap_kernel::error::Error) -> Self {
        match super::internal_message(&e) {
            Some(message) => Self::Internal(message),
            None => Self::Kernel(e.to_string()),
        }
    }
}

impl From<String> for BootstrapImageError {
    fn from(reason: String) -> Self { Self::Kernel(reason) }
}

type BootstrapImageReply = Result<Option<Vec<(u32, crate::artifact::Hash)>>, BootstrapImageError>;

/// The kernel names of a [`BootstrapSections`]' partial axioms in one kernel input, each interned when a module first
/// sees it.
struct AxiomNames<'a> {
    all: &'a [(u32, WireName)],
    names: Vec<Option<leap_kernel::term::Name>>,
}

impl<'a> AxiomNames<'a> {
    fn new(all: &'a [(u32, WireName)]) -> Self {
        Self { all, names: vec![None; all.len()] }
    }

    fn seen(&mut self, input: &mut leap_kernel::parse::Input, module: &NativeModule<u32>) -> Vec<(u32, leap_kernel::term::Name)> {
        module.partial_axioms.iter().map(|&i| {
            let (owner, name) = &self.all[i as usize];
            (*owner, *self.names[i as usize].get_or_insert_with(|| kernel_name(input, name)))
        }).collect()
    }
}

/// The kernel's handle of wire name `name`.
fn kernel_name(input: &mut leap_kernel::parse::Input, name: &WireName) -> leap_kernel::term::Name {
    name.iter().fold(0, |prefix, part| match part {
        Component::Str(s) => input.str_name(prefix, s),
        Component::Num(n) => input.num_name(prefix, (*n).into()),
    })
}

/// How a module's kernel section came to be.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance {
    /// Elaborated from source.
    Source,
    /// Stock's declarations standing in for a module the stack did not build, checked.
    StandIn,
}

impl Provenance {
    fn kernel(self) -> leap_kernel::parse::artifact::Provenance {
        match self {
            Provenance::Source => leap_kernel::parse::artifact::Provenance::Source,
            Provenance::StandIn => leap_kernel::parse::artifact::Provenance::StandIn,
        }
    }
}

/// A kernel section of a module artifact: its file, where it lies, and its BLAKE3.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct SectionAt {
    pub path: std::path::PathBuf,
    pub offset: u64,
    pub len: u64,
    pub hash: crate::artifact::Hash,
}

/// What a build's kernel was given besides its modules' checks, which an import root's kernel takes again
/// ([`BuildKernel::open_root`]): the dependencies' image and its sections, the modules named, the sections of the build's
/// modules it installed or committed, in order, and the partial definitions the modules export as axioms.
#[derive(Clone, Default)]
pub struct KernelSources {
    /// Packed dependency slots in the kernel image, and its first free slot.
    pub(crate) image_slots: Option<(Vec<u32>, u32)>,
    pub image: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
    pub registered: Vec<(u32, String)>,
    /// Each without its partial axioms, which grow with the build: an import root computes those of the sections it
    /// takes (`Core::import_root`). The boolean records whether the section was imported from the shared user cache
    /// (`ImportCachedSection`) rather than committed in this build (`ImportSection`).
    pub imported: Vec<(NativeModule, SectionAt, bool)>,
    /// The partial definitions the build's modules export as axioms, by module (`Artifacts::partial_axioms`).
    pub partial_axioms: Vec<(u32, WireName)>,
    /// The non-partial definitions the build's modules export as axioms, grouped by module.
    pub(crate) unexposed_defs: HiddenByModule,
    /// Append-only kernel-written trust journal shared across kernel restarts and isolated workers in this build.
    pub trust_log: Option<std::path::PathBuf>,
}

impl KernelSources {
    pub(crate) fn image_index(&self, index: u32) -> u32 {
        let Some((slots, end)) = &self.image_slots else { return index };
        slots.get(index as usize).copied().unwrap_or_else(|| end + (index - slots.len() as u32))
    }

    /// Only the modules present in this image have installed rows to register against.
    pub(crate) fn image_hidden(&self, defs: &HiddenByModule, sections: &[(u32, crate::artifact::Hash)]) -> Vec<(u32, HiddenNames)> {
        let installed: FxHashSet<_> = sections.iter().map(|&(k, _)| k).collect();
        defs.iter().filter_map(|(&k, names)| {
            let index = self.image_index(k);
            installed.contains(&index).then(|| (index, names.clone()))
        }).collect()
    }

    pub(crate) fn image_module(&self, mut module: NativeModule) -> NativeModule {
        if self.image_slots.is_some() {
            module.index = self.image_index(module.index);
            for (i, _) in &mut module.imports { *i = self.image_index(*i); }
            for (i, _) in &mut module.partial_axioms { *i = self.image_index(*i); }
            for i in &mut module.expose_private_of { *i = self.image_index(*i); }
        }
        module
    }

    /// The imported sections in the closure of `imports`, in installation order.
    pub(crate) fn closure(&self, imports: &[u32]) -> Vec<&(NativeModule, SectionAt, bool)> {
        let mut wanted: rustc_hash::FxHashSet<u32> = imports.iter().copied().collect();
        let mut taken = vec![false; self.imported.len()];
        for (i, (module, _, _)) in self.imported.iter().enumerate().rev() {
            if wanted.contains(&module.index) {
                taken[i] = true;
                wanted.extend(module.imports.iter().map(|&(index, _)| index));
            }
        }
        self.imported.iter().zip(taken).filter_map(|(m, t)| t.then_some(m)).collect()
    }
}

#[derive(Serialize, Deserialize)]
enum Request {
    /// The build's module `index` is `name`, for every section that names it: once per module, outside any module.
    RegisterModule { index: u32, name: String },
    /// Batch of `(index, name)` module registrations in a single round-trip, outside any module.
    RegisterModules(Vec<(u32, String)>),
    /// Batch of `(module_index, unexposed_def_names)` registrations, outside any module.
    RegisterUnexposedDefs(Vec<(u32, HiddenNames)>),
    /// Install a module built in this build from its kernel section, over its imports already installed.
    /// After module elaboration begins, the kernel accepts only digests it committed itself in this build.
    ImportSection(NativeModule, SectionAt),
    /// Install a module from a pre-existing artifact in the user cache store (`~/.cache/leap/artifacts`), verifying
    /// the path resolves inside the cache directory and the module was not begun for elaboration in this build.
    ImportCachedSection(NativeModule, SectionAt),
    /// Register `(module_index, section_hash)` pairs of checkpoints that already existed before this build started.
    /// Accepted only before the first `BeginModule` or `Fork`.
    AllowPreexisting(Vec<(u32, crate::artifact::Hash)>),
    /// Write the dependencies' kernel image and return the section order stored in its registry.
    WriteBootstrapImage(std::path::PathBuf, BootstrapSections, Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>),
    /// Take the dependencies' kernel image at the path, of their bootstrap sections `(index, hash)` in replay order, as
    /// the kernel, with the definitions those sections export as axioms.
    LoadBootstrapImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>, Vec<(u32, HiddenNames)>),
    /// Load an optional prefix bootstrap image and replay the remaining sections directly in this worker.
    LoadAndReplayBootstrap(
        Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
        BootstrapSections,
    ),
    /// Take the dependencies' kernel image at the path, as `LoadBootstrapImage` does, as an import root's kernel
    /// (`snapshot::load_bootstrap_mapped_root`), which publishes nothing.
    LoadRootImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Become the kernel of an import root of no imports: one without declarations (`Input::new_root`).
    NewRoot,
    /// Enter the import root `index` named `name` over its direct imports, which the root's kernel has (from its image
    /// or its imported sections): once, in a root's kernel. Its view lasts as long as the worker.
    EnterRoot {
        index: u32,
        name: String,
        imports: Vec<u32>,
        partial_axioms: Vec<(u32, WireName)>,
        expose_all: bool,
        expose_private_of: Vec<u32>,
    },
    /// Enter a module over its imports' sections.
    BeginModule(NativeModule),
    /// Commit the entered module and answer its kernel section (BLAKE3, then the bytes).
    CommitModule(Provenance),
    RollbackModule,
    /// Check a batch. The reply acknowledges completion with an empty body or CHECK_DETAILS.
    Check(#[serde(with = "bytes")] Vec<u8>, Vec<CheckLimit>),
    /// Retrieve the oldest uncollected refusal or error, after reading the check receipts.
    CheckDetails,
    /// Check a stand-in module's declarations atomically under one uniform limit, with no fallback axiom
    /// substitution or per-declaration skipping on refusal.
    CheckStrict(#[serde(with = "bytes")] Vec<u8>, CheckLimit),
    Inductive(#[serde(with = "bytes")] Vec<u8>),
    /// Check a batch and keep it installed as a tentative layer: the elaborator publishes it next, or retracts it.
    /// The prefix retains each installation's limits; the candidates use the caller's explicit limits.
    Tentative(#[serde(with = "bytes")] Vec<u8>, Option<usize>, Budget),
    /// Validate a staged declaration after a recoverable prefix, then discard the entire check.
    Probe(#[serde(with = "bytes")] Vec<u8>, Budget, bool),
    /// Roll back the tentative layers from this depth on.
    Retract(u32),
    /// Lean's `Kernel.whnf`, `Kernel.isDefEq` or `Kernel.check`: auxiliary declarations, then the query's terms as
    /// definitions (`Op::arity` of them) closed over the given number of leading local binders.
    KernelQuery(#[serde(with = "bytes")] Vec<u8>, u32, super::Op),
    Declared(WireName),
    /// Open a session of this kernel for another client, which connects to the abstract unix socket of the name: outside
    /// any module, thawed with the requested number of checking threads. Answers the session's [`EndpointId`].
    Fork(String, usize),
    /// Write this kernel's input as a dependency image at the path, of the sections `(index, hash)` it installed, in
    /// order: outside any module ([`BuildKernel::restage`]).
    WriteImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Freeze this kernel's current input and write a dependency image asynchronously on a helper thread,
    /// renaming atomically to `path` on completion (or writing `path.with_extension("err")` on failure).
    StartWriteImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    /// Wait for a background `StartWriteImage` targeting `path` to complete and return its result.
    AwaitWriteImage(std::path::PathBuf),
    /// Publish the base kernel's current input as `LATEST_FROZEN` so subsequent `fork_async` calls include every
    /// section replayed so far.
    PublishFrozen,
    /// Answer, then end once every session of this kernel has ended ([`BuildKernel::restage`]).
    Retire,
    Quit,
}

/// How a client tells that the kernel process serving it ended: before its request (no request of its ran) or while
/// its request ran. A lane panics with them, and its zygote builds the lane's module again
/// (`crate::build::recovery::replay_after`).
pub const LOST_IDLE: &str = "kernel lost while idle";
pub const LOST_IN_REQUEST: &str = "kernel lost during a request";

/// Previously installed declarations in transport order, followed by one candidate batch.
#[derive(Serialize, Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct Budget { prefix: Vec<CheckLimit>, candidates: CheckLimit }

/// Per-declaration limits paired with the declarations in transport order.
#[derive(Serialize, Deserialize, Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct CheckLimit { pub heartbeats: u64, pub max_rec_depth: u32 }

impl Budget {
    fn apply_staged(prefix: &mut [CheckLimit], written: &[&Const], staged: &[(Const, CheckLimit)]) {
        // An auxiliary isn't installed yet. Match the exact declaration emitted by
        // transport, even if a different installation has the same name.
        if !staged.is_empty() {
            let limits: rustc_hash::FxHashMap<_, _> = staged.iter().map(|(c, limit)| (std::ptr::from_ref(c), *limit)).collect();
            for (c, bound) in written.iter().zip(prefix) {
                if let Some(limit) = limits.get(&std::ptr::from_ref(*c)) {
                    *bound = *limit;
                }
            }
        }
    }

    #[cfg(test)]
    const NONE: Self = Budget { prefix: Vec::new(), candidates: CheckLimit { heartbeats: 0, max_rec_depth: 0 } };
}

/// Lean's limits on an `addDecl` check (`Environment.addDecl`'s `maxHeartbeat` and `cancelTk?`): the kernel's heartbeat
/// budget (`Core.getMaxHeartbeats`, none with 0), and whether the check is cancelled, which the wait for its answer
/// polls. A cancelled check is interrupted in the worker ([`EndpointId::cancel`]).
pub struct Limits<'a> {
    pub heartbeats: u64,
    pub max_rec_depth: u32,
    pub cancelled: &'a dyn Fn() -> bool,
}

impl Limits<'_> {
    pub(crate) fn check_limit(&self) -> CheckLimit {
        CheckLimit { heartbeats: self.heartbeats, max_rec_depth: self.max_rec_depth }
    }
}

impl Limits<'static> {
    /// Native declarations use the options at the declaration, in raw heartbeats.
    pub(crate) fn from_options(opts: &crate::meta::Opts) -> Self {
        Self { heartbeats: opts.max_heartbeats.saturating_mul(1000), max_rec_depth: opts.max_rec_depth, cancelled: &|| false }
    }

    /// No candidate budget or cancellation token. Pending declarations carry their own limits.
    pub const NONE: Self = Limits { heartbeats: 0, max_rec_depth: 0, cancelled: &|| false };
}

/// A typed kernel refusal of a stand-in module's declarations ([`BuildKernel::check_stand_in`]).
#[derive(Clone, Debug)]
pub struct StandInCheckError {
    pub kind: &'static str,
    pub message: String,
    pub report: Option<super::report::Report>,
}

/// Classify a kernel check failure into a stable machine-readable diagnostic kind.
pub fn report_kind(report: Option<&super::report::Report>, message: &str) -> &'static str {
    match report.map(|r| &r.exception) {
        Some(super::report::Exception::DeterministicTimeout) => "timeout",
        Some(super::report::Exception::DeepRecursion) => "maxRecDepth",
        Some(super::report::Exception::ExcessiveMemory) => "excessiveMemory",
        Some(super::report::Exception::Interrupted) => "interrupted",
        Some(_) => "kernel",
        None if message.contains("deterministic timeout") => "timeout",
        None if message.contains("deep recursion") || message.contains("maximum recursion depth") => "maxRecDepth",
        None if message.contains("excessive memory") => "excessiveMemory",
        None if message.contains("interrupted") => "interrupted",
        None => "kernel",
    }
}

/// Only a refusal leaves the endpoint available for rollback or a different attempt.
/// Losing the reply to a commit is also irreversible for its caller.
#[derive(Debug, Serialize, Deserialize)]
pub enum RequestError {
    Refused(String),
    Irreversible(String),
}

#[derive(Serialize, Deserialize)]
struct Response {
    #[serde(with = "bytes::result")]
    result: Result<Vec<u8>, RequestError>,
    diagnostic: Option<Diagnostic>,
    instructions: u64,
    /// The worker's [`crate::instr::cpu_times`].
    cpu: [u64; 2],
    /// The worker's cycles since it started.
    cycles: u64,
    counters_sound: bool,
}

/// Byte payloads on the wire as one length and the raw bytes (serde's own `Vec<u8>` goes element by element).
mod bytes {
    use serde::{Deserializer, Serializer, de};

    pub fn serialize<S: Serializer>(bytes: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(bytes)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        struct Bytes;
        impl de::Visitor<'_> for Bytes {
            type Value = Vec<u8>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("bytes")
            }
            fn visit_byte_buf<E: de::Error>(self, bytes: Vec<u8>) -> Result<Vec<u8>, E> {
                Ok(bytes)
            }
            fn visit_bytes<E: de::Error>(self, bytes: &[u8]) -> Result<Vec<u8>, E> {
                Ok(bytes.to_vec())
            }
        }
        d.deserialize_byte_buf(Bytes)
    }

    /// A result whose success is a byte payload.
    pub mod result {
        use super::super::RequestError;
        use serde::{Deserialize, Deserializer, Serialize, Serializer};

        #[derive(Serialize)]
        enum Ref<'a> {
            Ok(#[serde(with = "super")] &'a [u8]),
            Err(&'a RequestError),
        }

        #[derive(Deserialize)]
        enum Owned {
            Ok(#[serde(with = "super")] Vec<u8>),
            Err(RequestError),
        }

        pub fn serialize<S: Serializer>(result: &Result<Vec<u8>, RequestError>, s: S) -> Result<S::Ok, S::Error> {
            match result {
                Ok(bytes) => Ref::Ok(bytes),
                Err(error) => Ref::Err(error),
            }.serialize(s)
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Result<Vec<u8>, RequestError>, D::Error> {
            Ok(match Owned::deserialize(d)? {
                Owned::Ok(bytes) => Ok(bytes),
                Owned::Err(error) => Err(error),
            })
        }
    }
}

fn send<T: Serialize>(w: &mut impl Write, value: &T) -> Result<(), String> {
    bincode::serialize_into(&mut *w, value).map_err(|e| format!("kernel worker write: {e}"))?;
    w.flush().map_err(|e| format!("kernel worker flush: {e}"))
}

fn receive<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> Result<T, String> {
    bincode::deserialize_from(r).map_err(|e| format!("kernel worker read: {e}"))
}

/// Read the next framed message from `r`, returning `Ok(None)` on a clean EOF before any byte of the
/// next message (normal shutdown when the client closes the stream without sending `Quit`).
fn receive_next<T: serde::de::DeserializeOwned>(r: &mut impl Read) -> Result<Option<T>, String> {
    let mut first = [0u8; 1];
    loop {
        match r.read(&mut first) {
            Ok(0) => return Ok(None),
            Ok(_) => break,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("kernel worker read: {e}")),
        }
    }
    let mut chained = std::io::Read::chain(&first[..], r);
    receive(&mut chained).map(Some)
}

/// Optional stderr fd for spawned kernel workers (`--run-main` redirects fd 2 to the program's output
/// file, so kernel workers inherit this saved build-stderr fd instead of polluting program output).
static WORKER_STDERR: std::sync::OnceLock<std::os::fd::OwnedFd> = std::sync::OnceLock::new();

pub(crate) fn set_worker_stderr(fd: std::os::fd::OwnedFd) {
    let _ = WORKER_STDERR.set(fd);
}

fn worker_stderr() -> Stdio {
    if let Some(saved) = WORKER_STDERR.get() && let Ok(dup) = saved.try_clone() {
        return Stdio::from(dup);
    }
    Stdio::inherit()
}

pub enum BuildKernel {
    Background(Worker),
    #[cfg(test)]
    Local(Kernel),
}

impl BuildKernel {
    #[cfg(test)]
    pub(crate) fn local_test() -> Self {
        Endpoint::local();
        Self::Local(Kernel::empty(std::num::NonZeroUsize::MIN))
    }

    pub fn start() -> Result<Self, String> {
        // This process's own binary, which a worker started mid-build (a restage's) runs even if the file at its path was
        // replaced since the build began: the worker and the build always agree on the kernel and the format.
        Self::start_bin(std::path::Path::new("/proc/self/exe"))
    }

    pub fn start_with_trusted_store(store: &std::path::Path) -> Result<Self, String> {
        Self::start_bin_with_trust(std::path::Path::new("/proc/self/exe"), None, None, false, Some(store))
    }

    pub fn start_bin(exe: &std::path::Path) -> Result<Self, String> {
        let trust_log = create_trust_log_path()?;
        match Self::start_bin_with_trust(exe, None, Some(trust_log.clone()), true, None) {
            Ok(kernel) => Ok(kernel),
            Err(e) => {
                remove_trust_log(&trust_log);
                Err(e)
            }
        }
    }

    fn start_inheriting(inherit_pid: u32, trust_log: Option<&std::path::Path>) -> Result<Self, String> {
        Self::start_bin_with_trust(std::path::Path::new("/proc/self/exe"), Some(inherit_pid), trust_log.map(std::path::Path::to_path_buf), false, None)
    }

    fn start_with_trust_log(trust_log: Option<&std::path::Path>) -> Result<Self, String> {
        #[cfg(test)]
        let exe = std::env::current_exe()
            .ok()
            .and_then(|p| p.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file()))
            .unwrap_or_else(|| std::path::PathBuf::from("/proc/self/exe"));
        #[cfg(not(test))]
        let exe = std::path::PathBuf::from("/proc/self/exe");
        Self::start_bin_with_trust(&exe, None, trust_log.map(std::path::Path::to_path_buf), false, None)
    }

    #[cfg(test)]
    fn start_bin_no_instr(exe: &std::path::Path) -> Result<Self, String> {
        let trust_log = create_trust_log_path()?;
        match Self::start_bin_with_options(exe, None, Some(trust_log.clone()), true, None, true) {
            Ok(kernel) => Ok(kernel),
            Err(e) => {
                remove_trust_log(&trust_log);
                Err(e)
            }
        }
    }

    fn start_bin_with_trust(
        exe: &std::path::Path,
        inherit_pid: Option<u32>,
        trust_log: Option<std::path::PathBuf>,
        owns_trust_log: bool,
        trusted_store: Option<&std::path::Path>,
    ) -> Result<Self, String> {
        Self::start_bin_with_options(exe, inherit_pid, trust_log, owns_trust_log, trusted_store, !crate::instr::enabled())
    }

    fn start_bin_with_options(
        exe: &std::path::Path,
        inherit_pid: Option<u32>,
        trust_log: Option<std::path::PathBuf>,
        owns_trust_log: bool,
        trusted_store: Option<&std::path::Path>,
        no_instr: bool,
    ) -> Result<Self, String> {
        use std::os::unix::process::CommandExt;
        let mut command = Command::new(exe);
        command.arg0(std::fs::canonicalize(exe).map_err(|e| e.to_string())?).arg("kernel-worker").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(worker_stderr());
        if no_instr {
            command.env("LEAP_NO_INSTR", "1");
        }
        // Pass the parent PID via env instead of a `pre_exec` hook so `Command::spawn` uses `posix_spawn` (`vfork`)
        // without copying the caller's page tables; `serve()` arms `PR_SET_DUMPABLE=0` and `PR_SET_PDEATHSIG` on entry.
        command.env("LEAP_KERNEL_PARENT_PID", std::process::id().to_string());
        if let Some(pid) = inherit_pid {
            command.env("LEAP_KERNEL_INHERIT_PID", pid.to_string());
        } else {
            command.env_remove("LEAP_KERNEL_INHERIT_PID");
        }
        if let Some(path) = &trust_log {
            command.env("LEAP_KERNEL_TRUST_LOG", path);
        } else {
            command.env_remove("LEAP_KERNEL_TRUST_LOG");
        }
        if let Some(store) = trusted_store {
            command.env("LEAP_KERNEL_TRUSTED_STORE", store);
        } else {
            command.env_remove("LEAP_KERNEL_TRUSTED_STORE");
        }
        let mut child = command.spawn().map_err(|e| format!("start kernel worker: {e}"))?;
        let (input, output) = (child.stdin.take().expect("piped stdin"), child.stdout.take().expect("piped stdout"));
        let fd = std::os::fd::AsRawFd::as_raw_fd(&output);
        let mut kernel = Worker::ready(Some(child), Box::new(input), Box::new(output), fd)?;
        if let Self::Background(w) = &mut kernel {
            w.trust_log = trust_log;
            w.owns_trust_log = owns_trust_log;
        }
        Ok(kernel)
    }

    /// PID of the kernel worker process backing this connection, if any.
    pub fn worker_pid(&self) -> Option<u32> {
        match self {
            Self::Background(w) => Some(w.endpoint.pid),
            #[cfg(test)]
            Self::Local(_) => None,
        }
    }

    /// Path to the kernel-owned trust journal backing this worker lineage, if any.
    pub fn trust_log_path(&self) -> Option<&std::path::Path> {
        match self {
            Self::Background(w) => w.trust_log.as_deref(),
            #[cfg(test)]
            Self::Local(_) => None,
        }
    }

    /// Drain pending imports on the base worker and publish a fresh `LATEST_FROZEN` snapshot.
    pub fn publish_frozen(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                w.request(&Request::PublishFrozen);
                w.answer()?.map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// Open a fresh import-root session on the already-running kernel worker `pid`, avoiding spawning a new process.
    pub fn open_session_on(pid: u32) -> Result<Self, String> {
        use std::os::linux::net::SocketAddrExt;
        static ROOT_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = ROOT_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let sock_name = format!("leap-kernel-root-{}-{seq}", std::process::id());
        let addr = std::os::unix::net::SocketAddr::from_abstract_name(fork_socket(pid))
            .map_err(|e| e.to_string())?;
        let mut stream = std::os::unix::net::UnixStream::connect_addr(&addr)
            .map_err(|e| format!("connect to kernel control socket: {e}"))?;
        let name_bytes = sock_name.as_bytes();
        stream.write_all(&[CTRL_OPEN_ROOT]).map_err(|e| format!("kernel root write: {e}"))?;
        stream.write_all(&(name_bytes.len() as u32).to_le_bytes()).map_err(|e| format!("kernel root write: {e}"))?;
        stream.write_all(name_bytes).map_err(|e| format!("kernel root write: {e}"))?;
        stream.flush().map_err(|e| format!("kernel root flush: {e}"))?;
        let mut tag = [0u8; 1];
        stream.read_exact(&mut tag).map_err(|e| format!("kernel root read: {e}"))?;
        if tag[0] == 0 {
            let mut buf = [0u8; 16];
            stream.read_exact(&mut buf).map_err(|e| format!("kernel root read: {e}"))?;
            let _ = EndpointId::from_bytes(&buf)?;
            Self::connect(&sock_name)
        } else {
            let mut len_buf = [0u8; 4];
            stream.read_exact(&mut len_buf).map_err(|e| format!("kernel root err len: {e}"))?;
            let len = u32::from_le_bytes(len_buf) as usize;
            let mut err = vec![0u8; len];
            stream.read_exact(&mut err).map_err(|e| format!("kernel root err msg: {e}"))?;
            Err(String::from_utf8_lossy(&err).into_owned())
        }
    }

    /// Have this kernel's worker open a session for another process, which takes it with [`BuildKernel::connect`] at
    /// the abstract socket `name`: the session's endpoint. It forks outside a module, where the kernel holds no declaration its environment lacks (`Worker::absent` is
    /// empty): the session's client starts knowing none.
    pub fn fork(&mut self, name: &str, threads: usize) -> Result<EndpointId, String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                if !w.absent.is_empty() {
                    return Err(format!("{} declarations the selected environment does not have are still in the kernel", w.absent.len()));
                }
                w.request(&Request::Fork(name.to_owned(), threads.max(1)));
                EndpointId::from_bytes(&w.answer()??)
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Open a session for another process on this worker's latest frozen snapshot without draining pipelined
    /// `import_section_async` replies, thawed with `threads` checking threads. Returns the session's endpoint and
    /// the count of sections replayed since `load_bootstrap_image` that are already included in the frozen snapshot.
    pub fn fork_async(&mut self, name: &str, threads: usize) -> Result<(EndpointId, usize), String> {
        use std::os::linux::net::SocketAddrExt;
        let Self::Background(w) = self else { unreachable!("file builds use the kernel process") };
        w.drain_ready()?;
        let addr = std::os::unix::net::SocketAddr::from_abstract_name(fork_socket(w.endpoint.pid))
            .map_err(|e| e.to_string())?;
        let mut stream = std::os::unix::net::UnixStream::connect_addr(&addr)
            .map_err(|e| format!("connect to kernel fork socket: {e}"))?;
        let name_bytes = name.as_bytes();
        let threads = (threads.max(1).min(u32::MAX as usize)) as u32;
        stream.write_all(&[CTRL_FORK_FROZEN]).map_err(|e| format!("kernel fork write: {e}"))?;
        stream.write_all(&(name_bytes.len() as u32).to_le_bytes()).map_err(|e| format!("kernel fork write: {e}"))?;
        stream.write_all(name_bytes).map_err(|e| format!("kernel fork write: {e}"))?;
        stream.write_all(&threads.to_le_bytes()).map_err(|e| format!("kernel fork write: {e}"))?;
        stream.flush().map_err(|e| format!("kernel fork flush: {e}"))?;
        let mut tag = [0u8; 1];
        stream.read_exact(&mut tag).map_err(|e| format!("kernel fork read: {e}"))?;
        if tag[0] == 0 {
            let mut buf = [0u8; 24];
            stream.read_exact(&mut buf).map_err(|e| format!("kernel fork read: {e}"))?;
            let id = EndpointId::from_bytes(&buf[..16])?;
            let frozen_count = u64::from_le_bytes(buf[16..24].try_into().unwrap()) as usize;
            Ok((id, frozen_count))
        } else {
            let mut len_buf = [0u8; 4];
            stream.read_exact(&mut len_buf).map_err(|e| format!("kernel fork err len: {e}"))?;
            let len = u32::from_le_bytes(len_buf) as usize;
            let mut err = vec![0u8; len];
            stream.read_exact(&mut err).map_err(|e| format!("kernel fork err msg: {e}"))?;
            Err(String::from_utf8_lossy(&err).into_owned())
        }
    }

    /// Drain any already-completed pipelined `import_section_async` replies without blocking.
    pub fn drain_ready(&mut self) -> Result<(), String> {
        let Self::Background(w) = self else { return Ok(()) };
        w.drain_ready()
    }

    /// Whether any retired kernel worker from an earlier restage is still alive.
    pub fn has_retired_alive(&mut self) -> bool {
        let Self::Background(w) = self else { return false };
        w.retired.retain_mut(|child| matches!(child.try_wait(), Ok(None)));
        !w.retired.is_empty()
    }

    /// The kernel session another process opened for this one at the abstract socket `name` ([`BuildKernel::fork`]).
    pub fn connect(name: &str) -> Result<Self, String> {
        use std::os::linux::net::SocketAddrExt;
        let addr = std::os::unix::net::SocketAddr::from_abstract_name(name).map_err(|e| e.to_string())?;
        let stream = std::os::unix::net::UnixStream::connect_addr(&addr).map_err(|e| format!("connect to kernel worker {name}: {e}"))?;
        let reader = stream.try_clone().map_err(|e| e.to_string())?;
        let fd = std::os::fd::AsRawFd::as_raw_fd(&reader);
        Worker::ready(None, Box::new(stream), Box::new(reader), fd)
    }

    /// Connect to a forked kernel session `name`, replay `extra_imports`, enter `native`, and submit
    /// `CheckStrict(packet)` asynchronously so checking runs in parallel inside `kernel-worker` while the
    /// zygote polls `RepackSession::fd()` without spawning persistent threads.
    pub fn start_repack_session(
        name: &str,
        extra_imports: &[(NativeModule, SectionAt, bool)],
        native: NativeModule,
        packet: Option<Vec<u8>>,
        provenance: Provenance,
    ) -> Result<RepackSession, String> {
        let Self::Background(mut worker) = Self::connect(name)? else {
            unreachable!("BuildKernel::connect always returns Background");
        };
        for (imp_mod, imp_at, from_cache) in extra_imports {
            let imp_at = crate::build::partial::kernel_section(imp_at);
            let req = if *from_cache {
                Request::ImportCachedSection(imp_mod.clone(), imp_at)
            } else {
                Request::ImportSection(imp_mod.clone(), imp_at)
            };
            worker.request(&req);
            worker.pending_imports += 1;
            if worker.pending_imports >= 16 {
                worker.pending_imports -= 1;
                worker.answer()??;
            }
        }
        worker.finish_pending()?;
        worker.request(&Request::BeginModule(native));
        worker.answer()??;
        let has_check = if let Some(bytes) = packet {
            worker.request(&Request::CheckStrict(bytes, Limits::NONE.check_limit()));
            true
        } else {
            false
        };
        Ok(RepackSession { worker, provenance, has_check })
    }

    pub fn check(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)?;
                w.finish()
            }
            #[cfg(test)]
            Self::Local(k) => k.check(st, cs),
        }
    }

    /// Check a stand-in module's declarations atomically under `limits`: every declaration must be accepted by the
    /// kernel (no `addAsAxiom` fallback, no omitted declarations, no per-unit recovery after failure). Explicit zero
    /// limits remain unlimited, matching Lean's kernel semantics. On refusal the kernel checkpoint is rolled back
    /// and a typed [`StandInCheckError`] is returned.
    pub fn check_stand_in(&mut self, st: &Store, env: &Env, cs: &[&Const], limits: &Limits) -> Result<(), StandInCheckError> {
        match self {
            Self::Background(w) => {
                w.finish().map_err(|message| {
                    let report = w.report.take();
                    let kind = report_kind(report.as_ref(), &message);
                    StandInCheckError { kind, message, report }
                })?;
                if !w.kept.in_module() {
                    return Err(StandInCheckError {
                        kind: "kernel",
                        message: "refusing stand-in check outside an active module".into(),
                        report: None,
                    });
                }
                if !w.refused.is_empty()
                    || !w.refused_before.is_empty()
                    || !w.absent.is_empty()
                    || !w.kept.unresolved.is_empty()
                    || !w.kept.preliminary_only.is_empty()
                    || !w.kept.fallbacks.is_empty()
                    || !w.kept.held.is_empty()
                    || !w.kept.parked.is_empty()
                {
                    return Err(StandInCheckError {
                        kind: "kernel",
                        message: format!(
                            "refusing stand-in check with stale kernel state (refused={}, refused_before={}, absent={}, unresolved={}, preliminary_only={}, fallbacks={}, held={}, parked={})",
                            w.refused.len(),
                            w.refused_before.len(),
                            w.absent.len(),
                            w.kept.unresolved.len(),
                            w.kept.preliminary_only.len(),
                            w.kept.fallbacks.len(),
                            w.kept.held.len(),
                            w.kept.parked.len(),
                        ),
                        report: None,
                    });
                }
                if (limits.cancelled)() {
                    let report = Some(super::report::Report::without_terms(super::report::Exception::Interrupted));
                    return Err(StandInCheckError { kind: "interrupted", message: "interrupted".into(), report });
                }
                if cs.is_empty() {
                    return Ok(());
                }
                let branch = w.branch.clone();
                let env = Declarations::branch(env, branch.as_ref(), w.own_from);
                // Every newly added stand-in declaration is strictly checked in this fresh module scope,
                // never skipped via prior `Kept` keys or unresolved names.
                let (packet, written) = Writer::transport_ordered_in(st, env.env, cs);
                w.report = None;
                w.request(&Request::CheckStrict(packet, limits.check_limit()));
                match w.done_unless(limits.cancelled) {
                    Ok(_) => {
                        w.kept.add_layer(st, env, &written);
                        Ok(())
                    }
                    Err(message) => {
                        let report = w.report.take();
                        let kind = report_kind(report.as_ref(), &message);
                        Err(StandInCheckError { kind, message, report })
                    }
                }
            }
            #[cfg(test)]
            Self::Local(k) => {
                static UNCANCELLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
                let cp = ModuleCheckpoint::new(k).map_err(|message| StandInCheckError { kind: "kernel", message, report: None })?;
                let res = leap_kernel::limits::with_limits(limits.heartbeats, limits.max_rec_depth, &UNCANCELLED, || k.check_finished(st, cs));
                match res {
                    Ok(()) => {
                        k.input.commit_checkpoint(&cp.input).map_err(|e| StandInCheckError { kind: "kernel", message: e.to_string(), report: None })?;
                        Ok(())
                    }
                    Err(message) => {
                        let report = k.take_report();
                        let _ = k.input.rollback(cp.input);
                        k.to.rollback(cp.memo);
                        let kind = report_kind(report.as_ref(), &message);
                        Err(StandInCheckError { kind, message, report })
                    }
                }
            }
        }
    }

    /// Persist closed expressions of `c` into the lasting segment (matching `Meta::add_const`) so
    /// checked identity survives ephemeral `Store` rewinds. Returns `None` if any term is open or
    /// the persistent segment is full, in which case publication conservatively retracts and re-checks.
    fn persist_const(st: &mut Store, c: &Const) -> Option<Const> {
        let persist_expr = |st: &mut Store, e: Expr| -> Option<Expr> {
            if st.ex.has_fvar(e) || st.ex.has_any_mvar(e) {
                return None;
            }
            st.persist(e)
        };
        let ty = persist_expr(st, c.ty)?;
        let kind = match c.kind.clone() {
            Kind::Def { value, hints, all, partial } => {
                Kind::Def { value: persist_expr(st, value)?, hints, all, partial }
            }
            Kind::Thm { value, all } => {
                let value = match value.get_ready() {
                    Some(e) => crate::env::LazyExpr::from(persist_expr(st, e)?),
                    None => value,
                };
                Kind::Thm { value, all }
            }
            Kind::Opaque { value, all } => {
                Kind::Opaque { value: persist_expr(st, value)?, all }
            }
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let mut persisted_rules = Vec::with_capacity(rules.len());
                for r in rules {
                    persisted_rules.push(crate::env::RecRule {
                        rhs: persist_expr(st, r.rhs)?,
                        ..r
                    });
                }
                Kind::Rec { all, nparams, nindices, nmotives, nminors, rules: persisted_rules, k }
            }
            other => other,
        };
        Some(Const { ty, kind, ..c.clone() })
    }

    /// Lean's synchronous `addDecl` check of a batch before the elaborator publishes it: the kernel checks it once,
    /// with the pending declarations it depends on, and keeps it installed as a layer, which `retract` takes back
    /// until the module ends, for an environment restored to before the batch (Lean code may retry with other
    /// declarations of the same names). A refused batch leaves nothing installed.
    pub fn check_tentative(&mut self, st: &mut Store, env: &Env, pending: &[&Const], candidates: &[&Const], mutual: bool, limits: &Limits) -> Result<(), String> {
        self.check_tentative_with(st, env, pending, candidates, mutual, limits, false)
    }

    /// Check a closed, safe, standalone `decide +kernel` auxiliary theorem and keep it in an owned pending
    /// tentative layer until identical publication consumes it or an intervening operation/scope exit retracts it.
    pub fn check_pending_decide(&mut self, st: &mut Store, env: &Env, pending: &[&Const], candidate: &Const, limits: &Limits) -> Result<(), String> {
        self.check_tentative_with(st, env, pending, &[candidate], false, limits, true)
    }

    fn check_tentative_with(
        &mut self, st: &mut Store, env: &Env, pending: &[&Const], candidates: &[&Const],
        mutual: bool, limits: &Limits, pending_decide: bool,
    ) -> Result<(), String> {
        let mutual = mutual.then_some(candidates.len());
        match self {
            Self::Background(w) => {
                w.finish()?;
                if (limits.cancelled)() {
                    w.report = Some(super::report::Report::without_terms(super::report::Exception::Interrupted));
                    return Err("interrupted".into());
                }
                if pending_decide {
                    // Retract any earlier pending decide entry of the same name before retrying it.
                    let clash: Vec<Name> = candidates.iter().map(|c| c.name)
                        .filter(|n| w.kept.unresolved.iter().any(|u| u.kind == TentativeKind::Decide && u.name == *n))
                        .collect();
                    if !clash.is_empty() {
                        let retracted = w.retract(env, &clash);
                        w.kept.parked.extend(retracted);
                    }
                } else {
                    // A non-decide tentative batch may reference or alias an unpublished decide lemma.
                    w.retract_pending_decide(env);
                }
                let prev_unresolved = {
                    let branch = w.branch.clone();
                    let env_view = Declarations::branch(env, branch.as_ref(), w.own_from);
                    w.resolve(st, env_view);
                    if !w.absent.is_empty() {
                        let with_parked = w.kept.with_parked(st, env_view, pending);
                        let all: Vec<&Const> = with_parked.iter().copied().chain(candidates.iter().copied()).collect();
                        w.settle_absent(st, env, &all, &[]);
                    }
                    let pending = w.kept.with_parked(st, env_view, pending);
                    let forms = w.kernel_forms(st, env_view, &pending);
                    let pending: Vec<&Const> = pending.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
                    let prefix = w.kept.unchecked(st, &pending, env_view);
                    let prev_unresolved = w.kept.unresolved.len();
                    if pending_decide {
                        // Install any unchecked live prefix in its own ordinary tentative layer first, so
                        // the pending `decide +kernel` lemma sits in a single-declaration layer above it.
                        // Retracting the pending lemma then pops only that layer without parking the prefix.
                        if !prefix.is_empty() {
                            let (packet, budget) = w.budgeted_packet(st, env_view, &prefix, &[], &[], limits);
                            w.request(&Request::Tentative(packet, None, budget));
                            w.done_unless(limits.cancelled)?;
                            w.kept.remove_replayed(env_view, &pending);
                            w.kept.add_layer(st, env_view, &prefix);
                        }
                        let (packet, budget) = w.budgeted_packet(st, env_view, candidates, &[], candidates, limits);
                        w.request(&Request::Tentative(packet, None, budget));
                        w.done_unless(limits.cancelled)?;
                        w.kept.add_layer_marked(st, env_view, candidates, 0);
                    } else {
                        let mut batch = prefix;
                        batch.extend_from_slice(candidates);
                        if batch.is_empty() {
                            return Ok(());
                        }
                        let (packet, budget) = w.budgeted_packet(st, env_view, &batch, &[], candidates, limits);
                        w.request(&Request::Tentative(packet, mutual, budget));
                        w.done_unless(limits.cancelled)?;
                        w.kept.remove_replayed(env_view, &pending);
                        w.kept.add_layer_marked(st, env_view, &batch, batch.len());
                    }
                    prev_unresolved
                };
                for u in &mut w.kept.unresolved[prev_unresolved..] {
                    u.constant = u.constant.as_ref().and_then(|c| Self::persist_const(st, c));
                }
                Ok(())
            }
            #[cfg(test)]
            Self::Local(k) => {
                let mut batch = pending.to_vec();
                batch.extend_from_slice(candidates);
                static UNCANCELLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
                leap_kernel::limits::with_limits(limits.heartbeats, limits.max_rec_depth, &UNCANCELLED, || validate(k, st, &batch, mutual))
            }
        }
    }

    /// Check staged declarations within a temporary kernel branch. A predecessor awaiting asynchronous
    /// checking contributes the same kernel form it would publish on success or recovery.
    pub(crate) fn probe_declarations(
        &mut self, st: &mut Store, env: &Env, pending: &[&Const], staged: &[(Const, CheckLimit)],
        candidates: &[&Const], mutual: bool, limits: &Limits,
    ) -> Result<Vec<Refusal>, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                // Retract any unconsumed pending decide layer so a dependent staged prefix never submits a duplicate name.
                w.retract_pending_decide(env);
                if !w.absent.is_empty() {
                    let all = pending.iter().copied().chain(staged.iter().map(|(c, _)| c)).chain(candidates.iter().copied());
                    w.settle_absent(st, env, &all.collect::<Vec<_>>(), &[]);
                }
                if (limits.cancelled)() {
                    w.report = Some(super::report::Report::without_terms(super::report::Exception::Interrupted));
                    return Err("interrupted".into());
                }
                let branch = w.branch.clone();
                let env = Declarations::branch(env, branch.as_ref(), w.own_from);
                w.resolve(st, env);
                let pending = w.kept.with_parked(st, env, pending);
                let forms = w.kernel_forms(st, env, &pending);
                let pending: Vec<_> = pending.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
                let mut batch = w.kept.unchecked(st, &pending, env);
                batch.extend(staged.iter().map(|(c, _)| c));
                batch.extend_from_slice(candidates);
                let (packet, budget) = w.budgeted_packet(st, env, &batch, staged, candidates, limits);
                w.request(&Request::Probe(packet, budget, mutual));
                let bytes = w.done_unless(limits.cancelled)?;
                if bytes.is_empty() { return Ok(Vec::new()) }
                Ok(bincode::deserialize(&bytes).unwrap_or_else(|e| panic!("{}", w.retire(format!("kernel probe refusals: {e}")))))
            }
            #[cfg(test)]
            Self::Local(k) => {
                let mut batch = pending.to_vec();
                batch.extend(staged.iter().map(|(c, _)| c));
                let mut prefix = vec![CheckLimit::default(); pending.len()];
                prefix.extend(staged.iter().map(|(_, limit)| *limit));
                batch.extend_from_slice(candidates);
                let budget = Budget { prefix, candidates: limits.check_limit() };
                probe_declarations(k, st, &batch, budget, mutual)
            }
        }
    }

    /// Take back the first layer holding any of `names`, and every later one. The caller can park the
    /// retracted installations for a request in a branch that sees them.
    pub(crate) fn retract(&mut self, env: &Env, names: &[Name]) -> Vec<Installation> {
        match self {
            Self::Background(w) => w.retract(env, names),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// Select the next request's native installations, parking layers the new branch no longer sees.
    pub fn select_branch(&mut self, st: &Store, env: &Env, branch: Option<&crate::meta::BranchView>) {
        if let Self::Background(w) = self {
            w.select_branch(st, env, branch);
        }
    }

    /// A theorem reserves its slot before the proof adds its auxiliaries.
    /// The kernel consumes them in the order of the completed declaration.
    pub(crate) fn order_proof(&mut self, env: &Env, signature: usize, constants: &[Const]) {
        match self {
            Self::Background(w) => w.kept.order_proof(env, signature, constants),
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// Bind a checked declaration to the installation its publisher just added, only when the published
    /// constant matches the checked constant. On mismatch, retract the stale tentative layer so the published
    /// constant is checked normally.
    pub(crate) fn published(&mut self, st: &Store, env: &Env, index: usize) {
        if let Self::Background(w) = self {
            let name = env.name_at(index);
            if let Some(candidate) = w.kept.unresolved.iter().position(|u| u.name == name) {
                if w.kept.unresolved[candidate].constant.as_ref().is_some_and(|checked| same(st, env.at(st, index), checked)) {
                    let entry = w.kept.unresolved.swap_remove(candidate);
                    w.kept.bind(entry, Confirmed::At(index), &mut w.refused);
                    w.revision = Some(env.revision());
                } else {
                    let retracted = w.retract(env, &[name]);
                    w.kept.parked.extend(retracted);
                }
            }
        }
    }

    /// Bind a checked recovery axiom to a refused preliminary installation that the publisher just added:
    /// records `replacement` as the kernel's held form for `index` and confirms `Confirmed::Held(index)`
    /// when the unchecked tentative layer matches `replacement` (or retracts it on mismatch).
    pub(crate) fn published_held(&mut self, st: &Store, env: &Env, index: usize, replacement: Const) {
        if let Self::Background(w) = self {
            let name = env.name_at(index);
            w.kept.held.insert(index, replacement);
            if let Some(candidate) = w.kept.unresolved.iter().position(|u| u.name == name) {
                let held = &w.kept.held[&index];
                if w.kept.unresolved[candidate].constant.as_ref().is_some_and(|checked| same(st, held, checked)) {
                    let entry = w.kept.unresolved.swap_remove(candidate);
                    w.kept.bind(entry, Confirmed::Held(index), &mut w.refused);
                    w.revision = Some(env.revision());
                } else {
                    let retracted = w.retract(env, &[name]);
                    w.kept.parked.extend(retracted);
                }
            }
        }
    }

    /// Retract owned pending `decide +kernel` layers whose names are in `names`, without aliasing parent layers.
    /// Note: retracting a layer also retracts every layer stacked after it and parks their confirmed installations;
    /// pending `decide +kernel` lemmas live in their own layer above any checked prefix, and every kernel operation
    /// (`submit`, `query`, `inductive`, `probe_declarations`, `check_tentative`) replays parked installations.
    pub(crate) fn retract_pending_decide(&mut self, env: &Env, names: &[Name]) {
        if let Self::Background(w) = self {
            let owned: Vec<Name> = w.kept.unresolved.iter()
                .filter(|u| u.kind == TentativeKind::Decide && names.contains(&u.name))
                .map(|u| u.name)
                .collect();
            if !owned.is_empty() {
                let retracted = w.retract(env, &owned);
                w.kept.parked.extend(retracted);
            }
        }
    }

    /// Retract all unconsumed owned pending `decide +kernel` layers.
    pub(crate) fn retract_all_pending_decide(&mut self, env: &Env) {
        if let Self::Background(w) = self {
            w.retract_pending_decide(env);
        }
    }

    pub(crate) fn park(&mut self, installations: impl IntoIterator<Item = Installation>) {
        if let Self::Background(w) = self {
            w.kept.parked.extend(installations);
        }
    }

    pub fn has_parked(&self) -> bool {
        match self {
            Self::Background(w) => !w.kept.parked.is_empty(),
            #[cfg(test)]
            Self::Local(_) => false,
        }
    }

    pub fn discard_parked(&mut self, names: &[Name]) {
        if let Self::Background(w) = self {
            w.kept.parked.retain(|installation| !names.contains(&installation.name));
        }
    }

    /// The module ends with constants `own`. Checks of any others, such as realizations every kept environment left,
    /// are taken back. The module's submission checks again what was layered above them.
    pub(crate) fn keep_module(&mut self, env: &Env, own: &FxHashSet<Name>) {
        if let Self::Background(w) = self {
            w.keep_module(env, own);
        }
    }

    /// A declaration the elaborator refuses before the kernel sees it, as the kernel refuses one it checks after its
    /// command (`addDeclCore`'s checking task): its error `message`, and `fallback` with the constant the kernel takes
    /// instead (`replacement`; none when the declaration's own constant, an axiom at its type, is the replacement).
    pub fn refuse(&mut self, n: Name, message: String, fallback: Fallback, replacement: Option<Const>) {
        match self {
            Self::Background(w) => { w.refused_before.insert(n, (message, fallback, replacement)); }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// The preliminary installation has no checked declaration, even on replay.
    pub fn omit(&mut self, env: &Env, n: Name) {
        match self {
            Self::Background(w) => {
                let i = env.index_of(n).expect("an installed constant");
                w.kept.preliminary_only.insert(i);
            }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// All declarations submitted through this command, including checks issued during
    /// the command by Lean code. Finishing an earlier position leaves later checks in flight.
    pub(crate) fn submitted(&self) -> CheckId {
        match self {
            Self::Background(w) => CheckId(w.submitted),
            #[cfg(test)]
            Self::Local(_) => CheckId::default(),
        }
    }

    pub(crate) fn completed(&self, through: CheckId) -> bool {
        match self {
            Self::Background(w) => w.completed(through),
            #[cfg(test)]
            Self::Local(_) => true,
        }
    }

    pub(crate) fn finish_through(&mut self, through: CheckId) -> Result<(), String> {
        match self {
            Self::Background(w) => w.checks_through(through, true).map(|_| ()).map_err(|error| {
                if w.lost.is_some() { panic!("{error}"); }
                error
            }),
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// A host failure invalidates the document even if the command caught its error.
    pub(crate) fn internal_failure(&self) -> Option<&str> {
        match self {
            Self::Background(w) => w.internal_failure(),
            #[cfg(test)]
            Self::Local(_) => None,
        }
    }

    /// Whether a submitted batch still awaits the kernel's reply.
    pub fn has_pending_batch(&self) -> bool {
        match self {
            Self::Background(w) => !w.pending.is_empty(),
            #[cfg(test)]
            Self::Local(_) => false,
        }
    }

    pub fn preliminary_only(&self, index: usize) -> bool {
        match self {
            Self::Background(w) => w.kept.preliminary_only.contains(&index),
            #[cfg(test)]
            Self::Local(_) => false,
        }
    }

    /// The kernel holds `replacement` (`addAsAxiom`'s axiom) for the constant of name `n` that `env` has, a
    /// declaration the kernel refused that the elaborator keeps as Lean's preliminary constant: that installation is
    /// `replacement` wherever the kernel checks it again.
    pub fn hold(&mut self, env: &Env, n: Name, replacement: Const) {
        match self {
            Self::Background(w) => {
                let i = env.index_of(n).expect("an installed constant");
                w.kept.held.insert(i, replacement);
                if w.kept.confirmed.contains(&Confirmed::At(i)) {
                    w.kept.confirm_in_layer(n, Confirmed::Held(i));
                }
            }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    /// Queue completed declarations while elaboration continues. `finish` is required before accepting the module.
    pub fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.submit(st, env, cs)
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// A proof can be queried repeatedly in the same branch. Retraction
    /// removes the tentative entry together with the whole proof batch.
    pub(crate) fn proof_staged(&self, env: &Env, name: Name, index: usize) -> bool {
        let Self::Background(w) = self else { return false };
        if !w.pending.is_empty() || !w.absent.is_empty() || !w.kept.parked.is_empty() { return false; }
        let view = Declarations::branch(env, w.branch.as_ref(), w.own_from);
        let mut found = false;
        for u in &w.kept.unresolved {
            // Let submit settle a changed installation or a pending decide
            // layer before relying on any check above it.
            if u.kind == TentativeKind::Decide || u.checked_at != view.index_of(u.name) { return false; }
            found |= u.kind == TentativeKind::Proof && u.name == name && u.checked_at == Some(index);
        }
        found
    }

    /// A synchronous request can demand a preceding proof while a later
    /// header still owns the live elaborator. Its signature is installed.
    /// Its auxiliaries are checked in that same ordered batch and bind to
    /// their installations when the driver publishes their command.
    pub(crate) fn submit_proof(
        &mut self, st: &mut Store, env: &Env, header: &[&Const], realized: &[Const], staged: &[(Const, CheckLimit)],
    ) -> Result<(), String> {
        let w = match self {
            Self::Background(w) => w,
            #[cfg(test)]
            Self::Local(_) => unreachable!("command readers use the kernel process"),
        };
        let cs: Vec<_> = realized.iter().chain(staged.iter().map(|(c, _)| c)).collect();
        w.finish()?;
        w.settle_absent(st, env, &cs, &[]);
        w.submit(st, env, header)?;
        w.finish()?;
        let branch = w.branch.clone();
        let view = Declarations::branch(env, branch.as_ref(), w.own_from);
        // Keep the entire check tentative until publication. In particular
        // a rollback must not park a theorem for replay without its helpers.
        let mut cs = w.kept.unchecked(st, &cs, view);
        let is_realization = |c: &Const| realized.iter().any(|r| std::ptr::eq(r, c));
        cs.retain(|&c| !w.kept.unresolved.iter().any(|u| {
            u.name == c.name && u.constant.as_ref().is_some_and(|checked| {
                // Publication adopts the first installation of a common
                // realization. Its type may differ in binder names.
                if u.kind == TentativeKind::Realization && is_realization(c) {
                    crate::meta::alpha_eq(st, checked.ty, c.ty, &mut Default::default())
                } else {
                    same(st, checked, c)
                }
            })
        }));
        if cs.is_empty() { return Ok(()); }
        for &c in &cs {
            if matches!(w.kept.key(st, view, c), Some(Confirmed::Named(_)) | None) {
                w.kept.unresolved.push(Unresolved {
                    name: c.name, checked_at: view.index_of(c.name),
                    constant: Self::persist_const(st, c),
                    kind: if is_realization(c) { TentativeKind::Realization } else { TentativeKind::Proof },
                    refusal: None,
                });
            }
        }
        w.submit_checks(st, view, &cs, Vec::new(), Some(staged));
        w.finish()?;
        Ok(())
    }

    pub fn limit_pending(&mut self, index: usize, heartbeats: u64, max_rec_depth: u32) {
        match self {
            Self::Background(w) => { w.limits.insert(index, CheckLimit { heartbeats, max_rec_depth }); }
            #[cfg(test)]
            Self::Local(_) => {}
        }
    }

    pub fn finish(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => w.finish(),
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// Incorporate any completed checks. Return true when the entire prefix is ready.
    pub(crate) fn poll_checks(&mut self) -> Result<bool, String> {
        match self {
            Self::Background(w) => w.checks_through(CheckId(w.submitted), false).map_err(|error| {
                if w.lost.is_some() { panic!("{error}"); }
                error
            }),
            #[cfg(test)]
            Self::Local(_) => Ok(true),
        }
    }

    /// The declarations the kernel refused in the batches checked so far, with their replacements, once.
    pub fn take_refusals(&mut self) -> Vec<Refusal> {
        match self {
            Self::Background(w) => std::mem::take(&mut w.refused),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// The refusals of the declarations named `names` among those taken so far, once; the others stay for
    /// `take_refusals`. With `finish` first, those of everything the caller submitted (a command Lean code runs).
    pub fn take_refusals_of(&mut self, st: &Store, names: &[Name]) -> Vec<Refusal> {
        match self {
            Self::Background(w) => take_named(&mut w.refused, &names.iter().map(|&n| name(st, n)).collect::<Vec<_>>()),
            #[cfg(test)]
            Self::Local(_) => Vec::new(),
        }
    }

    /// The checked environment's replacement for a declaration, including when it has no replacement.
    /// The absence of an outer result leaves the ordinary declaration visible.
    pub fn checked_replacement(&mut self, st: &mut Store, env: &Env, n: Name) -> Result<Option<Option<Const>>, String> {
        let Self::Background(w) = self else { return Ok(None) };
        w.finish()?;
        let branch = w.branch.clone();
        let env = Declarations::branch(env, branch.as_ref(), w.own_from);
        w.resolve(st, env);
        if let Some((c, fallback)) = w.kept.tentative_rejections().find(|(c, _)| c.name == n) {
            return Ok(Some(fallback.replacement(st, c)));
        }
        let Some(i) = env.index_of(n) else { return Ok(None) };
        Ok(w.kept.checked_replacement(st, env.env, i))
    }

    /// The checked axioms that differ from the elaborator's preliminary declarations
    /// in the selected branch. The query has already finished the pending checks.
    pub(super) fn checked_axioms(&mut self, st: &mut Store, env: &Env) -> Vec<Const> {
        let w = match self {
            Self::Background(w) => w,
            #[cfg(test)]
            Self::Local(_) => return Vec::new(),
        };
        if w.kept.held.is_empty() && w.kept.fallbacks.is_empty() && w.kept.unresolved.is_empty() {
            return Vec::new();
        }
        let branch = w.branch.clone();
        let view = Declarations::branch(env, branch.as_ref(), w.own_from);
        w.resolve(st, view);
        let held = w.kept.held.keys().filter(|&i| !w.kept.fallbacks.contains_key(i));
        let mut axioms: Vec<_> = held.chain(w.kept.fallbacks.keys()).copied()
            .filter(|&i| view.index_of(env.name_at(i)) == Some(i))
            .filter_map(|i| w.kept.checked_replacement(st, env, i).flatten())
            .collect();
        axioms.extend(w.kept.tentative_rejections().filter_map(|(c, fallback)| fallback.replacement(st, c)));
        axioms
    }

    /// Lean's `Kernel.whnf`, `Kernel.isDefEq` or `Kernel.check` (`Kernel::query`): the auxiliary declarations `aux` in a transaction
    /// rolled back after, then the `queries` closed over `nlocals` leading local binders.
    pub fn query(&mut self, st: &mut Store, env: &Env, params: &[Name], aux: &[Const], queries: &[Expr], nlocals: usize, op: super::Op) -> Result<super::Answer, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.clear_pending_decide_and_replay(st, env)?;
                w.settle_absent(st, env, &aux.iter().collect::<Vec<_>>(), queries);
                // The packet keeps one constant per name: each query has a name of its own, which no constant has.
                let prefix = st.names.of("_leap_kernel_query");
                let qs: Vec<Const> = queries.iter().enumerate().map(|(i, &value)| Const {
                    name: st.names.num(prefix, i as u64), lparams: params.to_vec(), ty: value, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false,
                }).collect();
                let mut cs: Vec<&Const> = aux.iter().collect();
                cs.extend(qs.iter());
                w.request(&Request::KernelQuery(Writer::transport(st, &cs), nlocals as u32, op));
                let bytes = w.done()?;
                Ok(match op {
                    super::Op::Whnf => {
                        let old = std::mem::replace(st, Store::empty());
                        let (new, out) = crate::ingest::read_module(old, &bytes);
                        *st = new;
                        super::Answer::Whnf(out[0].ready_value().expect("the reduct's definition"))
                    }
                    super::Op::IsDefEq => super::Answer::IsDefEq(bytes == [1]),
                    super::Op::Check => super::Answer::Checked,
                })
            }
            #[cfg(test)]
            Self::Local(k) => k.query(st, params, aux, queries, nlocals, op),
        }
    }

    /// The structured exception of the last declaration the kernel refused, once.
    pub fn take_report(&mut self) -> Option<super::report::Report> {
        match self {
            Self::Background(w) => w.report.take(),
            #[cfg(test)]
            Self::Local(k) => k.take_report(),
        }
    }

    /// Name the build's module `index` `name` for the kernel's sections: once, before its first section.
    pub fn register_module(&mut self, index: u32, name: &str) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                w.request(&Request::RegisterModule { index, name: name.into() });
                w.answer()??;
                w.registered.push((index, name.into()));
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Name a batch of build modules `(index, name)` in a single IPC round-trip.
    pub fn register_modules(&mut self, modules: &[(u32, String)]) -> Result<(), String> {
        if modules.is_empty() { return Ok(()); }
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                w.request(&Request::RegisterModules(modules.to_vec()));
                w.answer()??;
                w.registered.extend(modules.iter().cloned());
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Register unexposed non-partial definitions `(module_index, display_names)` outside any module.
    pub(crate) fn register_unexposed_defs(&mut self, entries: &[(u32, HiddenNames)]) -> Result<(), String> {
        if entries.is_empty() { return Ok(()); }
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                w.request(&Request::RegisterUnexposedDefs(entries.to_vec()));
                w.answer()??;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Install `module` from its kernel section `section`, without checking it again, waiting for the worker reply
    /// before returning so any trust-state update (`committed`) is visible before the caller publishes or exits.
    pub fn import_section(&mut self, module: NativeModule, section: SectionAt) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                let section = crate::build::partial::kernel_section(&section);
                let (index, hash, len) = (module.index, section.hash, section.len);
                w.request(&Request::ImportSection(module, section));
                w.answer()??;
                w.installed.push((index, hash));
                w.replayed += len;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Pipelined [`Self::import_section`] for the build zygote: sends `Request::ImportSection` immediately so
    /// the kernel worker replays the section in parallel with the zygote's metadata/parser restore work,
    /// draining pending replies before any barrier (`finish`, `flush_imports`, `fork`, `restage`, `write_image`).
    pub fn import_section_async(&mut self, module: NativeModule, section: SectionAt) -> Result<(), String> {
        const MAX_IN_FLIGHT_IMPORTS: usize = 256;
        match self {
            Self::Background(w) => {
                w.settle_before_pipelined()?;
                w.drain_ready()?;
                if w.pending_imports >= MAX_IN_FLIGHT_IMPORTS {
                    w.drain_one_import()?;
                }
                let section = crate::build::partial::kernel_section(&section);
                let (index, hash, len) = (module.index, section.hash, section.len);
                w.request(&Request::ImportSection(module, section));
                w.pending_imports += 1;
                w.installed.push((index, hash));
                w.replayed += len;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Install `module` from a pre-existing artifact in the user cache store (`~/.cache/leap/artifacts`), waiting for
    /// the worker reply so `trust.committed` (and any restage successor forwarding) completes before returning.
    pub fn import_cached_section(&mut self, module: NativeModule, section: SectionAt) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                let section = crate::build::partial::kernel_section(&section);
                let (index, hash, len) = (module.index, section.hash, section.len);
                w.request(&Request::ImportCachedSection(module, section));
                w.answer()??;
                w.installed.push((index, hash));
                w.replayed += len;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Pipelined [`Self::import_cached_section`] for the build zygote.
    pub fn import_cached_section_async(&mut self, module: NativeModule, section: SectionAt) -> Result<(), String> {
        const MAX_IN_FLIGHT_IMPORTS: usize = 16;
        match self {
            Self::Background(w) => {
                w.settle_before_pipelined()?;
                if w.pending_imports >= MAX_IN_FLIGHT_IMPORTS {
                    w.drain_one_import()?;
                }
                let section = crate::build::partial::kernel_section(&section);
                let (index, hash, len) = (module.index, section.hash, section.len);
                w.request(&Request::ImportCachedSection(module, section));
                w.pending_imports += 1;
                w.installed.push((index, hash));
                w.replayed += len;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Wait for all pipelined `import_*_async` replies and return the first failure, if any.
    pub fn flush_imports(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => w.drain_imports(),
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// Drain already-ready replies for pipelined imports / `begin_module_async` without blocking.
    /// Returns `Ok(true)` once every queued import/begin request has been acknowledged.
    pub fn try_flush_imports(&mut self) -> Result<bool, String> {
        match self {
            Self::Background(w) => {
                w.drain_ready()?;
                Ok(w.pending_imports == 0)
            }
            #[cfg(test)]
            Self::Local(_) => Ok(true),
        }
    }

    /// Register pre-existing checkpoint section digests before elaboration begins.
    pub fn allow_preexisting(&mut self, sections: Vec<(u32, crate::artifact::Hash)>) -> Result<(), String> {
        if sections.is_empty() { return Ok(()); }
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.request(&Request::AllowPreexisting(sections));
                w.done().map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => Ok(()),
        }
    }

    /// Whether there are pipelined `import_section_async` replies waiting to be drained.
    pub fn has_pending_imports(&self) -> bool {
        match self {
            Self::Background(w) => w.pending_imports > 0,
            #[cfg(test)]
            Self::Local(_) => false,
        }
    }

    /// Write the dependencies' kernel image and return its replay order. A prefix contributes
    /// its own order only if the worker successfully loads it.
    pub fn write_bootstrap_image(
        &mut self,
        path: &std::path::Path,
        sections: BootstrapSections,
        base: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
    ) -> Result<Vec<(u32, crate::artifact::Hash)>, BootstrapImageError> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                // The kernel process replays the sections past the base image's from their files: those of partial
                // artifacts are completed first. When it refuses the base and a section the base covers is not in its
                // file, every section is completed and the image is written again without the base.
                let complete_from = |sections: BootstrapSections, from: usize| {
                    let BootstrapSections { partial_axioms, unexposed_defs, sections } = sections;
                    let (kept, replayed) = sections.split_at(from.min(sections.len()));
                    let ats: Vec<SectionAt> = replayed.iter().map(|(_, at)| at.clone()).collect();
                    crate::build::partial::complete_sections(&ats);
                    // Every section that cannot be completed is a cache failure, all of them recorded together, so that
                    // one run again builds all their modules.
                    let replayed = crate::build::par::map(replayed, |(m, at)| crate::build::partial::try_kernel_section(at).map(|at| (m.clone(), at)));
                    let failed: Vec<crate::build::partial::CacheError> = replayed.iter().filter_map(|r| r.as_ref().err()).cloned().collect();
                    if !failed.is_empty() { crate::build::partial::fatal_all(&failed); }
                    let replayed: Vec<_> = replayed.into_iter().map(|r| r.expect("a completed section")).collect();
                    BootstrapSections { partial_axioms, unexposed_defs, sections: kept.iter().cloned().chain(replayed).collect() }
                };
                // The base the kernel process considers, as it filters it.
                let covered = base.as_ref().filter(|(_, order)| !order.is_empty() && order.len() < sections.sections.len()).map_or(0, |(_, order)| order.len());
                let sections = complete_from(sections, covered);
                let order = |w: &mut Worker| -> BootstrapImageReply {
                    bincode::deserialize(&w.answer()??).map_err(|e| format!("kernel image section order: {e}"))?
                };
                w.request(&Request::WriteBootstrapImage(path.to_path_buf(), sections.clone(), base));
                if let Some(order) = order(w)? { return Ok(order); }
                w.request(&Request::WriteBootstrapImage(path.to_path_buf(), complete_from(sections, 0), None));
                order(w)?.ok_or_else(|| BootstrapImageError::Kernel("a kernel image without a base refused its base".into()))
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// The `(module_index, section_hash)` pairs installed in this kernel, in exact replay order.
    pub fn installed_sections(&self) -> &[(u32, crate::artifact::Hash)] {
        match self {
            Self::Background(w) => &w.installed,
            #[cfg(test)]
            Self::Local(_) => &[],
        }
    }

    /// Write a bootstrap image of all currently installed sections to `path`, without replacing or retiring this worker.
    pub fn write_image(&mut self, path: &std::path::Path) -> Result<(), String> {
        let Self::Background(w) = self else { unreachable!("file builds use the kernel process") };
        w.finish_pending()?;
        assert!(w.pending.is_empty() && w.deferred_failure.is_none() && w.refused.is_empty() && w.refused_before.is_empty()
            && w.branch.is_none() && w.revision.is_none(), "writing a kernel image while checking declarations");
        w.request(&Request::WriteImage(path.to_path_buf(), w.installed.clone()));
        w.answer()?.map(|_| ())
    }

    /// Take the dependencies' kernel image at `path`, of their bootstrap sections in replay order, as the kernel.
    pub(crate) fn load_bootstrap_image(
        &mut self,
        path: &std::path::Path,
        sections: Vec<(u32, crate::artifact::Hash)>,
        hidden: Vec<(u32, HiddenNames)>,
    ) -> Result<(), String> {
        self.load_bootstrap_image_async(path, sections, hidden)?;
        self.await_bootstrap_image()
    }

    /// Start loading the dependencies' kernel image at `path` asynchronously in the background kernel worker so
    /// image verification/thawing overlaps with elaborator and runtime startup. Must be paired with
    /// [`Self::await_bootstrap_image`] (or drained automatically by the next synchronous barrier).
    pub(crate) fn load_bootstrap_image_async(
        &mut self,
        path: &std::path::Path,
        sections: Vec<(u32, crate::artifact::Hash)>,
        hidden: Vec<(u32, HiddenNames)>,
    ) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                w.request(&Request::LoadBootstrapImage(path.to_path_buf(), sections.clone(), hidden));
                w.pending_bootstrap = Some(sections);
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Load an optional prefix bootstrap image and replay the remaining dependency sections asynchronously
    /// directly inside this worker (avoiding a blocking multi-batch bootstrap image write before elaboration).
    pub fn load_and_replay_bootstrap_async(
        &mut self,
        base: Option<(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>)>,
        sections: BootstrapSections,
        order: Vec<(u32, crate::artifact::Hash)>,
    ) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_pending()?;
                w.request(&Request::LoadAndReplayBootstrap(base, sections));
                w.pending_bootstrap = Some(order);
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Whether a [`Self::load_bootstrap_image_async`] request is currently in flight.
    pub fn has_pending_bootstrap(&self) -> bool {
        match self {
            Self::Background(w) => w.pending_bootstrap.is_some(),
            #[cfg(test)]
            Self::Local(_) => false,
        }
    }

    /// Wait for an in-flight [`Self::load_bootstrap_image_async`] request to finish.
    pub fn await_bootstrap_image(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => w.finish_bootstrap(),
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// The bytes of the kernel sections this kernel replayed since it loaded its image.
    pub fn replayed_since_image(&self) -> u64 {
        match self {
            Self::Background(w) => w.replayed,
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Kick off an asynchronous `WriteImage` on a helper thread inside the current worker without waiting for it.
    /// Returns the `(module_index, section_hash)` snapshot list that the image will contain.
    pub fn start_restage(&mut self, image: &std::path::Path) -> Result<Vec<(u32, crate::artifact::Hash)>, String> {
        let Self::Background(old) = self else { unreachable!("file builds use the kernel process") };
        old.drain_ready()?;
        assert!(old.pending.is_empty() && old.deferred_failure.is_none() && old.refused.is_empty() && old.refused_before.is_empty()
            && old.branch.is_none() && old.revision.is_none(), "restaging a kernel worker that checks declarations");
        old.finish_bootstrap()?;
        old.drain_imports()?;
        let snapshot = old.installed.clone();
        old.request(&Request::StartWriteImage(image.to_path_buf(), snapshot.clone()));
        old.answer()??;
        Ok(snapshot)
    }

    /// Wait for an in-flight [`Self::start_restage`] targeting `image` to finish and return its status.
    pub fn await_restage(&mut self, image: &std::path::Path) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.finish_bootstrap()?;
                w.drain_imports()?;
                if let Some(e) = &w.lost {
                    return Err(format!("{LOST_IDLE}: {e}"));
                }
                if !w.pending.is_empty() {
                    return Err("kernel worker has an unfinished batch".into());
                }
                w.request(&Request::AwaitWriteImage(image.to_path_buf()));
                w.answer()?.map(|_| ())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Complete an asynchronous restage once `image` has been atomically written: start a new worker mapping `image`,
    /// queue any sections installed since `snapshot` asynchronously, and retire the old worker.
    pub(crate) fn restage(
        &mut self,
        image: &std::path::Path,
        snapshot: Vec<(u32, crate::artifact::Hash)>,
        tail: &[(NativeModule, SectionAt, bool)],
        hidden: &[(u32, HiddenNames)],
    ) -> Result<(), String> {
        let Self::Background(old) = self else { unreachable!("file builds use the kernel process") };
        let pid = old.endpoint.pid;
        let trust_log = old.trust_log.clone();
        self.restage_with(|| Self::start_inheriting(pid, trust_log.as_deref()), image, snapshot, tail, hidden)?;
        Ok(())
    }

    fn restage_with(
        &mut self,
        start: impl FnOnce() -> Result<Self, String>,
        image: &std::path::Path,
        snapshot: Vec<(u32, crate::artifact::Hash)>,
        tail: &[(NativeModule, SectionAt, bool)],
        hidden: &[(u32, HiddenNames)],
    ) -> Result<(), String> {
        let Self::Background(old) = self else { unreachable!("file builds use the kernel process") };
        let replacement = (|| -> Result<Self, String> {
            let mut new = start()?;
            new.load_bootstrap_image(image, snapshot.clone(), hidden.to_vec())?;
            let in_image: rustc_hash::FxHashSet<u32> = snapshot.iter().map(|&(k, _)| k).collect();
            let pending: Vec<(u32, String)> = old.registered.iter()
                .filter(|(index, _)| !in_image.contains(index))
                .cloned()
                .collect();
            new.register_modules(&pending)?;
            for (m, at, from_cache) in tail {
                if *from_cache {
                    new.import_cached_section_async(m.clone(), at.clone())?;
                } else {
                    new.import_section_async(m.clone(), at.clone())?;
                }
            }
            Ok(new)
        })();
        let _ = std::fs::remove_file(image);
        let Self::Background(mut new) = replacement? else { unreachable!("a started kernel worker") };
        let _ = old.finish_pending();
        old.request(&Request::Retire);
        let _ = old.answer();
        old.ended = true;
        // `new.registered` already holds `pending` (the modules registered on `new` outside `snapshot`).
        new.retired = std::mem::take(&mut old.retired);
        new.trust_log = old.trust_log.take();
        new.owns_trust_log = std::mem::replace(&mut old.owns_trust_log, false);
        new.retired.extend(old.child.take());
        new.retired.retain_mut(|child| matches!(child.try_wait(), Ok(None)));
        *self = Self::Background(new);
        Ok(())
    }

    /// Why the kernel process can no longer be reached, or `None` if it is still alive.
    /// Captures and caches the worker child's exit status/signal on first observation without mutating
    /// `w.lost` (reserved for pipe/protocol failures) so restarts log the cause cleanly.
    pub fn loss_reason(&mut self) -> Option<String> {
        match self {
            Self::Background(w) => {
                if let Some(reason) = &w.lost {
                    return Some(reason.clone());
                }
                if let Some(reason) = &w.child_exited {
                    return Some(reason.clone());
                }
                if let Some(child) = &mut w.child {
                    match child.try_wait() {
                        Ok(None) => None,
                        Ok(Some(status)) => {
                            let reason = format!("exited ({status})");
                            w.child_exited = Some(reason.clone());
                            Some(reason)
                        }
                        Err(e) => {
                            let reason = format!("wait failed: {e}");
                            w.child_exited = Some(reason.clone());
                            Some(reason)
                        }
                    }
                } else {
                    None
                }
            }
            #[cfg(test)]
            Self::Local(_) => None,
        }
    }

    /// Whether the kernel process can still be reached.
    pub fn alive(&mut self) -> bool {
        self.loss_reason().is_none()
    }

    /// A kernel process of its own that holds the dependencies' image of `sources`, the build's modules it lists, and
    /// `imported`, its imported sections with their partial axioms and user-cache provenance, installed in order.
    pub fn from_sources(sources: &KernelSources, imported: Vec<(NativeModule, SectionAt, bool)>) -> Result<Self, String> {
        let trust_log = sources.trust_log.as_deref();
        Self::from_sources_with(|| Self::start_with_trust_log(trust_log), sources, imported)
    }

    pub(crate) fn from_sources_with(
        start: impl FnOnce() -> Result<Self, String>,
        sources: &KernelSources,
        imported: Vec<(NativeModule, SectionAt, bool)>,
    ) -> Result<Self, String> {
        let mut kernel = start()?;
        let (path, sections) = sources.image.as_ref().ok_or("a kernel from its sources needs the dependencies' image")?;
        let img_unexposed = sources.image_hidden(&sources.unexposed_defs, sections);
        kernel.load_bootstrap_image(path, sections.clone(), img_unexposed)?;
        let in_image: rustc_hash::FxHashSet<u32> = sections.iter().map(|&(k, _)| k).collect();
        let pending: Vec<(u32, String)> = sources.registered.iter()
            .filter(|(index, _)| !in_image.contains(index))
            .cloned()
            .collect();
        kernel.register_modules(&pending)?;
        for (module, at, from_user_cache) in imported {
            let mut mapped = sources.image_module(module.clone());
            if let Some(names) = sources.unexposed_defs.get(&module.index) {
                mapped.unexposed_defs = names.clone();
            }
            if from_user_cache {
                kernel.import_cached_section_async(mapped, at)?;
            } else {
                kernel.import_section_async(mapped, at)?;
            }
        }
        kernel.publish_frozen()?;
        Ok(kernel)
    }

    /// Take `new` (a kernel [`Self::from_sources`]) in place of this one, whose process ended: the counters carry on.
    pub fn replace_lost(&mut self, new: Self) {
        let (Self::Background(old), Self::Background(mut new)) = (&mut *self, new) else { unreachable!("file builds use the kernel process") };
        if let Some(child) = &mut old.child { let _ = child.wait(); }
        old.ended = true;
        new.retired = std::mem::take(&mut old.retired);
        new.trust_log = old.trust_log.take();
        new.owns_trust_log = std::mem::replace(&mut old.owns_trust_log, false);
        *self = Self::Background(new);
    }

    /// A kernel of its own for import root `root` (a running Lean program's environment of its own imports,
    /// `Core::import_root`): a new worker over the dependencies' image `sources` has, with the sections of the build's
    /// modules among the root's imports, which enters the root's view. Its declarations reach no module's section.
    /// `imported` are the imported sections of the root's import closure, in installation order, with their partial
    /// axioms. `own_from` is the environment's length when the root was made ([`Worker::own_from`]).
    #[allow(clippy::too_many_arguments)]
    pub fn open_root(
        sources: &KernelSources,
        imported: &[(NativeModule, SectionAt, bool)],
        root: u32,
        name: &str,
        imports: &[u32],
        partial_axioms: &[(u32, WireName)],
        expose_all: bool,
        expose_private_of: &[u32],
        own_from: usize,
    ) -> Result<Self, String> {
        let trust_log = sources.trust_log.as_deref();
        Self::open_root_with(
            || Self::start_with_trust_log(trust_log),
            sources,
            imported,
            root,
            name,
            imports,
            partial_axioms,
            expose_all,
            expose_private_of,
            own_from,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn open_root_with(
        start: impl FnOnce() -> Result<Self, String>,
        sources: &KernelSources,
        imported: &[(NativeModule, SectionAt, bool)],
        root: u32,
        name: &str,
        imports: &[u32],
        partial_axioms: &[(u32, WireName)],
        expose_all: bool,
        expose_private_of: &[u32],
        own_from: usize,
    ) -> Result<Self, String> {
        let mut kernel = start()?;
        let Self::Background(w) = &mut kernel else { unreachable!("a started kernel is a worker") };
        w.own_from = own_from;
        if imports.is_empty() {
            // A root of no imports sees nothing of the dependencies: it starts without declarations.
            w.request(&Request::NewRoot);
            w.done()?;
            w.request(&Request::EnterRoot {
                index: root,
                name: name.to_owned(),
                imports: Vec::new(),
                partial_axioms: Vec::new(),
                expose_all,
                expose_private_of: Vec::new(),
            });
            w.done()?;
            return Ok(kernel);
        }
        let (path, sections) = sources.image.as_ref().ok_or("an import root's kernel needs the dependencies' image")?;
        w.request(&Request::LoadRootImage(path.clone(), sections.clone()));
        w.done()?;
        let img_unexposed = sources.image_hidden(&sources.unexposed_defs, sections);
        if !img_unexposed.is_empty() {
            w.request(&Request::RegisterUnexposedDefs(img_unexposed));
            w.done()?;
        }
        if !sources.registered.is_empty() {
            w.request(&Request::RegisterModules(sources.registered.clone()));
            w.done()?;
        }
        let mut in_flight = 0usize;
        for (module, at, from_user_cache) in imported {
            if in_flight >= 32 {
                w.done()?;
                in_flight -= 1;
            }
            let mut mapped = sources.image_module(module.clone());
            if let Some(names) = sources.unexposed_defs.get(&module.index) {
                mapped.unexposed_defs = names.clone();
            }
            let sec = crate::build::partial::kernel_section(at);
            if *from_user_cache {
                w.request(&Request::ImportCachedSection(mapped, sec));
            } else {
                w.request(&Request::ImportSection(mapped, sec));
            }
            in_flight += 1;
        }
        while in_flight > 0 {
            w.done()?;
            in_flight -= 1;
        }
        w.request(&Request::EnterRoot {
            index: sources.image_index(root),
            name: name.to_owned(),
            imports: imports.iter().map(|&i| sources.image_index(i)).collect(),
            partial_axioms: partial_axioms.iter().map(|(i, n)| (sources.image_index(*i), n.clone())).collect(),
            expose_all,
            expose_private_of: expose_private_of.iter().map(|&i| sources.image_index(i)).collect(),
        });
        w.done()?;
        Ok(kernel)
    }

    /// Drain earlier installs before starting a transaction. A lost reply leaves no
    /// endpoint on which to roll back, even if the begin itself was never sent.
    pub fn begin_module(&mut self, module: NativeModule) -> Result<(), RequestError> {
        match self {
            Self::Background(w) => {
                w.settled_begin_module = None;
                w.settle_transaction()?;
                let idx = module.index;
                w.request(&Request::BeginModule(module));
                w.transaction_reply()?;
                w.active_module = Some(idx);
                w.kept.begin_module();
                w.absent.clear();
                w.branch = None;
                w.revision = None;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Start a module transaction asynchronously so header parsing and meta-layer setup can overlap with
    /// the kernel worker's `BeginModule` work. Call [`Self::begin_module_finish`] before elaborating commands.
    pub fn begin_module_start(&mut self, module: NativeModule) -> Result<(), RequestError> {
        match self {
            Self::Background(w) => {
                w.settled_begin_module = None;
                w.settle_transaction()?;
                let idx = module.index;
                w.request(&Request::BeginModule(module));
                w.pending_begin_module = Some(idx);
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Complete an in-flight [`Self::begin_module_start`] transaction, preserving exact refusal vs irreversible
    /// error handling even if an intermediate settling request already consumed the wire reply.
    pub fn begin_module_finish(&mut self) -> Result<(), RequestError> {
        match self {
            Self::Background(w) => {
                if let Some(outcome) = w.settled_begin_module.take() {
                    return outcome;
                }
                let Some(idx) = w.pending_begin_module.take() else { return Ok(()) };
                w.transaction_reply()?;
                w.active_module = Some(idx);
                w.kept.begin_module();
                w.absent.clear();
                w.branch = None;
                w.revision = None;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Pipelined [`Self::begin_module`]: queues `Request::BeginModule` immediately behind any
    /// in-flight `import_section_async` requests so header setup and initial command elaboration
    /// overlap with workspace kernel import replay.
    pub fn begin_module_async(&mut self, module: NativeModule) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.settled_begin_module = None;
                w.settle_before_pipelined()?;
                w.drain_ready()?;
                let idx = module.index;
                w.request(&Request::BeginModule(module));
                w.pending_imports += 1;
                w.active_module = Some(idx);
                w.kept.begin_module();
                w.absent.clear();
                w.branch = None;
                w.revision = None;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Commit the entered module: its kernel section's BLAKE3 and bytes. The module's last submission selected its
    /// environment, which has every declaration the kernel holds (`Worker::absent` is empty): a section never holds a
    /// declaration the module's environment does not have.
    pub fn commit_module(&mut self, provenance: Provenance) -> Result<(crate::artifact::Hash, Vec<u8>), RequestError> {
        match self {
            Self::Background(w) => {
                w.settle_transaction()?;
                if !w.absent.is_empty() {
                    return Err(RequestError::Refused(format!("{} declarations the module's environment does not have are still in the kernel", w.absent.len())));
                }
                let pending_decide = w.kept.unresolved.iter().filter(|u| u.kind == TentativeKind::Decide).count();
                if pending_decide > 0 {
                    return Err(RequestError::Refused(format!("{pending_decide} pending decide +kernel declarations were never published to the module's environment")));
                }
                if matches!(provenance, Provenance::StandIn)
                    && (!w.refused.is_empty()
                        || !w.refused_before.is_empty()
                        || !w.kept.unresolved.is_empty()
                        || !w.kept.preliminary_only.is_empty()
                        || !w.kept.fallbacks.is_empty()
                        || !w.kept.held.is_empty()
                        || !w.kept.parked.is_empty())
                {
                    return Err(RequestError::Refused(format!(
                        "refusing to commit stand-in with {} kernel refusals, {} unresolved, {} preliminary-only, {} fallbacks, {} held, {} parked",
                        w.refused.len() + w.refused_before.len(),
                        w.kept.unresolved.len(),
                        w.kept.preliminary_only.len(),
                        w.kept.fallbacks.len(),
                        w.kept.held.len(),
                        w.kept.parked.len(),
                    )));
                }
                let (hash, section) = w.commit(provenance)?;
                w.kept.commit_module();
                w.limits.clear();
                if let Some(idx) = w.active_module.take() {
                    w.installed.push((idx, hash));
                    w.replayed += section.len() as u64;
                }
                Ok((hash, section))
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    pub fn rollback_module(&mut self) -> Result<(), String> {
        match self {
            Self::Background(w) => {
                w.settled_begin_module = None;
                if w.pending_begin_module.is_some() {
                    let _ = w.finish_begin_module();
                    w.settled_begin_module = None;
                }
                w.ensure_connected()?;
                if !w.kept.in_module() { return Ok(()) }
                // A failed asynchronous check is discarded together with this speculative suffix.
                let _ = w.finish_pending();
                w.ensure_connected()?;
                w.deferred_failure = None;
                w.refused.clear();
                w.refused_before.clear();
                w.report = None;
                w.request(&Request::RollbackModule);
                w.answer()?.map_err(|reason| w.retire(reason))?;
                w.active_module = None;
                w.kept.rollback_module();
                w.absent.clear();
                w.limits.clear();
                w.branch = None;
                w.revision = None;
                Ok(())
            }
            #[cfg(test)]
            Self::Local(_) => unreachable!("file builds use the kernel process"),
        }
    }

    /// Capture the exact boundary, including the bounded prefix of checks still
    /// in flight. Rollback drains the stream and validates the prefix before it
    /// can use this bookkeeping. Refused or replaced layers have different ids.
    pub fn command_checkpoint(&self, env_len: usize) -> Result<KernelCommandCheckpoint, String> {
        match self {
            Self::Background(w) => {
                w.ensure_connected()?;
                if let Some(failure) = &w.deferred_failure { return Err(failure.reason().to_owned()); }
                if let Some(error) = &w.import_failure { return Err(error.clone()); }
                if w.pending_imports != 0 || w.pending_bootstrap.is_some() || w.pending_begin_module.is_some() {
                    return Err("cannot checkpoint a command while its imports are pending".into());
                }
                if w.kept.unresolved.iter().any(|u| u.kind == TentativeKind::Decide) {
                    return Err("cannot checkpoint command with unconsumed pending decide +kernel layer".into());
                }
                let depth = w.kept.tentative.len() + w.pending.len();
                let committed = w.kept.tentative.last().map_or(0, |l| l.prefix_hash);
                let prefix_hash = w.pending.iter().fold(committed, |hash, batch| mix_layer_hash(hash, batch.layer));
                Ok(KernelCommandCheckpoint {
                    depth,
                    prefix_hash,
                    env_len,
                    unresolved: w.kept.unresolved.clone(),
                    held: w.kept.held.clone(),
                    fallbacks: w.kept.fallbacks.clone(),
                    preliminary_only: w.kept.preliminary_only.clone(),
                    parked: w.kept.parked.clone(),
                    absent: w.absent.clone(),
                    refused_before: w.refused_before.clone(),
                    branch: w.branch.clone(),
                    revision: w.revision,
                })
            }
            #[cfg(test)]
            Self::Local(_) => Ok(KernelCommandCheckpoint::empty(env_len)),
        }
    }

    /// Roll back the open module's kernel state to `cp` in O(1) by retracting tentative layers above `cp.depth`.
    /// Returns `Ok(true)` if the prefix layers were untouched and fast rollback succeeded, or `Ok(false)` if an
    /// earlier layer was retracted or mutated (caller falls back to `rollback_module` + prefix resubmit).
    pub fn rollback_to_command(&mut self, cp: &KernelCommandCheckpoint) -> Result<bool, String> {
        match self {
            Self::Background(w) => {
                if !w.kept.in_module() {
                    return Ok(false);
                }
                let _ = w.finish_pending();
                w.ensure_connected()?;
                if let Some(error) = &w.import_failure { return Err(error.clone()); }
                let same_prefix = w.kept.tentative.len() >= cp.depth
                    && (cp.depth == 0 || w.kept.tentative[cp.depth - 1].prefix_hash == cp.prefix_hash);
                if !same_prefix {
                    return Ok(false);
                }
                if w.kept.tentative.len() > cp.depth {
                    w.request(&Request::Retract(cp.depth as u32));
                    w.answer()??;
                    w.kept.retract_discard(cp.depth);
                }
                w.deferred_failure = None;
                w.refused.clear();
                w.report = None;
                w.kept.unresolved = cp.unresolved.clone();
                w.kept.held = cp.held.clone();
                w.kept.fallbacks = cp.fallbacks.clone();
                w.kept.preliminary_only = cp.preliminary_only.clone();
                w.kept.parked = cp.parked.clone();
                w.absent = cp.absent.clone();
                w.refused_before = cp.refused_before.clone();
                w.limits.retain(|&idx, _| idx < cp.env_len);
                w.branch = cp.branch.clone();
                w.revision = cp.revision;
                Ok(true)
            }
            #[cfg(test)]
            Self::Local(_) => Ok(true),
        }
    }

    pub fn try_declared(&mut self, st: &Store, n: Name) -> Result<bool, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                // An absent name's declaration is installed, but not in the view's environment.
                if w.absent.contains(&n) { return Ok(false); }
                w.request(&Request::Declared(name(st, n)));
                Ok(w.done()? == [1])
            }
            #[cfg(test)]
            Self::Local(k) => Ok(k.declared(st, n)),
        }
    }

    #[cfg(test)]
    pub fn declared(&mut self, st: &Store, n: Name) -> bool {
        self.try_declared(st, n).unwrap()
    }

    pub fn inductive(&mut self, st: &mut Store, env: &Env, block: &[Const]) -> Result<Vec<Const>, String> {
        match self {
            Self::Background(w) => {
                w.finish()?;
                w.clear_pending_decide_and_replay(st, env)?;
                w.settle_absent(st, env, &block.iter().collect::<Vec<_>>(), &[]);
                w.request(&Request::Inductive(Writer::transport(st, &block.iter().collect::<Vec<_>>())));
                let bytes = w.done()?;
                let old = std::mem::replace(st, Store::empty());
                let (new, mut out) = crate::ingest::read_module(old, &bytes);
                *st = new;
                // The kernel determines inductive flags and recursors. Original signatures retain all metadata.
                for c in &mut out {
                    if let Some(original) = block.iter().find(|o| o.name == c.name) {
                        let kind = c.kind.clone();
                        *c = original.clone();
                        if matches!(kind, Kind::Induct { .. }) { c.kind = kind; }
                    }
                }
                // A layer, confirmed by position once the caller has added them.
                let persisted: Vec<(Name, Option<Const>)> = out.iter().map(|c| (c.name, Self::persist_const(st, c))).collect();
                w.kept.push_layer(out.iter().map(|c| c.name).collect(), Vec::new());
                w.kept.unresolved.extend(persisted.into_iter().map(|(name, constant)| Unresolved {
                    name,
                    checked_at: None,
                    constant,
                    kind: TentativeKind::Declaration,
                    refusal: None,
                }));
                Ok(out)
            }
            #[cfg(test)]
            Self::Local(k) => k.inductive(st, block),
        }
    }
}

enum CheckFailure {
    Batch { at: CheckId, reason: String },
    Internal(String),
}

impl CheckFailure {
    fn reason(&self) -> &str {
        match self {
            Self::Batch { reason, .. } | Self::Internal(reason) => reason,
        }
    }
}

pub struct Worker {
    /// The worker's process, when this process started it; a session another opened for it ends with its connection.
    child: Option<Child>,
    input: BufWriter<Box<dyn Write + Send>>,
    output: BufReader<Box<dyn Read + Send>>,
    /// `output`'s descriptor, which the wait for a cancellable answer polls.
    fd: std::os::fd::RawFd,
    /// The endpoint of the kernel process serving this client, which a cancelled check is cancelled at.
    endpoint: EndpointId,
    /// Ordered checks on this connection. The number submitted minus the length of this
    /// queue is the last check incorporated into the client's tentative layers.
    pending: VecDeque<PendingBatch>,
    submitted: u64,
    /// Pipelined `Request::ImportSection` / `Request::ImportCachedSection` requests awaiting their `Ok(())` replies.
    pending_imports: usize,
    /// In-flight `Request::BeginModule` started by [`BuildKernel::begin_module_start`], awaiting its single reply.
    pending_begin_module: Option<u32>,
    /// Outcome recorded if `finish_pending` settled `pending_begin_module` before [`BuildKernel::begin_module_finish`],
    /// so a refusal or worker loss is never silently dropped when `begin_module_finish` runs afterwards.
    settled_begin_module: Option<Result<(), RequestError>>,
    /// In-flight `Request::LoadBootstrapImage` awaiting its `Ok(())` reply, carrying the sections to record on success.
    pending_bootstrap: Option<Vec<(u32, crate::artifact::Hash)>>,
    /// First error returned by a pipelined import reply; never cleared on module rollback so a failed async import
    /// can never be dropped and leave `installed` / `replayed_count` out of sync with the worker.
    import_failure: Option<String>,
    /// The first failed check, or an internal failure covering the entire transaction.
    deferred_failure: Option<CheckFailure>,
    /// Why the kernel process can no longer be reached, once a request or an answer failed.
    lost: Option<String>,
    /// Cached exit status observed via `child.try_wait()`, kept separate from pipe-level `lost`.
    child_exited: Option<String>,
    kept: Kept,
    /// Names the kernel holds in open layers that the selected branch view does not have. They stay installed until a
    /// request in that view declares one or a term of its mentions one (`Self::settle_absent`): a check that neither
    /// names nor uses a declaration has the same verdict with it installed. Every other name an open layer holds is
    /// installed as the view's own declaration of it (`select_branch` retracts it otherwise), and the kernel finds no
    /// absent declaration by spelling (`leap_kernel::is_special_name`).
    absent: FxHashSet<Name>,
    branch: Option<crate::meta::BranchView>,
    /// The native constant index selected for the worker's tentative layers.
    revision: Option<usize>,
    /// The first native position the kernel's own declarations can have: 0 for a module's kernel, and for an import
    /// root's the environment's length when the root was made. The positions before it are the build module's, which
    /// a root's kernel has only as far as its imports' sections hold them, and never as installations of its own.
    own_from: usize,
    /// The declarations the kernel refused in submitted batches, with their replacements, for the elaborator.
    refused: Vec<Refusal>,
    /// The structured exception of the last refusal.
    report: Option<super::report::Report>,
    /// Declarations the elaborator refused before the kernel saw them (`BuildKernel::refuse`): their message,
    /// replacement, and the constant the kernel takes instead (none for the declaration's own axiom view).
    refused_before: rustc_hash::FxHashMap<Name, (String, Fallback, Option<Const>)>,
    /// Bounded checks of asynchronously published declarations, by their installation index.
    limits: rustc_hash::FxHashMap<usize, CheckLimit>,
    /// The sections the worker installed, `(index, hash)` in replay order, which an image of it records
    /// ([`BuildKernel::restage`]), and the bytes of those it replayed since it loaded its image.
    installed: Vec<(u32, crate::artifact::Hash)>,
    replayed: u64,
    /// The module index currently open in [`Self::begin_module`], if any.
    active_module: Option<u32>,
    /// The build's modules the worker knows by index ([`BuildKernel::register_module`]).
    registered: Vec<(u32, String)>,
    /// Unexposed definitions registered on this worker, for restaging.
    /// The workers this one replaced ([`BuildKernel::restage`]), each ending once its sessions have.
    retired: Vec<Child>,
    /// Kernel-owned trust journal shared across restarts and restages in this build; removed when the owner drops.
    trust_log: Option<std::path::PathBuf>,
    owns_trust_log: bool,
    /// Whether the worker was told to end ([`Request::Retire`]), so that dropping it sends nothing.
    ended: bool,
    /// Work already charged from this endpoint's cumulative reports.
    reported: Totals,
}

/// An in-flight kernel session asynchronously checking a repacked module (`BeginModule` + `CheckStrict`) inside
/// `kernel-worker`, whose socket fd can be polled alongside lane pidfds without threads in the zygote process.
pub struct RepackSession {
    worker: Worker,
    provenance: Provenance,
    has_check: bool,
}

impl RepackSession {
    pub fn fd(&self) -> std::os::fd::RawFd {
        self.worker.fd
    }

    pub fn is_ready(&self) -> bool {
        if !self.has_check {
            return true;
        }
        let mut pfd = [libc::pollfd { fd: self.worker.fd, events: libc::POLLIN, revents: 0 }];
        matches!(leap_sys::process::poll_fds(&mut pfd, 0), Ok(n) if n > 0)
            || (pfd[0].revents & (libc::POLLIN | libc::POLLHUP | libc::POLLERR)) != 0
    }

    /// Wait for the pending `CheckStrict` reply, commit the module in the session (recording `(module, hash)` in
    /// `TrustState`), and return `(new_kernel_hash, new_kernel_bytes)`.
    pub fn finish(mut self) -> Result<(crate::artifact::Hash, Vec<u8>), String> {
        if self.has_check
            && let Err(err) = self.worker.answer()?
        {
            self.worker.request(&Request::RollbackModule);
            let _ = self.worker.answer()?;
            return Err(err);
        }
        // This consumes the session, so either failure discards its kernel.
        self.worker.commit(self.provenance).map_err(|error| match error {
            RequestError::Refused(reason) | RequestError::Irreversible(reason) => reason,
        })
    }

    /// Close this session's cloned socket fds in a forked child lane without sending `Request::Quit`
    /// to the parent zygote's live kernel session.
    pub fn abandon_in_child(mut self) {
        self.worker.ended = true;
    }
}

/// A kernel worker's instructions, cycles and user and system CPU times since it started.
#[derive(Clone, Copy, Default)]
struct Totals {
    instructions: u64,
    cycles: u64,
    cpu: [u64; 2],
}

impl Totals {
    fn charge(&mut self, instructions: u64, cycles: u64, cpu: [u64; 2]) {
        // CPU samples omit threads that have exited. Keep the high-water mark to
        // avoid charging the same work again after a partial sample.
        crate::instr::add_background(
            crate::instr::delta(instructions, self.instructions),
            crate::instr::delta(cycles, self.cycles),
            std::array::from_fn(|i| cpu[i].saturating_sub(self.cpu[i])),
        );
        self.instructions = self.instructions.max(instructions);
        self.cycles = self.cycles.max(cycles);
        self.cpu = std::array::from_fn(|i| self.cpu[i].max(cpu[i]));
    }
}

/// A constant the kernel checked: the elaborator's environment's constant at a position, as itself (modules that do
/// not see each other may each declare a constant of one name); the axiom it holds for that position
/// (`BuildKernel::hold`); a constant of a name the environment does not have (a realization's).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Confirmed {
    At(usize),
    Held(usize),
    Named(Name),
}

/// Whether `a` and `b` are one constant: the same name, universe parameters, kind, type and value,
/// independent of ephemeral-vs-persisted expression storage. For recursors, binder names and annotations
/// are ignored because `declare_inductive` restores user-facing binder names after `kernel.inductive`.
fn same(st: &Store, a: &Const, b: &Const) -> bool {
    let binders = !matches!(a.kind, Kind::Rec { .. });
    if a.name != b.name || a.lparams != b.lparams || a.unsafe_ != b.unsafe_ || !st.expr_equal(a.ty, b.ty, binders) {
        return false;
    }
    match (&a.kind, &b.kind) {
        (Kind::Axiom, Kind::Axiom) => true,
        (Kind::Def { value: va, hints: ha, all: aa, partial: pa }, Kind::Def { value: vb, hints: hb, all: ab, partial: pb }) => {
            ha == hb && aa == ab && pa == pb && st.expr_equal(*va, *vb, true)
        }
        (Kind::Thm { value: va, all: aa }, Kind::Thm { value: vb, all: ab }) => {
            aa == ab && (
                va.identity() == vb.identity()
                || (va.source().is_some() && va.source() == vb.source())
                || matches!((va.get_ready(), vb.get_ready()), (Some(ea), Some(eb)) if st.expr_equal(ea, eb, true))
            )
        }
        (Kind::Opaque { value: va, all: aa }, Kind::Opaque { value: vb, all: ab }) => {
            aa == ab && st.expr_equal(*va, *vb, true)
        }
        (Kind::Quot(qa), Kind::Quot(qb)) => qa == qb,
        (
            Kind::Induct { nparams: pa, nindices: ia, all: aa, ctors: ca, is_rec: ra, reflexive: xa, nnested: na },
            Kind::Induct { nparams: pb, nindices: ib, all: ab, ctors: cb, is_rec: rb, reflexive: xb, nnested: nb },
        ) => pa == pb && ia == ib && aa == ab && ca == cb && ra == rb && xa == xb && na == nb,
        (
            Kind::Ctor { induct: ia, cidx: ca, nparams: pa, nfields: fa },
            Kind::Ctor { induct: ib, cidx: cb, nparams: pb, nfields: fb },
        ) => ia == ib && ca == cb && pa == pb && fa == fb,
        (
            Kind::Rec { all: aa, nparams: pa, nindices: ia, nmotives: ma, nminors: na, rules: ra, k: ka },
            Kind::Rec { all: ab, nparams: pb, nindices: ib, nmotives: mb, nminors: nb, rules: rb, k: kb },
        ) => {
            aa == ab && pa == pb && ia == ib && ma == mb && na == nb && ka == kb
                && ra.len() == rb.len()
                && ra.iter().zip(rb).all(|(x, y)| x.ctor == y.ctor && x.nfields == y.nfields && st.expr_equal(x.rhs, y.rhs, false))
        }
        _ => false,
    }
}

/// The constant index as the caller's Lean environment sees it, from the kernel's first own position on
/// ([`Worker::own_from`]).
#[derive(Clone, Copy)]
struct Declarations<'a> {
    env: &'a Env,
    branch: Option<&'a crate::meta::BranchView>,
    own_from: usize,
}

#[cfg(test)]
impl<'a> From<&'a Env> for Declarations<'a> {
    fn from(env: &'a Env) -> Self { Self::branch(env, None, 0) }
}

impl<'a> Declarations<'a> {
    fn branch(env: &'a Env, branch: Option<&'a crate::meta::BranchView>, own_from: usize) -> Self {
        Self { env, branch, own_from }
    }

    fn index_of(self, name: Name) -> Option<usize> {
        match self.branch.and_then(|v| v.get(&name)) {
            Some(&i) => i.map(|i| i as usize),
            None => self.env.index_of(name),
        }.filter(|&i| i >= self.own_from)
    }

    fn get_indexed(self, st: &'a Store, name: Name) -> Option<(usize, &'a Const)> {
        self.index_of(name).map(|i| (i, self.env.at(st, i)))
    }
}

/// One declaration as installed in the append-only native environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Installation {
    pub(crate) name: Name,
    pub(crate) index: usize,
}

/// One command's position in this kernel connection's check stream.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CheckId(u64);

/// At most four short receipts can be in the return pipe while the driver is writing
/// the next batch. A refusal can be larger than either pipe, so it travels on demand.
pub(crate) const CHECK_WINDOW: usize = 4;
const CHECK_DETAILS: &[u8] = &[1];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Receipt { Pending, Accepted, Details }

struct PendingBatch {
    receipt: Receipt,
    /// Reserved before sending so an editor can identify the exact expected prefix.
    layer: u64,
    /// The append frontier only exists for a batch of selected installations.
    end: Option<usize>,
    names: Vec<(Name, Option<Confirmed>, WireName)>,
    /// Term faults detected before the worker checks the declaration's type.
    preliminary: Vec<Refusal>,
}

impl Worker {
    fn retract(&mut self, env: &Env, names: &[Name]) -> Vec<Installation> {
        // A failed batch is the module's failure; its layer is not installed.
        let _ = self.finish();
        if self.internal_failure().is_some() { return Vec::new(); }
        let Some(depth) = self.kept.layer_holding(names) else { return Vec::new() };
        self.request(&Request::Retract(depth as u32));
        self.done().expect("retract kernel layers");
        let retracted = self.kept.retract(env, depth);
        // What the kernel no longer has is no longer absent.
        let open = &self.kept.tentative;
        self.absent.retain(|n| open.iter().any(|layer| layer.names.contains(n)));
        retracted
    }

    fn keep_module(&mut self, env: &Env, own: &FxHashSet<Name>) {
        // The recursors only the kernel has belong to their inductive block.
        let keeps = |n: Name| own.contains(&n) || env.index_of(n).is_some_and(|i| env.is_kernel_only(i));
        let discarded: Vec<Name> = self.kept.tentative.iter().flat_map(|layer| &layer.names)
            .chain(self.pending.iter().flat_map(|batch| batch.names.iter().map(|(n, ..)| n)))
            .copied().filter(|&n| !keeps(n)).collect();
        if !discarded.is_empty() {
            let retracted = self.retract(env, &discarded);
            self.kept.parked.extend(retracted);
        }
        self.kept.parked.retain(|installation| keeps(installation.name));
    }

    /// Retract the absent names (`Self::absent`) once a request in this view for `cs` declares one, or mentions one in
    /// what it can send or in `terms` (`mentions_any`): the kernel then checks without the declarations the view lacks.
    /// A request sends at most `cs`, the parked declarations it replays (`Kept::with_parked`) and the forms the kernel
    /// holds or is to hold instead of them (`Self::kernel_forms`, `Worker::refused_before`).
    fn settle_absent(&mut self, st: &Store, env: &Env, cs: &[&Const], terms: &[Expr]) {
        if self.absent.is_empty() {
            return;
        }
        let view = Declarations::branch(env, self.branch.as_ref(), self.own_from);
        let replayed = self.kept.with_parked(st, view, cs);
        let forms = self.kernel_forms(st, view, &replayed);
        let replacements = replayed.iter().filter_map(|c| self.refused_before.get(&c.name).and_then(|(_, _, r)| r.as_ref()));
        let sent: Vec<&Const> = cs.iter().chain(replayed.iter()).copied().chain(forms.iter().flatten()).chain(replacements).collect();
        if !mentions_any(st, env, &sent, terms, &self.absent) {
            return;
        }
        let names: Vec<Name> = self.absent.drain().collect();
        let retracted = self.retract(env, &names);
        if !retracted.is_empty() {
            let reparked: FxHashSet<WireName> = retracted.iter().map(|i| name(st, i.name)).collect();
            self.refused.retain(|r| !reparked.contains(&r.name));
        }
        self.kept.parked.extend(retracted);
    }

    fn select_branch(&mut self, st: &Store, env: &Env, branch: Option<&crate::meta::BranchView>) {
        let branch = branch.filter(|v| !v.is_empty());
        let same_overlay = match (&self.branch, branch) {
            (Some(previous), Some(next)) => std::sync::Arc::ptr_eq(previous, next) || previous == next,
            (None, None) => true,
            _ => false,
        };
        if same_overlay && self.revision == Some(env.revision()) {
            return;
        }
        if !same_overlay {
            self.retract_pending_decide(env);
        }
        let mut changed = self.revision.map_or_else(Vec::new, |revision| env.unselected_since(revision));
        if !same_overlay {
            let previous = self.branch.as_ref();
            let names = previous.into_iter().flat_map(|v| v.keys()).chain(branch.into_iter().flat_map(|v| v.keys()));
            changed.extend(names.copied().filter(|n| previous.and_then(|v| v.get(n)) != branch.and_then(|v| v.get(n))));
        }
        let selected = Declarations::branch(env, branch, self.own_from);
        // A selection that hides an in-flight installation must find its tentative
        // layer before recording absence or retracting a suffix.
        if !changed.is_empty() && !self.pending.is_empty() {
            let _ = self.finish();
        }
        // A name the new selection has again is the kernel's as before.
        self.absent.retain(|&n| selected.index_of(n).is_none());
        changed.retain(|&n| selected.index_of(n).is_none_or(|i| {
            !self.kept.confirmed.contains(&Confirmed::At(i)) && !self.kept.confirmed.contains(&Confirmed::Held(i))
        }));
        // A name the new selection lacks stays installed until a request needs it gone (`absent`), unless the kernel
        // looks its declaration up by spelling (`leap_kernel::is_special_name`): that one can change how the kernel
        // checks declarations that never mention it. A name no open layer holds is not the kernel's.
        changed.retain(|&n| {
            if selected.index_of(n).is_some() || leap_kernel::is_special_name(&st.names.display(n)) {
                return true;
            }
            if self.kept.tentative.iter().any(|layer| layer.names.contains(&n)) {
                self.absent.insert(n);
            }
            false
        });
        if !changed.is_empty() {
            let retracted = self.retract(env, &changed);
            if !retracted.is_empty() {
                let reparked: FxHashSet<WireName> = retracted.iter().map(|i| name(st, i.name)).collect();
                self.refused.retain(|r| !reparked.contains(&r.name));
            }
            self.kept.parked.extend(retracted);
        }
        self.branch = branch.cloned();
        self.revision = Some(env.revision());
    }

    /// The constants the kernel holds instead of the installations among `cs` (`BuildKernel::hold`).
    fn kernel_forms(&self, st: &Store, env: Declarations<'_>, cs: &[&Const]) -> Vec<Option<Const>> {
        cs.iter().map(|&c| env.get_indexed(st, c.name).filter(|&(_, installed)| std::ptr::eq(installed, c))
            .and_then(|(i, _)| self.kept.held.get(&i)).cloned()).collect()
    }

    fn check_limits(&self, st: &Store, env: Declarations<'_>, written: &[&Const]) -> Vec<CheckLimit> {
        written.iter().map(|c| match self.kept.key(st, env, c) {
            Some(Confirmed::At(index) | Confirmed::Held(index)) => self.limits.get(&index).copied().unwrap_or_default(),
            _ => CheckLimit::default(),
        }).collect()
    }

    fn budgeted_packet(&self, st: &Store, env: Declarations<'_>, batch: &[&Const], staged: &[(Const, CheckLimit)], candidates: &[&Const], limits: &Limits) -> (Vec<u8>, Budget) {
        if candidates.len() == batch.len() {
            return (Writer::transport_in(st, env.env, batch), Budget { prefix: Vec::new(), candidates: limits.check_limit() });
        }
        let (packet, written) = Writer::transport_ordered_in(st, env.env, batch);
        // Transport deduplicates declarations and keeps inductive blocks together.
        let prefix = written.len() - candidates.len();
        let mut prefix = self.check_limits(st, env, &written[..prefix]);
        Budget::apply_staged(&mut prefix, &written, staged);
        (packet, Budget { prefix, candidates: limits.check_limit() })
    }

    fn resolve(&mut self, st: &Store, env: Declarations<'_>) {
        let mismatched = self.kept.resolve(st, env, &mut self.refused);
        if !mismatched.is_empty() {
            let retracted = self.retract(env.env, &mismatched);
            self.kept.parked.extend(retracted);
        }
    }

    /// Retract every unconsumed owned `pending_decide` layer and every layer stacked after it, parking any
    /// confirmed installations from retracted layers so the next prefix flush replays them.
    fn retract_pending_decide(&mut self, env: &Env) {
        let names: Vec<Name> = self.kept.unresolved.iter()
            .filter(|u| u.kind == TentativeKind::Decide)
            .map(|u| u.name)
            .collect();
        if !names.is_empty() {
            let retracted = self.retract(env, &names);
            self.kept.parked.extend(retracted);
        }
    }

    /// Resolve newly published entries, retract unconsumed owned `pending_decide` layers (plus any layers
    /// stacked above them), and replay any parked live installations before a direct kernel operation
    /// (`query` or `inductive`).
    fn clear_pending_decide_and_replay(&mut self, st: &Store, env: &Env) -> Result<(), String> {
        let branch = self.branch.clone();
        let env_view = Declarations::branch(env, branch.as_ref(), self.own_from);
        self.resolve(st, env_view);
        self.retract_pending_decide(env);
        if !self.kept.parked.is_empty() {
            self.submit(st, env, &[])?;
            self.finish()?;
        }
        Ok(())
    }

    /// A later append can be checked against the exact environment the previous check
    /// leaves, including its fallback axioms. Replaying a layer, changing a selection or
    /// rechecking the same installation needs the previous answer on this side first.
    fn appends_to_pending(&self, env: &Env, cs: &[&Const]) -> bool {
        let Some(end) = self.pending.back().and_then(|b| b.end) else { return false };
        self.pending.len() < CHECK_WINDOW && self.kept.in_module() && self.deferred_failure.is_none()
            && self.branch.is_none() && self.kept.parked.is_empty() && self.absent.is_empty()
            && self.kept.unresolved.is_empty() && self.refused_before.is_empty()
            && cs.iter().all(|c| env.index_of(c.name).is_some_and(|i| i >= end))
    }

    fn submit(&mut self, st: &Store, env: &Env, cs: &[&Const]) -> Result<(), String> {
        if !self.appends_to_pending(env, cs) { self.finish()?; }
        let branch = self.branch.clone();
        let env_view = Declarations::branch(env, branch.as_ref(), self.own_from);
        self.resolve(st, env_view);
        self.retract_pending_decide(env);
        self.settle_absent(st, env, cs, &[]);
        if let Some(branch) = env_view.branch {
            self.kept.parked.extend(cs.iter().filter(|c| branch.contains_key(&c.name)).filter_map(|&c| {
                let (index, installed) = env_view.env.get_indexed(st, c.name)?;
                std::ptr::eq(c, installed).then_some(Installation { name: c.name, index })
            }));
        }
        let cs = self.kept.with_parked(st, env_view, cs);
        self.kept.remove_replayed(env_view, &cs);
        let mut forms = self.kernel_forms(st, env_view, &cs);
        let mut preliminary = Vec::new();
        for (&c, form) in cs.iter().zip(&mut forms) {
            if let Some((message, fallback, replacement)) = self.refused_before.remove(&c.name) {
                preliminary.push(Refusal { name: name(st, c.name), message, report: None, fallback });
                if let Some(replacement) = replacement {
                    if let Some(i) = env_view.index_of(c.name) {
                        self.kept.held.insert(i, replacement.clone());
                    }
                    *form = Some(replacement);
                }
            }
        }
        let cs: Vec<&Const> = cs.iter().zip(&forms).map(|(&c, f)| f.as_ref().unwrap_or(c)).collect();
        let cs = self.kept.unchecked(st, &cs, env_view);
        if cs.is_empty() {
            self.refused.extend(preliminary);
            return Ok(())
        }
        self.submit_checks(st, env_view, &cs, preliminary, None);
        Ok(())
    }

    fn submit_checks(
        &mut self, st: &Store, env_view: Declarations<'_>, cs: &[&Const],
        preliminary: Vec<Refusal>, staged: Option<&[(Const, CheckLimit)]>,
    ) {
        let (packet, written) = Writer::transport_ordered_in(st, env_view.env, cs);
        let batch: Vec<_> = written.iter().map(|c| {
            let key = self.kept.key(st, env_view, c).filter(|k| staged.is_none() || !matches!(k, Confirmed::Named(_)));
            (c.name, key, name(st, c.name))
        }).collect();
        let mut budgets = self.check_limits(st, env_view, &written);
        if let Some(staged) = staged {
            Budget::apply_staged(&mut budgets, &written, staged);
        }
        self.request(&Request::Check(packet, budgets));
        self.submitted += 1;
        let end = batch.iter().all(|(_, key, _)| matches!(key, Some(Confirmed::At(_) | Confirmed::Held(_))))
            .then_some(env_view.env.len());
        self.pending.push_back(PendingBatch {
            names: batch, preliminary, receipt: Receipt::Pending, layer: self.kept.alloc_layer_id(), end,
        });
    }
    // A transport failure loses the kernel environment. Panic in the active module or stand-in
    // so the build supervisor replays the checked prefix with a fresh kernel worker.
    /// The worker on these pipes, once it reports that it is ready.
    fn ready(child: Option<Child>, input: Box<dyn Write + Send>, output: Box<dyn Read + Send>, fd: std::os::fd::RawFd) -> Result<BuildKernel, String> {
        let mut worker = Worker {
            output: BufReader::new(output), input: BufWriter::new(input), fd, endpoint: EndpointId { pid: 0, slot: 0, serial: 0 }, child, pending: VecDeque::new(), submitted: 0, pending_imports: 0, pending_begin_module: None, settled_begin_module: None, pending_bootstrap: None, import_failure: None, deferred_failure: None, lost: None, child_exited: None,
            kept: Kept::default(), absent: FxHashSet::default(), branch: None, revision: None, own_from: 0, report: None, refused: Vec::new(), refused_before: Default::default(), limits: Default::default(),
            installed: Vec::new(), replayed: 0, active_module: None, registered: Vec::new(), retired: Vec::new(),
            trust_log: None, owns_trust_log: false, ended: false,
            reported: Totals::default(),
        };
        worker.endpoint = EndpointId::from_bytes(&worker.read_reply()??)?;
        Ok(BuildKernel::Background(worker))
    }

    fn request(&mut self, request: &Request) {
        if self.lost.is_some() { return; }
        // Any other request makes the open tentative layers part of the module, as the worker does.
        if settles(request) { self.kept.settle(); }
        // A kernel process that ended is reported by the answer awaited next.
        if let Err(e) = send(&mut self.input, request) { self.lost.get_or_insert(e); }
    }

    fn settle_transaction(&mut self) -> Result<(), RequestError> {
        self.finish_pending().map_err(|reason| {
            if self.lost.is_some() { RequestError::Irreversible(reason) } else { RequestError::Refused(reason) }
        })
    }

    fn transaction_reply(&mut self) -> Result<Vec<u8>, RequestError> {
        self.answer().map_err(RequestError::Irreversible)?.map_err(RequestError::Refused)
    }

    /// No reply, an incomplete success or a reported post-commit failure all lose this kernel.
    fn commit(&mut self, provenance: Provenance) -> Result<(crate::artifact::Hash, Vec<u8>), RequestError> {
        self.request(&Request::CommitModule(provenance));
        let mut bytes = self.transaction_reply()?;
        if bytes.len() < 32 {
            return Err(RequestError::Irreversible(self.retire("short kernel commit response".into())));
        }
        let section = bytes.split_off(32);
        Ok((bytes.try_into().expect("a section hash"), section))
    }

    /// The answer to the request sent last; a kernel process that ended panics ([`Self::answer`]).
    fn done(&mut self) -> Result<Vec<u8>, String> {
        self.answer().unwrap_or_else(|lost| panic!("{lost}"))
    }

    /// A lost or malformed reply or failed rollback can leave a live process with unusable state.
    /// End it before a replacement waits for the child. A session owns only its connection.
    fn retire(&mut self, reason: String) -> String {
        if let Some(child) = &mut self.child { let _ = child.kill(); }
        self.lost = Some(reason.clone());
        format!("{LOST_IN_REQUEST}: {reason}")
    }

    fn ensure_connected(&self) -> Result<(), String> {
        match &self.lost {
            Some(reason) => Err(format!("{LOST_IDLE}: {reason}")),
            None => Ok(()),
        }
    }

    /// The answer to the request sent last, or why there is none: the kernel process ended before the request
    /// ([`LOST_IDLE`]) or while it ran ([`LOST_IN_REQUEST`]).
    fn answer(&mut self) -> Result<Result<Vec<u8>, String>, String> {
        self.ensure_connected()?;
        self.read_reply().map_err(|reason| self.retire(reason))
    }

    /// [`Self::done`], interrupting the worker's check once `cancelled` while it waits.
    fn done_unless(&mut self, cancelled: &dyn Fn() -> bool) -> Result<Vec<u8>, String> {
        if cancelled() {
            self.endpoint.cancel();
        }
        if self.output.buffer().is_empty() {
            // Until the answer arrives (or the connection ends, which the read reports), polling every 10 ms.
            while !leap_sys::process::poll_read(self.fd, 10).unwrap_or(false) {
                if cancelled() {
                    self.endpoint.cancel();
                    break;
                }
            }
        }
        self.done()
    }

    /// The outer result covers the protocol. The inner result is the kernel's check.
    fn read_reply(&mut self) -> Result<Result<Vec<u8>, String>, String> {
        let response = receive(&mut self.output)?;
        self.read_done(response)
    }

    fn internal_failure(&self) -> Option<&str> {
        match &self.deferred_failure {
            Some(CheckFailure::Internal(reason)) => Some(reason),
            _ => None,
        }
    }

    /// Account for a complete response exactly once, whether it came from
    /// a blocking read or from a complete frame in the poll buffer.
    fn read_done(&mut self, response: Response) -> Result<Result<Vec<u8>, String>, String> {
        let Response { result, diagnostic, instructions, cpu, cycles, counters_sound } = response;
        if !counters_sound { crate::instr::invalidate(); }
        if crate::instr::enabled() { self.reported.charge(instructions, cycles, cpu); }
        // The last refusal's exception stays until it is taken: an `addAsAxiom` checked after the refusal does not
        // clear it.
        match diagnostic {
            Some(Diagnostic::Refused(report)) => {
                if self.internal_failure().is_none() { self.report = Some(report); }
            }
            Some(Diagnostic::Internal) => {
                let Err(RequestError::Refused(message)) = result else {
                    return Err("invalid internal kernel failure reply".into());
                };
                crate::build::output::fail_if_supervised(&message);
                // A host failure invalidates every command, including pending imports
                // and commands before a caught query. It supersedes a batch refusal.
                self.report = None;
                if self.internal_failure().is_none() {
                    self.deferred_failure = Some(CheckFailure::Internal(message.clone()));
                }
                return Ok(Err(message));
            }
            None => {}
        }
        // An irreversible reply closes a session, or the whole host for its base endpoint.
        // Mark it lost before the caller can attempt rollback or a source retry.
        match result {
            Ok(bytes) => Ok(Ok(bytes)),
            Err(RequestError::Refused(reason)) => Ok(Err(reason)),
            Err(RequestError::Irreversible(reason)) => Err(format!("kernel module installed before failure: {reason}")),
        }
    }
    fn drain_one_import(&mut self) -> Result<(), String> {
        self.pending_imports -= 1;
        match self.answer() {
            Ok(Ok(_)) => Ok(()),
            Ok(Err(e)) => {
                self.import_failure.get_or_insert_with(|| e.clone());
                Err(e)
            }
            Err(lost) => {
                // A loss supersedes an earlier refusal. The endpoint cannot be used to retry it.
                self.import_failure = Some(lost.clone());
                Err(lost)
            }
        }
    }
    fn drain_ready(&mut self) -> Result<(), String> {
        while self.pending_imports > 0 {
            let ready = !self.output.buffer().is_empty()
                || matches!(leap_sys::process::poll_read(self.fd, 0), Ok(true));
            if !ready {
                break;
            }
            let _ = self.drain_one_import();
            if self.lost.is_some() {
                break;
            }
        }
        if let Some(error) = &self.import_failure {
            return Err(error.clone());
        }
        self.ensure_connected()
    }
    fn drain_imports(&mut self) -> Result<(), String> {
        while self.pending_imports > 0 {
            let _ = self.drain_one_import();
            if self.lost.is_some() {
                self.pending_imports = 0;
                break;
            }
        }
        if let Some(error) = &self.import_failure {
            return Err(error.clone());
        }
        self.ensure_connected()
    }
    /// Settle what a pipelined request must follow before it is sent: an in-flight bootstrap load, whose reply would
    /// otherwise be read as the request's, a pending begin-module, a submitted batch, and a recorded failure.
    fn settle_before_pipelined(&mut self) -> Result<(), String> {
        self.ensure_connected()?;
        if self.pending_bootstrap.is_some() || self.pending_begin_module.is_some() || !self.pending.is_empty() || self.deferred_failure.is_some() || self.import_failure.is_some() {
            self.finish_pending()?;
        }
        Ok(())
    }
    fn finish_bootstrap(&mut self) -> Result<(), String> {
        let Some(sections) = self.pending_bootstrap.take() else { return Ok(()) };
        self.answer()??;
        self.installed = sections;
        self.replayed = 0;
        self.registered.clear();
        Ok(())
    }
    fn finish_begin_module(&mut self) -> Result<(), String> {
        let Some(idx) = self.pending_begin_module.take() else { return Ok(()) };
        match self.answer() {
            Ok(Ok(_)) => {
                self.active_module = Some(idx);
                self.kept.begin_module();
                self.absent.clear();
                self.branch = None;
                self.revision = None;
                self.settled_begin_module = Some(Ok(()));
                Ok(())
            }
            Ok(Err(reason)) => {
                self.settled_begin_module = Some(Err(RequestError::Refused(reason.clone())));
                Err(reason)
            }
            Err(lost) => {
                self.settled_begin_module = Some(Err(RequestError::Irreversible(lost.clone())));
                Err(lost)
            }
        }
    }
    /// Lean code can catch a refusal, but a worker loss must reach process recovery.
    fn finish(&mut self) -> Result<(), String> {
        self.finish_pending().map_err(|error| {
            if self.lost.is_some() { panic!("{error}"); }
            error
        })
    }

    fn completed_through(&self) -> CheckId {
        CheckId(self.submitted - self.pending.len() as u64)
    }

    fn completed(&self, through: CheckId) -> bool {
        through.0 <= self.completed_through().0
    }

    /// Settle queued work for callers that handle a lost endpoint themselves.
    fn finish_pending(&mut self) -> Result<(), String> {
        self.finish_bootstrap()?;
        self.drain_imports()?;
        self.finish_begin_module()?;
        self.checks_through(CheckId(self.submitted), true).map(|_| ())
    }

    fn checks_through(&mut self, through: CheckId, wait: bool) -> Result<bool, String> {
        debug_assert!(through.0 <= self.submitted);
        while !self.completed(through) {
            if wait {
                self.receive_receipt(0)?;
            } else if !self.poll_accepted()? {
                break;
            }
            let PendingBatch { names, preliminary, receipt, layer, .. } = self.pending.pop_front().unwrap();
            let bytes = if receipt == Receipt::Details {
                // The detail reply will follow every receipt already requested on this
                // stream. Remember those receipts without publishing their layers early.
                for i in 0..self.pending.len() { self.receive_receipt(i)?; }
                self.request(&Request::CheckDetails);
                match self.answer()? {
                    Ok(bytes) => bytes,
                    Err(error) => {
                        // A caught query error must still fail the module. Drain this
                        // prefix even on failure so a subsequent rollback reads its reply.
                        if !self.kept.in_module() { return Err(error); }
                        let at = self.completed_through();
                        self.deferred_failure.get_or_insert(CheckFailure::Batch { at, reason: error });
                        continue;
                    }
                }
            } else {
                Vec::new()
            };
            self.incorporate(layer, names, preliminary, bytes)?;
        }
        match &self.deferred_failure {
            Some(CheckFailure::Batch { at, .. }) if at.0 > through.0 => Ok(self.completed(through)),
            Some(failure) => Err(failure.reason().to_owned()),
            None => Ok(self.completed(through)),
        }
    }

    /// The only unsolicited replies are short receipts. A split receipt stays
    /// in the buffer until a blocking finish. Asking for details would require
    /// waiting for every later check on this stream, so only a finish does so.
    fn poll_accepted(&mut self) -> Result<bool, String> {
        if self.pending[0].receipt == Receipt::Pending {
            self.ensure_connected()?;
            if self.output.buffer().is_empty() && !leap_sys::process::poll_read(self.fd, 0).unwrap_or(false) {
                return Ok(false);
            }
            let bytes = match self.output.fill_buf() {
                Ok([]) => return Err(self.retire("kernel worker closed before check receipt".into())),
                Ok(bytes) => bytes,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => return Ok(false),
                Err(e) => return Err(self.retire(format!("kernel worker read: {e}"))),
            };
            let mut cursor = bytes;
            let response = match bincode::deserialize_from(&mut cursor) {
                Ok(response) => response,
                Err(e) if matches!(&*e, bincode::ErrorKind::Io(io) if io.kind() == std::io::ErrorKind::UnexpectedEof) => return Ok(false),
                Err(e) => return Err(self.retire(format!("kernel worker read: {e}"))),
            };
            let used = bytes.len() - cursor.len();
            self.output.consume(used);
            let answer = self.read_done(response).map_err(|error| self.retire(error))?;
            self.record_receipt(0, answer)?;
        }
        Ok(self.pending[0].receipt == Receipt::Accepted)
    }

    fn receive_receipt(&mut self, i: usize) -> Result<(), String> {
        if self.pending[i].receipt != Receipt::Pending { return Ok(()); }
        let answer = self.answer()?;
        self.record_receipt(i, answer)
    }

    fn record_receipt(&mut self, i: usize, answer: Result<Vec<u8>, String>) -> Result<(), String> {
        self.pending[i].receipt = match answer {
            Ok(b) if b.is_empty() => Receipt::Accepted,
            Ok(b) if b == CHECK_DETAILS => Receipt::Details,
            _ => return Err(self.retire("invalid kernel check receipt".into())),
        };
        Ok(())
    }

    fn incorporate(&mut self, layer: u64, names: Vec<(Name, Option<Confirmed>, WireName)>, preliminary: Vec<Refusal>, bytes: Vec<u8>) -> Result<(), String> {
        let mut refused: Vec<Refusal> = if bytes.is_empty() { Vec::new() } else { bincode::deserialize(&bytes).map_err(|e| self.retire(format!("kernel refusals: {e}")))? };
        let rejected = !refused.is_empty() || !preliminary.is_empty();
        // The batch is a layer. A refused declaration without a replacement leaves the kernel nothing of its name.
        let mut layer_names = Vec::with_capacity(names.len());
        let mut layer_keys = Vec::new();
        for (n, k, wire) in names {
            layer_names.push(n);
            let failure = refused.iter().position(|r| r.name == wire);
            if let Some(k) = k {
                let fallback = failure.map(|i| refused[i].fallback);
                if let Some(fallback) = fallback
                    && let Confirmed::At(i) | Confirmed::Held(i) = k
                {
                    self.kept.fallbacks.insert(i, fallback);
                }
                if fallback == Some(Fallback::None) || self.kept.confirm(k) {
                    layer_keys.push(k);
                }
            } else if let Some(i) = failure && let Some(u) = self.kept.unresolved.iter_mut().find(|u| u.name == n) {
                u.refusal = Some(Box::new(refused.remove(i)));
            }
        }
        // A refusal changes the checked environment. An editor snapshot that
        // predicted a successful check cannot restore the pre-refusal bookkeeping.
        let id = if rejected { self.kept.alloc_layer_id() } else { layer };
        self.kept.push_identified_layer(id, layer_names, layer_keys);
        // Lean checks a definition or theorem's type before inspecting its
        // value. If that times out, the value's term fault was never reached.
        self.refused.extend(preliminary.into_iter().filter(|p| {
            p.fallback != Fallback::AtType || !refused.iter().any(|r| {
                r.name == p.name && r.report.as_ref().is_some_and(super::report::Report::exhausted)
            })
        }));
        self.refused.extend(refused);
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TentativeKind { Declaration, Decide, Proof, Realization }

#[derive(Clone)]
struct Unresolved {
    name: Name,
    checked_at: Option<usize>,
    constant: Option<Const>,
    kind: TentativeKind,
    /// The report and recovery form belong to the same tentative layer.
    /// Bind both at publication or discard both on rollback.
    refusal: Option<Box<Refusal>>,
}

/// O(1) checkpoint of the open module's kernel tentative stack and client-side bookkeeping at a command boundary.
#[derive(Clone)]
pub struct KernelCommandCheckpoint {
    depth: usize,
    prefix_hash: u64,
    env_len: usize,
    unresolved: Vec<Unresolved>,
    held: rustc_hash::FxHashMap<usize, Const>,
    fallbacks: FxHashMap<usize, Fallback>,
    preliminary_only: FxHashSet<usize>,
    parked: FxHashSet<Installation>,
    absent: FxHashSet<Name>,
    refused_before: rustc_hash::FxHashMap<Name, (String, Fallback, Option<Const>)>,
    branch: Option<crate::meta::BranchView>,
    revision: Option<usize>,
}

impl KernelCommandCheckpoint {
    pub(crate) fn empty(env_len: usize) -> Self {
        Self {
            depth: 0,
            prefix_hash: 0,
            env_len,
            unresolved: Vec::new(),
            held: Default::default(),
            fallbacks: Default::default(),
            preliminary_only: Default::default(),
            parked: Default::default(),
            absent: Default::default(),
            refused_before: Default::default(),
            branch: None,
            revision: None,
        }
    }
}

fn mix_layer_hash(prev: u64, id: u64) -> u64 {
    (prev.rotate_left(17) ^ id.wrapping_mul(0x9e37_79b9_7f4a_7c15)).wrapping_mul(0xbf58_476d_1ce4_e5b9)
}

/// The declarations the worker's kernel holds, as the elaborator's side knows them.
#[derive(Default)]
struct Kept {
    confirmed: FxHashSet<Confirmed>,
    /// Constants the kernel has that the elaborator's environment does not have yet: an inductive block's, a
    /// tentative batch's candidates until they are published, with the position the name had when they were checked
    /// and the exact checked constant.
    unresolved: Vec<Unresolved>,
    /// The axioms the kernel holds for installations of the module's environment, by their positions
    /// (`BuildKernel::hold`).
    held: rustc_hash::FxHashMap<usize, Const>,
    /// The fallback actually installed by the worker for a refused declaration, by installation position.
    fallbacks: FxHashMap<usize, Fallback>,
    /// A caught synchronous refusal with no kernel layer or module entry.
    preliminary_only: FxHashSet<usize>,
    /// What was confirmed since the module started, which a module rollback discards.
    module: Option<Vec<Confirmed>>,
    /// The open tentative layers, oldest first.
    tentative: Vec<Layer>,
    /// Monotonic identifier for tentative layers and layer mutations.
    next_layer_id: u64,
    /// Replay keys for proof groups whose allocation and declaration
    /// order differ. Each key belongs to an immutable installation.
    proof_order: FxHashMap<usize, (usize, usize)>,
    /// Retracted or deferred declarations, waiting for a view that selects their installation.
    parked: FxHashSet<Installation>,
}

/// A tentative layer: its declarations' names, what it confirmed, and its prefix hash over `0..=self`.
struct Layer {
    id: u64,
    prefix_hash: u64,
    names: Vec<Name>,
    keys: Vec<Confirmed>,
}

impl Kept {
    /// Whether `k` was not confirmed before.
    fn confirm(&mut self, k: Confirmed) -> bool {
        let new = self.confirmed.insert(k);
        if new && let Some(module) = &mut self.module { module.push(k); }
        new
    }
    /// Kernel queries observe the recovery axiom immediately. The owning
    /// command reports the refusal only after accepting the installation.
    fn tentative_rejections(&self) -> impl Iterator<Item = (&Const, Fallback)> {
        self.unresolved.iter().filter_map(|u| Some((u.constant.as_ref()?, u.refusal.as_ref()?.fallback)))
    }
    fn checked_replacement(&self, st: &mut Store, env: &Env, i: usize) -> Option<Option<Const>> {
        if self.preliminary_only.contains(&i) { return Some(None) }
        if let Some(fallback) = self.fallbacks.get(&i) {
            let c = env.at(st, i).clone();
            return Some(fallback.replacement(st, &c));
        }
        self.held.get(&i).filter(|_| self.confirmed.contains(&Confirmed::Held(i))).cloned().map(Some)
    }

    /// What a check of `c` confirms: the environment's constant at its name's position, the axiom held for that
    /// position, or the name the environment does not have; nothing for another constant of a name the environment
    /// has.
    fn key<'a>(&self, st: &'a Store, env: impl Into<Declarations<'a>>, c: &Const) -> Option<Confirmed> {
        let Some((i, indexed)) = env.into().get_indexed(st, c.name) else { return Some(Confirmed::Named(c.name)) };
        if same(st, indexed, c) {
            Some(Confirmed::At(i))
        } else if self.held.get(&i).is_some_and(|h| same(st, h, c)) {
            Some(Confirmed::Held(i))
        } else {
            None
        }
    }
    fn alloc_layer_id(&mut self) -> u64 {
        self.next_layer_id += 1;
        self.next_layer_id
    }

    fn push_layer(&mut self, names: Vec<Name>, keys: Vec<Confirmed>) {
        let id = self.alloc_layer_id();
        self.push_identified_layer(id, names, keys);
    }

    fn push_identified_layer(&mut self, id: u64, names: Vec<Name>, keys: Vec<Confirmed>) {
        let prev = self.tentative.last().map_or(0, |l| l.prefix_hash);
        let prefix_hash = mix_layer_hash(prev, id);
        self.tentative.push(Layer { id, prefix_hash, names, keys });
    }

    fn recompute_prefix_hashes(&mut self, from: usize) {
        let mut prev = if from == 0 { 0 } else { self.tentative[from - 1].prefix_hash };
        for layer in &mut self.tentative[from..] {
            layer.prefix_hash = mix_layer_hash(prev, layer.id);
            prev = layer.prefix_hash;
        }
    }

    /// Confirm `k` as part of the open layer that holds `n`.
    fn confirm_in_layer(&mut self, n: Name, k: Confirmed) {
        if self.confirm(k)
            && let Some(idx) = self.tentative.iter().position(|l| l.names.contains(&n))
        {
            self.tentative[idx].keys.push(k);
            let new_id = self.alloc_layer_id();
            self.tentative[idx].id = new_id;
            self.recompute_prefix_hashes(idx);
        }
    }
    fn bind(&mut self, entry: Unresolved, key: Confirmed, refused: &mut Vec<Refusal>) {
        if let Some(failure) = entry.refusal {
            let fallback = failure.fallback;
            refused.push(*failure);
            let (Confirmed::At(index) | Confirmed::Held(index)) = key else { unreachable!() };
            self.fallbacks.insert(index, fallback);
            if fallback == Fallback::None { return; }
        }
        self.confirm_in_layer(entry.name, key);
    }

    /// Confirm by position what the kernel has that the environment has added since it was checked, only when the
    /// published constant (or held axiom) matches the checked constant. Returns any names whose published constant
    /// differs from the checked one so the caller retracts their stale tentative layers.
    fn resolve<'a>(&mut self, st: &'a Store, env: impl Into<Declarations<'a>>, refused: &mut Vec<Refusal>) -> Vec<Name> {
        let env = env.into();
        let mut mismatched = Vec::new();
        for u in std::mem::take(&mut self.unresolved) {
            match env.get_indexed(st, u.name) {
                Some((i, indexed)) if Some(i) != u.checked_at => {
                    if let Some(checked) = &u.constant && self.held.get(&i).is_some_and(|h| same(st, h, checked)) {
                        self.bind(u, Confirmed::Held(i), refused);
                    } else if u.constant.as_ref().is_some_and(|checked| same(st, indexed, checked)) {
                        self.bind(u, Confirmed::At(i), refused);
                    } else {
                        mismatched.push(u.name);
                        self.unresolved.push(u);
                    }
                }
                _ => self.unresolved.push(u),
            }
        }
        mismatched
    }
    fn unchecked<'a, 'e>(&self, st: &'e Store, cs: &[&'a Const], env: impl Into<Declarations<'e>>) -> Vec<&'a Const> {
        let env = env.into();
        unchecked(cs, |c| self.key(st, env, c).is_some_and(|k| {
            self.confirmed.contains(&k) || matches!(k, Confirmed::At(i) | Confirmed::Held(i)
                if self.preliminary_only.contains(&i) || self.fallbacks.get(&i) == Some(&Fallback::None))
        }))
    }

    fn order_proof(&mut self, env: &Env, signature: usize, constants: &[Const]) {
        if constants.len() < 2 { return; }
        for (rank, c) in constants.iter().enumerate() {
            if let Some(i) = env.index_of(c.name) && i >= signature {
                self.proof_order.entry(i).or_insert((signature, rank));
            }
        }
    }

    fn with_parked<'c, 'e>(
        &self, st: &'e Store, env: Declarations<'e>, cs: &'c [&'e Const],
    ) -> std::borrow::Cow<'c, [&'e Const]> {
        if self.parked.is_empty() && env.branch.is_none() {
            return std::borrow::Cow::Borrowed(cs);
        }
        let mut pending: Vec<_> = cs.iter().filter_map(|&c| {
            if env.branch.is_some_and(|v| v.contains_key(&c.name)) {
                env.get_indexed(st, c.name).filter(|&(_, installed)| std::ptr::eq(c, installed)).map(|(_, c)| c)
            } else {
                Some(c)
            }
        }).collect();
        pending.extend(self.parked.iter().filter_map(|&Installation { name, index }| {
            (env.index_of(name) == Some(index)).then(|| env.env.at(st, index))
        }));
        pending.sort_by_key(|c| {
            let i = env.index_of(c.name).unwrap_or(usize::MAX);
            self.proof_order.get(&i).copied().unwrap_or((i, 0))
        });
        pending.dedup_by_key(|c| c.name);
        std::borrow::Cow::Owned(pending)
    }
    fn remove_replayed(&mut self, env: Declarations<'_>, cs: &[&Const]) {
        if !self.parked.is_empty() {
            for c in cs {
                if let Some(index) = env.index_of(c.name) {
                    self.parked.remove(&Installation { name: c.name, index });
                }
            }
        }
    }
    fn in_module(&self) -> bool {
        self.module.is_some()
    }
    fn begin_module(&mut self) {
        assert!(self.module.is_none());
        self.module = Some(Vec::new());
        self.unresolved.clear();
        self.tentative.clear();
        self.held.clear();
        self.fallbacks.clear();
        self.preliminary_only.clear();
        self.parked.clear();
        self.proof_order.clear();
    }
    fn commit_module(&mut self) {
        self.module.take().expect("active module");
        self.unresolved.clear();
        self.tentative.clear();
        self.held.clear();
        self.fallbacks.clear();
        self.preliminary_only.clear();
        self.parked.clear();
        self.proof_order.clear();
    }
    fn rollback_module(&mut self) {
        for k in self.module.take().expect("active module") { self.confirmed.remove(&k); }
        self.unresolved.clear();
        self.held.clear();
        self.fallbacks.clear();
        self.preliminary_only.clear();
        self.tentative.clear();
        self.parked.clear();
        self.proof_order.clear();
    }
    /// A batch the worker installed as a tentative layer: what the environment has is confirmed by position, the
    /// rest once it is published.
    fn add_layer<'a>(&mut self, st: &'a Store, env: impl Into<Declarations<'a>>, batch: &[&Const]) {
        self.add_layer_marked(st, env, batch, batch.len());
    }
    fn add_layer_marked<'a>(&mut self, st: &'a Store, env: impl Into<Declarations<'a>>, batch: &[&Const], pending_decide_from: usize) {
        let env = env.into();
        self.push_layer(batch.iter().map(|c| c.name).collect(), Vec::new());
        for (idx, &c) in batch.iter().enumerate() {
            match self.key(st, env, c) {
                Some(Confirmed::Named(_)) | None => self.unresolved.push(Unresolved {
                    name: c.name,
                    checked_at: env.index_of(c.name),
                    constant: Some(c.clone()),
                    kind: if idx >= pending_decide_from { TentativeKind::Decide } else { TentativeKind::Declaration },
                    refusal: None,
                }),
                Some(k) => self.confirm_in_layer(c.name, k),
            }
        }
    }
    /// The depth of the first open layer holding any of `names`.
    fn layer_holding(&self, names: &[Name]) -> Option<usize> {
        self.tentative.iter().position(|layer| layer.names.iter().any(|n| names.contains(n)))
    }
    /// Roll back the layers from `depth` on and return their published installations.
    fn retract(&mut self, env: &Env, depth: usize) -> Vec<Installation> {
        let mut keys = FxHashSet::default();
        let mut installations = Vec::new();
        let layers = self.tentative.drain(depth..);
        let mut names = FxHashSet::default();
        for layer in layers {
            names.extend(layer.names);
            keys.extend(layer.keys);
        }
        self.unresolved.retain(|u| !names.contains(&u.name));
        for key in &keys {
            self.confirmed.remove(key);
            if let Confirmed::At(index) | Confirmed::Held(index) = *key {
                // No kernel layer owns a missing declaration. Replaying a different
                // branch cannot give this installation another recovery budget.
                if self.fallbacks.get(&index) == Some(&Fallback::None) { continue }
                self.fallbacks.remove(&index);
                installations.push(Installation { name: env.name_at(index), index });
            }
        }
        if let Some(module) = &mut self.module { module.retain(|k| !keys.contains(k)); }
        installations
    }
    /// Roll back the layers from `depth` on, discarding their installations (caller restores `env` and bookkeeping).
    fn retract_discard(&mut self, depth: usize) {
        let mut keys = FxHashSet::default();
        let mut names = FxHashSet::default();
        for layer in self.tentative.drain(depth..) {
            names.extend(layer.names);
            keys.extend(layer.keys);
        }
        self.unresolved.retain(|u| !names.contains(&u.name));
        for key in &keys {
            self.confirmed.remove(key);
            if let Confirmed::At(index) | Confirmed::Held(index) = *key {
                self.fallbacks.remove(&index);
            }
        }
        if let Some(module) = &mut self.module { module.retain(|k| !keys.contains(k)); }
    }
    /// The open layers are part of the module now.
    fn settle(&mut self) {
        self.tentative.clear();
    }
}

/// Whether the worker makes its open layers part of the module before `request`: at the module's boundaries.
fn settles(request: &Request) -> bool {
    matches!(request, Request::RegisterModule { .. } | Request::RegisterModules(..) | Request::RegisterUnexposedDefs(..) | Request::ImportSection(..) | Request::ImportCachedSection(..)
        | Request::AllowPreexisting(..) | Request::WriteBootstrapImage(..) | Request::LoadBootstrapImage(..) | Request::LoadAndReplayBootstrap(..)
        | Request::LoadRootImage(..) | Request::NewRoot | Request::EnterRoot { .. } | Request::BeginModule(_) | Request::CommitModule(_) | Request::RollbackModule | Request::Fork(..)
        | Request::WriteImage(..) | Request::StartWriteImage(..) | Request::AwaitWriteImage(..) | Request::PublishFrozen | Request::Retire | Request::Quit)
}

/// Whether the constants `cs` or the terms `terms` declare or mention a name of `names`: a constant's name, the names
/// its kind carries, the names the kernel generates for an inductive type (its recursors, under the type's name), and
/// each constant and projected structure its type, value (through `env` for a theorem's lazy proof) and recursor rules
/// mention.
fn mentions_any(st: &Store, env: &Env, cs: &[&Const], terms: &[Expr], names: &FxHashSet<Name>) -> bool {
    let mut todo: Vec<Expr> = terms.to_vec();
    for c in cs {
        if names.contains(&c.name) {
            return true;
        }
        match &c.kind {
            Kind::Induct { all, ctors, .. }
                if all.iter().chain(ctors).any(|n| names.contains(n)) || names.iter().any(|&n| all.contains(&st.names.prefix(n))) => return true,
            Kind::Ctor { induct, .. } if names.contains(induct) => return true,
            Kind::Rec { all, rules, .. } => {
                if all.iter().chain(rules.iter().map(|r| &r.ctor)).any(|n| names.contains(n)) {
                    return true;
                }
                todo.extend(rules.iter().map(|r| r.rhs));
            }
            _ => {}
        }
        todo.push(c.ty);
        todo.extend(env.value(st, c));
    }
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.ex.get(e) {
            crate::expr::E::Const(n, _) if names.contains(&n) => return true,
            crate::expr::E::Proj(n, _, x) => {
                if names.contains(&n) {
                    return true;
                }
                todo.push(x);
            }
            crate::expr::E::App(a, b) | crate::expr::E::Lam(_, _, a, b) | crate::expr::E::Pi(_, _, a, b) => todo.extend([a, b]),
            crate::expr::E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            crate::expr::E::MData(_, x) => todo.push(x),
            _ => {}
        }
    }
    false
}

/// Keep unconfirmed declarations, retaining a whole inductive block when any of its members is needed by the
/// packet's binary encoding. A block already checked at its inductive command needs no second packet.
fn unchecked<'a>(cs: &[&'a Const], confirmed: impl Fn(&Const) -> bool) -> Vec<&'a Const> {
    let pending: Vec<_> = cs.iter().copied().filter(|c| !confirmed(c)).collect();
    if pending.iter().all(|c| !matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. })) {
        return pending;
    }
    let by_name: FxHashMap<_, _> = cs.iter().map(|&c| (c.name, c)).collect();
    let block = |c: &Const| match &c.kind {
        Kind::Induct { all, .. } | Kind::Rec { all, .. } => all.first().copied(),
        Kind::Ctor { induct, .. } => match by_name.get(induct).map(|c| &c.kind) {
            Some(Kind::Induct { all, .. }) => all.first().copied(),
            _ => Some(*induct),
        },
        _ => None,
    };
    let needed: FxHashSet<_> = pending.iter().filter_map(|c| block(c)).collect();
    cs.iter().copied().filter(|c| !confirmed(c) || block(c).is_some_and(|b| needed.contains(&b))).collect()
}

fn is_eof_err(err: &str) -> bool {
    err.contains("failed to fill whole buffer") || err.contains("unexpected end of file")
}

impl Drop for Worker {
    fn drop(&mut self) {
        // A panic ends the build: its retired workers end with it rather than wait for their sessions.
        for child in &mut self.retired {
            if std::thread::panicking() { let _ = child.kill(); }
            let _ = child.wait();
        }
        let cleanup_trust_log = |log: &Option<std::path::PathBuf>, owns: bool| {
            if owns && let Some(path) = log {
                remove_trust_log(path);
            }
        };
        if self.ended {
            cleanup_trust_log(&self.trust_log, self.owns_trust_log);
            return;
        }
        if let Some(child) = &mut self.child
            && child.try_wait().ok().flatten().is_some()
        {
            cleanup_trust_log(&self.trust_log, self.owns_trust_log);
            return;
        }
        let mut shutdown = || -> Result<(), String> {
            while self.pending_imports > 0 {
                self.pending_imports -= 1;
                match self.read_reply() {
                    Ok(Ok(_)) | Ok(Err(_)) => {}
                    Err(e) if is_eof_err(&e) => return Ok(()),
                    Err(e) => return Err(e),
                }
            }
            if self.pending_begin_module.take().is_some() {
                match self.read_reply() {
                    Ok(Ok(_)) | Ok(Err(_)) => {}
                    Err(e) if is_eof_err(&e) => return Ok(()),
                    Err(e) => return Err(e),
                }
            }
            while let Some(batch) = self.pending.pop_front() {
                if batch.receipt != Receipt::Pending { continue; }
                match self.read_reply() {
                    Ok(Ok(_)) | Ok(Err(_)) => {}
                    Err(e) if is_eof_err(&e) => return Ok(()),
                    Err(e) => return Err(e),
                }
            }
            send(&mut self.input, &Request::Quit)?;
            match self.read_reply() {
                Ok(Ok(_)) | Ok(Err(_)) => Ok(()),
                Err(e) if is_eof_err(&e) => Ok(()),
                Err(e) => Err(e),
            }
        };
        let failed = std::thread::panicking() || shutdown().is_err();
        if let Some(child) = &mut self.child {
            if failed && child.try_wait().ok().flatten().is_none() {
                let _ = child.kill();
            }
            let _ = child.wait();
        }
        cleanup_trust_log(&self.trust_log, self.owns_trust_log);
    }
}

fn decode(st: &mut Option<Store>, bytes: &[u8]) -> Vec<Const> {
    let (store, cs) = crate::ingest::read_module(st.take().expect("worker store"), bytes);
    *st = Some(store);
    cs
}

fn run(input: Box<dyn Read>, output: Box<dyn Write>) -> Result<(), String> {
    let (mut input, mut output) = (input, output);
    let base = {
        let mut host = HOST.lock().unwrap();
        new_slot(&mut host, false)
    };
    endpoint_thread(base);
    listen_for_cancels()?;
    listen_for_forks()?;
    if let Some(inherit_pid) = std::env::var("LEAP_KERNEL_INHERIT_PID").ok().and_then(|v| v.parse::<u32>().ok()) {
        inherit_trust_from(inherit_pid)?;
    }
    let mut endpoint = Endpoint::begin(EndpointId { pid: std::process::id(), slot: base.index, serial: 0 });
    // Every module the build imports arrives as a section, its dependencies' as their bootstrap sections. The process
    // ends with the worker on `Quit`/`Closed`, so the kernel is forgotten there; on `Retire` it is dropped before
    // waiting for active sessions so the retiring host does not retain dead mutable state beside its replacement.
    let mut kernel = Some(Kernel::empty(std::num::NonZeroUsize::MIN));
    // Retain declarations and handles beside the elaborator, without bootstrap value caches or freed pages.
    let k = kernel.as_mut().unwrap();
    k.input.flush().map_err(|e| e.to_string())?;
    release_checking_memory(k)?;
    // The base's input as the sessions start from it, frozen again once a request changed it.
    let mut frozen: Option<std::sync::Arc<leap_kernel::snapshot::Frozen>> = None;
    let _ = publish_frozen(kernel.as_mut().unwrap(), &mut frozen, &mut endpoint.changed, 0);
    send(&mut output, &endpoint.response(Ok(endpoint.id.bytes()), None, false))?;
    loop {
        match requests(kernel.as_mut().unwrap(), &mut input, &mut output, &mut endpoint, &mut frozen, process_trust())? {
            Stop::Fork(name, threads) => {
                let session = open_session(kernel.as_mut().unwrap(), &mut frozen, &mut endpoint.changed, endpoint.replayed_count, &name, threads);
                send(&mut output, &endpoint.response(session.map(|id| id.bytes()).map_err(RequestError::Refused), None, false))?;
            }
            Stop::StartWriteImage(path, sections) => {
                let res = start_write_image(kernel.as_mut().unwrap(), &mut frozen, &mut endpoint.changed, endpoint.replayed_count, endpoint.image.clone(), path, sections);
                send(&mut output, &endpoint.response(res.map(|()| Vec::new()).map_err(RequestError::Refused), None, false))?;
            }
            Stop::Quit => {
                *LATEST_FROZEN.lock().unwrap() = None;
                std::mem::forget(kernel);
                return send(&mut output, &endpoint.response(Ok(Vec::new()), None, true));
            }
            Stop::Retire => {
                BASE_RETIRING.store(true, std::sync::atomic::Ordering::Release);
                // Drop every idle session thread's queue sender immediately so dormant threads exit and release their
                // mimalloc thread-heaps while the retiring worker drains any lingering active sessions.
                {
                    let mut host = HOST.lock().unwrap();
                    let idle = std::mem::take(&mut host.idle);
                    for index in idle {
                        host.txs[index as usize] = None;
                        host.dormant.push(index);
                    }
                }
                *LATEST_FROZEN.lock().unwrap() = None;
                *ROOT_IMAGE_CACHE.lock().unwrap() = None;
                drop(frozen);
                drop(kernel);
                if let Some(map) = endpoint.image.as_deref() {
                    let _ = crate::expr::release_mmap_pages(map);
                }
                collect_pages();
                wait_sessions();
                *BASE_IMAGE.lock().unwrap() = None;
                if let Some(map) = endpoint.image.take() {
                    let _ = crate::expr::release_mmap_pages(&map);
                }
                return Ok(());
            }
            Stop::Closed => {
                std::mem::forget(kernel);
                return Ok(());
            }
        }
    }
}

/// An endpoint of the kernel process, as its client addresses it: the process, the endpoint's slot, and the serial of
/// the session it serves (0 for the base, which the process's client talks to on its pipes). A session serves one
/// client ([`Request::Fork`]) from the base's input as it was then; its slot serves later sessions once it ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointId {
    pid: u32,
    slot: u32,
    serial: u64,
}

impl EndpointId {
    fn bytes(&self) -> Vec<u8> {
        [&self.pid.to_le_bytes()[..], &self.slot.to_le_bytes(), &self.serial.to_le_bytes()].concat()
    }

    fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let bytes: [u8; 16] = bytes.try_into().map_err(|_| "a kernel endpoint's address".to_string())?;
        let word = |i: usize| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
        Ok(Self { pid: word(0), slot: word(4), serial: u64::from_le_bytes(bytes[8..].try_into().unwrap()) })
    }

    /// Cancel the endpoint's running check, if it still serves the same client; a session whose client has not
    /// connected yet ends.
    pub fn cancel(&self) {
        use std::os::linux::net::SocketAddrExt;
        let message = [&self.slot.to_le_bytes()[..], &self.serial.to_le_bytes()].concat();
        if let Ok(socket) = std::os::unix::net::UnixDatagram::unbound()
            && let Ok(address) = std::os::unix::net::SocketAddr::from_abstract_name(cancel_socket(self.pid))
        {
            let _ = socket.send_to_addr(&message, &address);
        }
    }

    /// The user and system CPU time of the endpoint's threads, in nanoseconds: its requests thread and its checking
    /// threads, over every client its slot served.
    pub fn cpu_times(&self) -> [u64; 2] {
        if !crate::instr::enabled() { return [0; 2]; }
        let name = endpoint_name(self.slot);
        // `USER_HZ`, in which `/proc` counts CPU time: 100 on Linux.
        const TICK: u64 = 10_000_000;
        let mut total = [0; 2];
        let Ok(tasks) = std::fs::read_dir(format!("/proc/{}/task", self.pid)) else { return total };
        for task in tasks.flatten() {
            let Ok(stat) = std::fs::read_to_string(task.path().join("stat")) else { continue };
            let Some((head, fields)) = stat.rsplit_once(") ") else { continue };
            if head.split_once('(').map(|(_, comm)| comm) != Some(name.as_str()) { continue; }
            // Fields 14 and 15, `utime` and `stime`, counted from field 3.
            let fields: Vec<&str> = fields.split_whitespace().collect();
            for (k, field) in [11, 12].into_iter().enumerate() {
                total[k] += fields.get(field).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0) * TICK;
            }
        }
        total
    }
}

/// The name of an endpoint's threads, by which its CPU time is read ([`EndpointId::cpu_times`]).
fn endpoint_name(slot: u32) -> String { format!("kernel-{slot}") }

/// The abstract datagram socket a kernel process takes cancellations at ([`EndpointId::cancel`]).
fn cancel_socket(pid: u32) -> String { format!("leap-kernel-cancel-{pid}") }

/// The abstract stream socket a kernel process takes non-blocking fork requests at ([`BuildKernel::fork_async`]).
fn fork_socket(pid: u32) -> String { format!("leap-kernel-fork-{pid}") }

const CTRL_FORK_FROZEN: u8 = 0;
const CTRL_OPEN_ROOT: u8 = 1;
const CTRL_EXPORT_TRUST: u8 = 2;
const CTRL_FORWARD_COMMIT: u8 = 4;

/// The base kernel's latest frozen snapshot and how many `ImportSection`s since `LoadBootstrapImage` it includes.
static LATEST_FROZEN: std::sync::Mutex<Option<(std::sync::Arc<leap_kernel::snapshot::Frozen>, usize)>> = std::sync::Mutex::new(None);

/// Weakly cached read-only mapping of the dependencies' bootstrap image so concurrent root sessions share one mmap
/// without pinning the mapping after the last root session closes.
static ROOT_IMAGE_CACHE: std::sync::Mutex<Option<(std::path::PathBuf, std::sync::Weak<memmap2::Mmap>)>> = std::sync::Mutex::new(None);

/// Weak handle to the base worker's mapped `kernel-*.image` so session threads can trim clean file-backed PTEs
/// during checks and when sessions finish.
static BASE_IMAGE: std::sync::Mutex<Option<std::sync::Weak<memmap2::Mmap>>> = std::sync::Mutex::new(None);
static BASE_RETIRING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static SESSIONS_SINCE_IMAGE_TRIM: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
const SESSION_TRIM_INTERVAL: u32 = 4;

fn trim_base_image() {
    let map = BASE_IMAGE.lock().unwrap().as_ref().and_then(std::sync::Weak::upgrade);
    if let Some(map) = map {
        let _ = crate::expr::release_mmap_pages(&map);
    }
}

const TRUST_TAG_STARTED: u8 = 1;
const TRUST_TAG_BEGUN: u8 = 2;
const TRUST_TAG_COMMITTED: u8 = 3;

/// Kernel-owned append-only trust journal so committed digests, begun modules, and `build_started` survive a killed
/// kernel worker restart and are shared with isolated `from_sources` kernel workers in the same build.
struct TrustLog {
    file: std::fs::File,
    read_offset: u64,
}

/// Create a private `0700` directory via `mkdtemp` and return the path to `trust.log` inside it.
fn create_trust_log_path() -> Result<std::path::PathBuf, String> {
    use std::os::unix::ffi::OsStrExt;
    static TRUST_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = TRUST_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let template = std::env::temp_dir().join(format!("leap-kernel-trust-{}-{seq}-XXXXXX", std::process::id()));
    let template_c = std::ffi::CString::new(template.as_os_str().as_bytes())
        .map_err(|e| format!("kernel trust log directory template: {e}"))?;
    let dir_c = leap_sys::fs::temp_dir(template_c)
        .map_err(|e| format!("create kernel trust log directory: {}", std::io::Error::from_raw_os_error(e)))?;
    let dir = std::path::PathBuf::from(std::ffi::OsStr::from_bytes(dir_c.as_bytes()));
    Ok(dir.join("trust.log"))
}

/// Remove a kernel-owned `trust.log` and its enclosing private directory.
fn remove_trust_log(path: &std::path::Path) {
    let _ = std::fs::remove_file(path);
    if let Some(dir) = path.parent() {
        let _ = std::fs::remove_dir(dir);
    }
}

impl TrustLog {
    fn open(path: &std::path::Path) -> Result<Self, String> {
        use std::os::unix::fs::OpenOptionsExt;
        let file = std::fs::OpenOptions::new()
            .create(true)
            .read(true)
            .append(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW)
            .open(path)
            .map_err(|e| format!("open kernel trust log {}: {e}", path.display()))?;
        Ok(Self { file, read_offset: 0 })
    }

    fn try_with_exclusive_lock<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<T, String> {
        loop {
            match self.file.lock() {
                Ok(()) => break,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("lock kernel trust log: {e}")),
            }
        }
        let res = f(self);
        let _ = self.file.unlock();
        res
    }

    fn try_with_shared_lock<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, String>) -> Result<T, String> {
        loop {
            match self.file.lock_shared() {
                Ok(()) => break,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("lock kernel trust log: {e}")),
            }
        }
        let res = f(self);
        let _ = self.file.unlock();
        res
    }

    /// Append `record` atomically while holding the exclusive lock, rolling back any short write
    /// with `set_len` so a failed write cannot leave a torn record hiding later markers.
    fn try_append_atomic(&mut self, record: &[u8]) -> Result<(), String> {
        let prev_len = self.file.metadata()
            .map_err(|e| format!("stat kernel trust log: {e}"))?
            .len();
        if let Err(e) = self.file.write_all(record) {
            if let Err(se) = self.file.set_len(prev_len) {
                return Err(format!("write kernel trust log: {e} (rollback set_len failed: {se})"));
            }
            return Err(format!("write kernel trust log: {e}"));
        }
        self.read_offset = prev_len + record.len() as u64;
        Ok(())
    }

    fn try_sync(
        &mut self,
        build_started: &mut bool,
        begun: &mut rustc_hash::FxHashSet<u32>,
        committed: &mut rustc_hash::FxHashSet<(u32, crate::artifact::Hash)>,
    ) -> Result<(), String> {
        use std::os::unix::fs::FileExt;
        let mut data = Vec::new();
        let mut buf = [0u8; 4096];
        let mut pos = self.read_offset;
        loop {
            match self.file.read_at(&mut buf, pos) {
                Ok(0) => break,
                Ok(n) => {
                    data.extend_from_slice(&buf[..n]);
                    pos += n as u64;
                }
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("read kernel trust log: {e}")),
            }
        }
        let mut i = 0usize;
        let mut next_started = *build_started;
        let mut new_begun = Vec::new();
        let mut new_committed = Vec::new();
        while i < data.len() {
            match data[i] {
                TRUST_TAG_STARTED => {
                    next_started = true;
                    i += 1;
                }
                TRUST_TAG_BEGUN => {
                    if i + 5 > data.len() {
                        return Err("truncated BEGUN record in kernel trust log".into());
                    }
                    let idx = u32::from_le_bytes(data[i + 1..i + 5].try_into().unwrap());
                    new_begun.push(idx);
                    i += 5;
                }
                TRUST_TAG_COMMITTED => {
                    if i + 37 > data.len() {
                        return Err("truncated COMMITTED record in kernel trust log".into());
                    }
                    let idx = u32::from_le_bytes(data[i + 1..i + 5].try_into().unwrap());
                    let hash: crate::artifact::Hash = data[i + 5..i + 37].try_into().unwrap();
                    new_committed.push((idx, hash));
                    i += 37;
                }
                tag => return Err(format!("corrupt tag {tag:#x} in kernel trust log")),
            }
        }
        *build_started = next_started;
        begun.extend(new_begun);
        committed.extend(new_committed);
        self.read_offset += i as u64;
        Ok(())
    }
}

/// Per-kernel-process trust state enforcing that build modules imported after elaboration begins were actually
/// committed by a kernel process in this build (preserved across restages and killed-kernel restarts).
struct TrustState {
    build_started: bool,
    begun: rustc_hash::FxHashSet<u32>,
    committed: rustc_hash::FxHashSet<(u32, crate::artifact::Hash)>,
    /// The user cache's artifacts, whose sections a build imports without checking them again: a run's read-only home
    /// cache (`lean_meta::cache_base_dir`) when it has one, never the run's own cache, which the project can write.
    cache_artifacts_dir: std::path::PathBuf,
    /// Prebuilt workspace artifact store trusted by an `lsp-template` kernel worker across forked file sessions.
    trusted_store: Option<std::path::PathBuf>,
    log: Option<TrustLog>,
    /// Successor kernel worker `(pid, secret_token)` registered during restage handoff; late commits from lingering
    /// sessions on this retiring worker are forwarded directly to it before replying to the lane.
    successor: Option<(u32, [u8; 16])>,
    /// Secret token this worker generated when inheriting from its predecessor, authenticating `CTRL_FORWARD_COMMIT`.
    inherit_token: Option<[u8; 16]>,
}

impl TrustState {
    fn new() -> Self {
        let root = crate::elab::lean_meta::cache_base_dir().unwrap_or_else(crate::elab::lean_meta::cache_dir);
        let dir = root.join("artifacts");
        let cache_artifacts_dir = std::fs::canonicalize(&dir).unwrap_or(dir);
        Self {
            build_started: false,
            begun: Default::default(),
            committed: Default::default(),
            cache_artifacts_dir,
            trusted_store: None,
            log: None,
            successor: None,
            inherit_token: None,
        }
    }

    fn with_log(path: &std::path::Path) -> Result<Self, String> {
        let mut state = Self::new();
        state.log = Some(TrustLog::open(path)?);
        state.try_sync_from_log()?;
        Ok(state)
    }

    fn from_env() -> Self {
        let mut state = match std::env::var_os("LEAP_KERNEL_TRUST_LOG") {
            Some(path) => Self::with_log(std::path::Path::new(&path))
                .unwrap_or_else(|e| panic!("{e}")),
            None => Self::new(),
        };
        if let Some(store) = std::env::var_os("LEAP_KERNEL_TRUSTED_STORE") {
            let dir = std::path::PathBuf::from(store);
            state.trusted_store = Some(std::fs::canonicalize(&dir).unwrap_or(dir));
        }
        state
    }

    fn try_sync_from_log(&mut self) -> Result<(), String> {
        if let Some(mut log) = self.log.take() {
            let res = log.try_with_shared_lock(|log| {
                log.try_sync(&mut self.build_started, &mut self.begun, &mut self.committed)
            });
            self.log = Some(log);
            res
        } else {
            Ok(())
        }
    }

    fn mark_started(&mut self) -> Result<(), String> {
        if !self.build_started {
            if let Some(mut log) = self.log.take() {
                let res = log.try_with_exclusive_lock(|log| {
                    log.try_sync(&mut self.build_started, &mut self.begun, &mut self.committed)?;
                    if !self.build_started {
                        log.try_append_atomic(&[TRUST_TAG_STARTED])?;
                    }
                    Ok(())
                });
                self.log = Some(log);
                res?;
            }
            self.build_started = true;
        }
        Ok(())
    }

    /// Atomically verify across processes that elaboration has not started and publish all
    /// bootstrap-replayed sections to the shared trust log under its exclusive file lock.
    /// Local `committed` state is updated only after the journal append succeeds.
    fn commit_bootstrap_sections<P>(&mut self, sections: &[(NativeModule<P>, SectionAt)]) -> Result<(), String> {
        let mut pending: Vec<(u32, crate::artifact::Hash)> = Vec::new();
        if let Some(mut log) = self.log.take() {
            let res = log.try_with_exclusive_lock(|log| {
                log.try_sync(&mut self.build_started, &mut self.begun, &mut self.committed)?;
                if self.build_started {
                    return Err("LoadAndReplayBootstrap raced with elaboration start".into());
                }
                let mut seen = rustc_hash::FxHashSet::default();
                let mut batch = Vec::with_capacity(sections.len() * 37);
                for (m, at) in sections {
                    let entry = (m.index, at.hash);
                    if !self.committed.contains(&entry) && seen.insert(entry) {
                        pending.push(entry);
                        batch.push(TRUST_TAG_COMMITTED);
                        batch.extend_from_slice(&m.index.to_le_bytes());
                        batch.extend_from_slice(&at.hash);
                    }
                }
                if !batch.is_empty() {
                    log.try_append_atomic(&batch)?;
                }
                Ok(())
            });
            self.log = Some(log);
            res?;
        } else {
            if self.build_started {
                return Err("LoadAndReplayBootstrap raced with elaboration start".into());
            }
            for (m, at) in sections {
                pending.push((m.index, at.hash));
            }
        }
        self.committed.extend(pending);
        Ok(())
    }

    fn mark_begun(&mut self, idx: u32) -> Result<(), String> {
        if let Some(mut log) = self.log.take() {
            let res = log.try_with_exclusive_lock(|log| {
                log.try_sync(&mut self.build_started, &mut self.begun, &mut self.committed)?;
                let mut rec = Vec::with_capacity(6);
                if !self.build_started {
                    rec.push(TRUST_TAG_STARTED);
                }
                if !self.begun.contains(&idx) {
                    rec.push(TRUST_TAG_BEGUN);
                    rec.extend_from_slice(&idx.to_le_bytes());
                }
                if !rec.is_empty() {
                    log.try_append_atomic(&rec)?;
                }
                Ok(())
            });
            self.log = Some(log);
            res?;
        }
        self.build_started = true;
        self.begun.insert(idx);
        Ok(())
    }

    fn mark_committed(&mut self, idx: u32, hash: crate::artifact::Hash) -> Result<(), String> {
        if !self.committed.contains(&(idx, hash)) {
            if let Some(mut log) = self.log.take() {
                let res = log.try_with_exclusive_lock(|log| {
                    log.try_sync(&mut self.build_started, &mut self.begun, &mut self.committed)?;
                    if !self.committed.contains(&(idx, hash)) {
                        let mut rec = [0u8; 37];
                        rec[0] = TRUST_TAG_COMMITTED;
                        rec[1..5].copy_from_slice(&idx.to_le_bytes());
                        rec[5..37].copy_from_slice(&hash);
                        log.try_append_atomic(&rec)?;
                    }
                    Ok(())
                });
                self.log = Some(log);
                res?;
            }
            self.committed.insert((idx, hash));
        }
        Ok(())
    }

    fn is_in_user_cache(&self, path: &std::path::Path) -> bool {
        let Ok(canon) = std::fs::canonicalize(path) else { return false };
        let base = std::fs::canonicalize(&self.cache_artifacts_dir).unwrap_or_else(|_| self.cache_artifacts_dir.clone());
        canon.starts_with(&base)
    }

    fn is_in_trusted_store(&self, path: &std::path::Path) -> bool {
        let Some(store) = &self.trusted_store else { return false };
        let Ok(canon) = std::fs::canonicalize(path) else { return false };
        let base = std::fs::canonicalize(store).unwrap_or_else(|_| store.clone());
        canon.starts_with(&base)
    }
}

#[cfg(test)]
thread_local! {
    static IMPORT_FAILURE: std::cell::Cell<Option<leap_kernel::error::Error>> = const { std::cell::Cell::new(None) };
    static LOAD_REPLAY_BEFORE_COMMIT_HOOK: std::cell::RefCell<Option<Box<dyn FnOnce()>>> = const { std::cell::RefCell::new(None) };
}

fn process_trust() -> &'static std::sync::Mutex<TrustState> {
    static TRUST: std::sync::OnceLock<std::sync::Mutex<TrustState>> = std::sync::OnceLock::new();
    TRUST.get_or_init(|| std::sync::Mutex::new(TrustState::from_env()))
}

fn random_token() -> Result<[u8; 16], String> {
    let mut token = [0u8; 16];
    let mut f = std::fs::File::open("/dev/urandom").map_err(|e| format!("open /dev/urandom: {e}"))?;
    f.read_exact(&mut token).map_err(|e| format!("read /dev/urandom: {e}"))?;
    Ok(token)
}

fn inherit_trust_from(old_pid: u32) -> Result<(), String> {
    use std::os::linux::net::SocketAddrExt;
    let token = random_token()?;
    {
        let mut t = process_trust().lock().unwrap();
        t.inherit_token = Some(token);
    }
    let addr = std::os::unix::net::SocketAddr::from_abstract_name(fork_socket(old_pid))
        .map_err(|e| e.to_string())?;
    let mut stream = std::os::unix::net::UnixStream::connect_addr(&addr)
        .map_err(|e| format!("inherit kernel trust from {old_pid}: {e}"))?;
    let my_pid = std::process::id();
    stream.write_all(&[CTRL_EXPORT_TRUST]).map_err(|e| e.to_string())?;
    stream.write_all(&my_pid.to_le_bytes()).map_err(|e| e.to_string())?;
    stream.write_all(&token).map_err(|e| e.to_string())?;
    stream.flush().map_err(|e| e.to_string())?;
    let mut tag = [0u8; 1];
    stream.read_exact(&mut tag).map_err(|e| format!("inherit trust read: {e}"))?;
    if tag[0] != 0 {
        let mut len_buf = [0u8; 4];
        stream.read_exact(&mut len_buf).map_err(|e| e.to_string())?;
        let mut err = vec![0u8; u32::from_le_bytes(len_buf) as usize];
        stream.read_exact(&mut err).map_err(|e| e.to_string())?;
        return Err(String::from_utf8_lossy(&err).into_owned());
    }
    let mut started = [0u8; 1];
    stream.read_exact(&mut started).map_err(|e| e.to_string())?;
    let mut n_buf = [0u8; 8];
    stream.read_exact(&mut n_buf).map_err(|e| e.to_string())?;
    let begun_len = u64::from_le_bytes(n_buf) as usize;
    let mut begun = Vec::with_capacity(begun_len);
    for _ in 0..begun_len {
        let mut b = [0u8; 4];
        stream.read_exact(&mut b).map_err(|e| e.to_string())?;
        begun.push(u32::from_le_bytes(b));
    }
    stream.read_exact(&mut n_buf).map_err(|e| e.to_string())?;
    let comm_len = u64::from_le_bytes(n_buf) as usize;
    let mut committed = Vec::with_capacity(comm_len);
    for _ in 0..comm_len {
        let mut entry = [0u8; 36];
        stream.read_exact(&mut entry).map_err(|e| e.to_string())?;
        let idx = u32::from_le_bytes(entry[..4].try_into().unwrap());
        let hash: crate::artifact::Hash = entry[4..36].try_into().unwrap();
        committed.push((idx, hash));
    }
    let mut t = process_trust().lock().unwrap();
    if started[0] != 0 {
        t.mark_started()?;
    }
    for b in begun {
        t.mark_begun(b)?;
    }
    for (idx, hash) in committed {
        t.mark_committed(idx, hash)?;
    }
    Ok(())
}

fn forward_commit_to_successor(succ_pid: u32, token: [u8; 16], index: u32, hash: crate::artifact::Hash) -> Result<(), String> {
    use std::os::linux::net::SocketAddrExt;
    let addr = std::os::unix::net::SocketAddr::from_abstract_name(fork_socket(succ_pid))
        .map_err(|e| e.to_string())?;
    let mut stream = std::os::unix::net::UnixStream::connect_addr(&addr)
        .map_err(|e| format!("forward commit to successor kernel {succ_pid}: {e}"))?;
    let mut msg = [0u8; 1 + 16 + 4 + 32];
    msg[0] = CTRL_FORWARD_COMMIT;
    msg[1..17].copy_from_slice(&token);
    msg[17..21].copy_from_slice(&index.to_le_bytes());
    msg[21..53].copy_from_slice(&hash);
    stream.write_all(&msg).map_err(|e| e.to_string())?;
    stream.flush().map_err(|e| e.to_string())?;
    let mut ack = [0u8; 1];
    stream.read_exact(&mut ack).map_err(|e| e.to_string())?;
    if ack[0] != 0 {
        return Err("successor kernel rejected forwarded commit".into());
    }
    Ok(())
}

/// A thread that serves one endpoint after another: the base's, or sessions'.
struct Slot {
    index: u32,
    /// Whether the client cancelled the running check (`Limits`).
    cancel: std::sync::atomic::AtomicBool,
    /// The serial of the session the slot serves, and the socket its thread waits at until the session's client
    /// connects.
    session: std::sync::Mutex<(u64, Option<String>)>,
    /// Whether this slot serves sessions rather than the base endpoint.
    is_session: bool,
    /// Checking threads for inputs served by this slot: shared across sessions when instruction profiling is off so
    /// idle per-slot checker pools do not pin cross-thread-freed mimalloc pages, or per-slot when profiling is on.
    checkers: leap_kernel::parse::Checkers,
}

/// A session handed to its slot's thread: its client's socket, the input it starts from, and its address.
struct Session {
    listener: std::os::unix::net::UnixListener,
    frozen: Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>,
    id: EndpointId,
    threads: std::num::NonZeroUsize,
}

/// How long an idle session thread stays parked for fast reuse before exiting so mimalloc reclaims its thread-heap.
const SESSION_IDLE_TIMEOUT: std::time::Duration = std::time::Duration::from_millis(500);

/// Shared checking thread pool for all session slots when per-slot perf instruction counters are disabled.
static SESSION_CHECKERS: std::sync::OnceLock<leap_kernel::parse::Checkers> = std::sync::OnceLock::new();

/// The kernel process's slots, the live idle session threads, the dormant slots whose threads exited, and the active
/// session count.
struct Host {
    slots: Vec<&'static Slot>,
    /// Queue senders for each slot (`Some` while a session thread is alive for that slot, `None` for base/dormant).
    txs: Vec<Option<std::sync::mpsc::Sender<Session>>>,
    /// Slot indices with a live session thread waiting for work.
    idle: Vec<u32>,
    /// Existing session slot indices whose OS thread exited on idle timeout or worker retirement.
    dormant: Vec<u32>,
    live: usize,
    serial: u64,
}

static HOST: std::sync::Mutex<Host> = std::sync::Mutex::new(Host {
    slots: Vec::new(),
    txs: Vec::new(),
    idle: Vec::new(),
    dormant: Vec::new(),
    live: 0,
    serial: 0,
});
/// Notified whenever a session ends.
static ENDED: std::sync::Condvar = std::sync::Condvar::new();

thread_local! {
    /// The slot this thread serves.
    static SLOT: std::cell::Cell<Option<&'static Slot>> = const { std::cell::Cell::new(None) };
}

fn slot_checkers(index: u32, is_session: bool) -> leap_kernel::parse::Checkers {
    if is_session && !crate::instr::enabled() {
        SESSION_CHECKERS.get_or_init(|| leap_kernel::parse::checker_pool("kernel-check".into())).clone()
    } else {
        leap_kernel::parse::checker_pool(endpoint_name(index))
    }
}

fn new_slot(host: &mut Host, is_session: bool) -> &'static Slot {
    let index = host.slots.len() as u32;
    let slot: &'static Slot = Box::leak(Box::new(Slot {
        index,
        cancel: std::sync::atomic::AtomicBool::new(false),
        session: std::sync::Mutex::new((0, None)),
        is_session,
        checkers: slot_checkers(index, is_session),
    }));
    host.slots.push(slot);
    host.txs.push(None);
    slot
}

/// Make the calling thread `slot`'s.
fn endpoint_thread(slot: &'static Slot) {
    SLOT.set(Some(slot));
}

/// The flag that cancels the calling endpoint thread's running check.
fn cancel_flag() -> &'static std::sync::atomic::AtomicBool {
    &SLOT.get().expect("a kernel endpoint's thread").cancel
}

/// Whether the calling thread serves a session, rather than the base.
fn in_session() -> bool {
    SLOT.get().is_some_and(|slot| slot.is_session)
}

/// Take cancellations ([`EndpointId::cancel`]) on a thread of their own.
fn listen_for_cancels() -> Result<(), String> {
    use std::os::linux::net::SocketAddrExt;
    let name = cancel_socket(std::process::id());
    let address = std::os::unix::net::SocketAddr::from_abstract_name(&name).map_err(|e| e.to_string())?;
    let socket = std::os::unix::net::UnixDatagram::bind_addr(&address).map_err(|e| format!("{name}: {e}"))?;
    leap_sys::process::enable_dgram_passcred(&socket).map_err(|e| format!("{name}: passcred: {e}"))?;
    std::thread::Builder::new().name("kernel-cancel".into()).spawn(move || {
        let mut message = [0u8; 12];
        loop {
            match leap_sys::process::recv_same_uid_dgram(&socket, &mut message) {
                Ok(Some(12)) => {}
                Ok(_) => continue,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => return,
            }
            let index = u32::from_le_bytes(message[..4].try_into().unwrap());
            let serial = u64::from_le_bytes(message[4..].try_into().unwrap());
            let Some(slot) = HOST.lock().unwrap().slots.get(index as usize).copied() else { continue };
            let session = slot.session.lock().unwrap();
            if session.0 != serial { continue; }
            slot.cancel.store(true, std::sync::atomic::Ordering::Relaxed);
            // A session still waiting for its client takes this connection and ends with it at once.
            if let Some(name) = &session.1
                && let Ok(address) = std::os::unix::net::SocketAddr::from_abstract_name(name)
            {
                let _ = std::os::unix::net::UnixStream::connect_addr(&address);
            }
        }
    }).map(drop).map_err(|e| format!("start the kernel's cancellation thread: {e}"))
}

fn publish_frozen(
    kernel: &mut Kernel,
    frozen: &mut Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>,
    changed: &mut bool,
    replayed_count: usize,
) -> Result<(), String> {
    let threads = std::num::NonZeroUsize::MIN;
    let input = std::mem::replace(&mut kernel.input, leap_kernel::parse::Input::new(threads));
    match leap_kernel::snapshot::freeze(input) {
        Ok(f) => {
            // Release previous `Arc<Frozen>` references before thawing so old and new frozen overlays do not overlap.
            let old_latest = LATEST_FROZEN.lock().unwrap().replace((f.clone(), replayed_count));
            drop(old_latest);
            let old_frozen = frozen.replace(f);
            drop(old_frozen);
            kernel.input = leap_kernel::snapshot::thaw(frozen.as_ref().unwrap(), threads);
            kernel.to = super::ToKernel::new();
            *changed = false;
            Ok(())
        }
        Err((error, input)) => {
            kernel.input = input;
            Err(format!("freeze the kernel for a session: {error}"))
        }
    }
}

fn open_session_slot(frozen: Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>, name: &str, threads: usize) -> Result<EndpointId, String> {
    use std::os::linux::net::SocketAddrExt;
    let address = std::os::unix::net::SocketAddr::from_abstract_name(name).map_err(|e| e.to_string())?;
    let listener = std::os::unix::net::UnixListener::bind_addr(&address).map_err(|e| format!("{name}: {e}"))?;
    let mut host = HOST.lock().unwrap();
    // Prefer the lowest-indexed live idle slot, then the lowest-indexed dormant slot, before allocating a new slot so
    // session threads and per-slot checker pools (when profiling is enabled) stay concentrated on the lowest indices.
    let (slot, tx) = if let Some((pos, _)) = host.idle.iter().enumerate().min_by_key(|&(_, &idx)| idx) {
        let index = host.idle.swap_remove(pos);
        let slot = host.slots[index as usize];
        let tx = host.txs[index as usize].as_ref().expect("an idle session slot's sender").clone();
        (slot, tx)
    } else if let Some((pos, _)) = host.dormant.iter().enumerate().min_by_key(|&(_, &idx)| idx) {
        let index = host.dormant.swap_remove(pos);
        let slot = host.slots[index as usize];
        match spawn_session_thread(slot) {
            Ok(tx) => {
                host.txs[index as usize] = Some(tx.clone());
                (slot, tx)
            }
            Err(e) => {
                host.dormant.push(index);
                return Err(e);
            }
        }
    } else {
        let slot = new_slot(&mut host, true);
        match spawn_session_thread(slot) {
            Ok(tx) => {
                host.txs[slot.index as usize] = Some(tx.clone());
                (slot, tx)
            }
            Err(e) => {
                host.dormant.push(slot.index);
                return Err(e);
            }
        }
    };
    host.serial += 1;
    let id = EndpointId { pid: std::process::id(), slot: slot.index, serial: host.serial };
    *slot.session.lock().unwrap() = (id.serial, Some(name.to_owned()));
    slot.cancel.store(false, std::sync::atomic::Ordering::Relaxed);
    host.live += 1;
    let threads = std::num::NonZeroUsize::new(threads.max(1)).unwrap();
    let session = Session { listener, frozen, id, threads };
    if tx.send(session).is_err() {
        *slot.session.lock().unwrap() = (0, None);
        host.txs[slot.index as usize] = None;
        host.dormant.push(slot.index);
        host.live -= 1;
        ENDED.notify_all();
        return Err("a kernel session thread ended".to_string());
    }
    Ok(id)
}

fn open_session_from_frozen(frozen: std::sync::Arc<leap_kernel::snapshot::Frozen>, name: &str, threads: usize) -> Result<EndpointId, String> {
    open_session_slot(Some(frozen), name, threads)
}

fn write_ctrl_err(stream: &mut std::os::unix::net::UnixStream, msg: &str) {
    let b = msg.as_bytes();
    let _ = stream.write_all(&[1u8]);
    let _ = stream.write_all(&(b.len() as u32).to_le_bytes());
    let _ = stream.write_all(b);
}

/// Serve control requests on `fork_socket(pid)`: non-blocking module session forks (`CTRL_FORK_FROZEN`), import-root
/// sessions (`CTRL_OPEN_ROOT`), and kernel-to-kernel trust handoff across restages (`CTRL_EXPORT_TRUST` /
/// `CTRL_FORWARD_COMMIT`).
fn listen_for_forks() -> Result<(), String> {
    use std::os::linux::net::SocketAddrExt;
    let name = fork_socket(std::process::id());
    let address = std::os::unix::net::SocketAddr::from_abstract_name(&name).map_err(|e| e.to_string())?;
    let listener = std::os::unix::net::UnixListener::bind_addr(&address).map_err(|e| format!("{name}: {e}"))?;
    std::thread::Builder::new().name("kernel-forker".into()).spawn(move || {
        for conn in listener.incoming() {
            let Ok(mut stream) = conn else { continue };
            if !leap_sys::process::peer_is_self_uid(&stream).unwrap_or(false) {
                continue;
            }
            let mut op = [0u8; 1];
            if stream.read_exact(&mut op).is_err() { continue; }
            match op[0] {
                CTRL_FORK_FROZEN => {
                    let mut len_buf = [0u8; 4];
                    if stream.read_exact(&mut len_buf).is_err() { continue; }
                    let mut name_buf = vec![0u8; u32::from_le_bytes(len_buf) as usize];
                    if stream.read_exact(&mut name_buf).is_err() { continue; }
                    let mut threads_buf = [0u8; 4];
                    if stream.read_exact(&mut threads_buf).is_err() { continue; }
                    let threads = (u32::from_le_bytes(threads_buf) as usize).max(1);
                    let res = String::from_utf8(name_buf)
                        .map_err(|e| format!("kernel fork name: {e}"))
                        .and_then(|sock_name| {
                            let snap = LATEST_FROZEN.lock().unwrap().clone()
                                .ok_or_else(|| "kernel worker has no frozen snapshot".to_string())?;
                            process_trust().lock().unwrap().mark_started()?;
                            let id = open_session_from_frozen(snap.0, &sock_name, threads)?;
                            Ok((id, snap.1))
                        });
                    match res {
                        Ok((id, count)) => {
                            let mut reply = [0u8; 25];
                            reply[0] = 0;
                            reply[1..17].copy_from_slice(&id.bytes());
                            reply[17..25].copy_from_slice(&(count as u64).to_le_bytes());
                            let _ = stream.write_all(&reply);
                        }
                        Err(msg) => write_ctrl_err(&mut stream, &msg),
                    }
                }
                CTRL_OPEN_ROOT => {
                    let mut len_buf = [0u8; 4];
                    if stream.read_exact(&mut len_buf).is_err() { continue; }
                    let mut name_buf = vec![0u8; u32::from_le_bytes(len_buf) as usize];
                    if stream.read_exact(&mut name_buf).is_err() { continue; }
                    let res = String::from_utf8(name_buf)
                        .map_err(|e| format!("kernel root name: {e}"))
                        .and_then(|sock_name| open_session_slot(None, &sock_name, 1));
                    match res {
                        Ok(id) => {
                            let mut reply = [0u8; 17];
                            reply[0] = 0;
                            reply[1..17].copy_from_slice(&id.bytes());
                            let _ = stream.write_all(&reply);
                        }
                        Err(msg) => write_ctrl_err(&mut stream, &msg),
                    }
                }
                CTRL_EXPORT_TRUST => {
                    let mut req = [0u8; 20];
                    if stream.read_exact(&mut req).is_err() { continue; }
                    let succ_pid = u32::from_le_bytes(req[..4].try_into().unwrap());
                    let token: [u8; 16] = req[4..20].try_into().unwrap();
                    let snapshot = {
                        let mut t = process_trust().lock().unwrap();
                        if t.successor.is_some() {
                            Err("kernel trust already exported to a successor".to_string())
                        } else {
                            t.successor = Some((succ_pid, token));
                            Ok((t.build_started, t.begun.iter().copied().collect::<Vec<_>>(), t.committed.iter().copied().collect::<Vec<_>>()))
                        }
                    };
                    match snapshot {
                        Ok((started, begun, committed)) => {
                            let mut out = Vec::with_capacity(1 + 1 + 8 + begun.len() * 4 + 8 + committed.len() * 36);
                            out.push(0);
                            out.push(u8::from(started));
                            out.extend_from_slice(&(begun.len() as u64).to_le_bytes());
                            for b in begun { out.extend_from_slice(&b.to_le_bytes()); }
                            out.extend_from_slice(&(committed.len() as u64).to_le_bytes());
                            for (idx, hash) in committed {
                                out.extend_from_slice(&idx.to_le_bytes());
                                out.extend_from_slice(&hash);
                            }
                            let _ = stream.write_all(&out);
                        }
                        Err(msg) => write_ctrl_err(&mut stream, &msg),
                    }
                }
                CTRL_FORWARD_COMMIT => {
                    let mut req = [0u8; 52];
                    if stream.read_exact(&mut req).is_err() { continue; }
                    let token: [u8; 16] = req[..16].try_into().unwrap();
                    let idx = u32::from_le_bytes(req[16..20].try_into().unwrap());
                    let hash: crate::artifact::Hash = req[20..52].try_into().unwrap();
                    let ok = {
                        let mut t = process_trust().lock().unwrap();
                        if t.inherit_token == Some(token) {
                            t.mark_committed(idx, hash).is_ok()
                        } else {
                            false
                        }
                    };
                    let _ = stream.write_all(&[if ok { 0 } else { 1 }]);
                }
                _ => {}
            }
            let _ = stream.flush();
        }
    }).map(drop).map_err(|e| format!("start the kernel's fork listener thread: {e}"))
}

static RESTAGE_STATUS: std::sync::LazyLock<(
    std::sync::Mutex<rustc_hash::FxHashMap<std::path::PathBuf, Option<Result<(), String>>>>,
    std::sync::Condvar,
)> = std::sync::LazyLock::new(|| (std::sync::Mutex::new(rustc_hash::FxHashMap::default()), std::sync::Condvar::new()));

fn await_write_image(path: &std::path::Path) -> Result<(), String> {
    let (lock, cv) = &*RESTAGE_STATUS;
    let mut map = lock.lock().unwrap();
    loop {
        match map.get(path) {
            Some(Some(_)) => {
                return map.remove(path).unwrap().unwrap();
            }
            Some(None) => {
                map = cv.wait(map).unwrap();
            }
            None => {
                return if path.exists() {
                    Ok(())
                } else {
                    Err(format!("no restage in flight for {}", path.display()))
                };
            }
        }
    }
}

/// Write a bootstrap image from the current frozen base on an uncounted background thread, renaming atomically to `path`.
fn start_write_image(
    kernel: &mut Kernel,
    frozen: &mut Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>,
    changed: &mut bool,
    replayed_count: usize,
    image: Option<std::sync::Arc<memmap2::Mmap>>,
    path: std::path::PathBuf,
    sections: Vec<(u32, crate::artifact::Hash)>,
) -> Result<(), String> {
    if *changed || frozen.is_none() {
        release_checking_memory(kernel)?;
        if let Some(map) = image.as_deref() {
            let _ = crate::expr::release_mmap_pages(map);
        }
        publish_frozen(kernel, frozen, changed, replayed_count)?;
    }
    let f = frozen.clone().expect("the frozen base");
    {
        let mut host = HOST.lock().unwrap();
        host.live += 1;
    }
    {
        let mut status = RESTAGE_STATUS.0.lock().unwrap();
        status.insert(path.clone(), None);
    }
    let path_for_err = path.clone();
    let started = start_uncounted("kernel-restage".into(), Box::new(move || {
        let input = leap_kernel::snapshot::thaw(&f, std::num::NonZeroUsize::MIN);
        drop(f);
        // `write_bootstrap` streams the entire mapped base image sequentially; trim its already-read clean PTEs
        // periodically so the kernel worker's `RssFile` does not spike by the full image size while lanes run.
        let done = (std::sync::Mutex::new(false), std::sync::Condvar::new());
        let res = std::thread::scope(|scope| {
            let trimmer = image.as_deref().map(|map| {
                let done_ref = &done;
                scope.spawn(move || {
                    let mut finished = done_ref.0.lock().unwrap();
                    while !*finished {
                        let (guard, _) = done_ref.1.wait_timeout(finished, std::time::Duration::from_millis(50)).unwrap();
                        finished = guard;
                        if !*finished {
                            let _ = crate::expr::release_mmap_pages(map);
                        }
                    }
                })
            });
            // `write_bootstrap` already stages atomically into `<path>.<pid>.tmp` and renames into `path`.
            let res = leap_kernel::snapshot::write_bootstrap(&input, &path, &sections, crate::artifact::toolchain())
                .inspect_err(|e| crate::build::output::cache_failure(&path, e))
                .map_err(|e| format!("{}: {e}", path.display()));
            *done.0.lock().unwrap() = true;
            done.1.notify_all();
            if let Some(handle) = trimmer {
                let _ = handle.join();
            }
            res
        });
        drop(input);
        if let Some(map) = image {
            let _ = crate::expr::release_mmap_pages(&map);
        }
        if let Err(ref e) = res {
            let _ = std::fs::write(path.with_extension("err"), e);
        }
        {
            let mut status = RESTAGE_STATUS.0.lock().unwrap();
            status.insert(path, Some(res));
            RESTAGE_STATUS.1.notify_all();
        }
        collect_pages();
        let mut host = HOST.lock().unwrap();
        host.live -= 1;
        ENDED.notify_all();
    }));
    if let Err(e) = started {
        {
            let mut status = RESTAGE_STATUS.0.lock().unwrap();
            status.remove(&path_for_err);
            RESTAGE_STATUS.1.notify_all();
        }
        let mut host = HOST.lock().unwrap();
        host.live -= 1;
        ENDED.notify_all();
        return Err(format!("start kernel restage thread: {e}"));
    }
    Ok(())
}

/// Open a session for a client that connects at the abstract socket `name`, from the base's input as it is now: frozen
/// again when a request changed it since the last freeze, the base going on with a thaw of it.
fn open_session(kernel: &mut Kernel, frozen: &mut Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>, changed: &mut bool, replayed_count: usize, name: &str, threads: usize) -> Result<EndpointId, String> {
    if *changed || frozen.is_none() {
        publish_frozen(kernel, frozen, changed, replayed_count)?;
    }
    open_session_from_frozen(frozen.clone().expect("the frozen base"), name, threads)
}

/// Start a session thread for `slot`. When per-slot perf instruction counters are disabled, idle session threads exit
/// after [`SESSION_IDLE_TIMEOUT`] so mimalloc reclaims dormant thread-heaps during narrow phases; in profiled builds,
/// session threads stay alive until worker retirement so per-slot checker threads keep inheriting the slot's counters.
fn spawn_session_thread(slot: &'static Slot) -> Result<std::sync::mpsc::Sender<Session>, String> {
    let (queue, sessions) = std::sync::mpsc::channel::<Session>();
    start_uncounted(endpoint_name(slot.index), Box::new(move || {
        endpoint_thread(slot);
        // Its checking threads, which it starts, inherit the priority.
        crate::build::recovery::yield_to_zygote();
        let retire_on_idle = !crate::instr::enabled();
        loop {
            let session = if retire_on_idle {
                match sessions.recv_timeout(SESSION_IDLE_TIMEOUT) {
                    Ok(session) => session,
                    Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return,
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                        let mut host = HOST.lock().unwrap();
                        if let Some(pos) = host.idle.iter().position(|&idx| idx == slot.index) {
                            host.idle.swap_remove(pos);
                            host.txs[slot.index as usize] = None;
                            host.dormant.push(slot.index);
                            return;
                        }
                        // `open_session_slot` already claimed this slot and is sending its `Session` on `tx`.
                        continue;
                    }
                }
            } else {
                match sessions.recv() {
                    Ok(session) => session,
                    Err(_) => return,
                }
            };
            if let Err(e) = serve_session(slot, session) {
                eprintln!("kernel session {}: {e}", slot.index);
            }
            collect_pages();
            let retiring = BASE_RETIRING.load(std::sync::atomic::Ordering::Acquire);
            if retiring
                || SESSIONS_SINCE_IMAGE_TRIM.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % SESSION_TRIM_INTERVAL == SESSION_TRIM_INTERVAL - 1
            {
                trim_base_image();
            }
            *slot.session.lock().unwrap() = (0, None);
            let mut host = HOST.lock().unwrap();
            host.live -= 1;
            if retiring || BASE_RETIRING.load(std::sync::atomic::Ordering::Acquire) {
                host.txs[slot.index as usize] = None;
                host.dormant.push(slot.index);
                ENDED.notify_all();
                return;
            }
            host.idle.push(slot.index);
            ENDED.notify_all();
        }
    })).map_err(|e| format!("start a kernel session thread: {e}"))?;
    Ok(queue)
}

/// A thread to start, by name, and the answer to whether it started.
type Start = (String, Box<dyn FnOnce() + Send>, std::sync::mpsc::Sender<std::io::Result<()>>);

/// The starter thread's queue: it starts the sessions' threads.
static STARTER: std::sync::OnceLock<std::sync::mpsc::Sender<Start>> = std::sync::OnceLock::new();

/// Start the starter thread, before any thread opens a counter. A thread inherits the counters of the thread that
/// starts it, and reading an inherited counter counts its live inheritors too, so a session started by the base would
/// count in each of the base's responses while it runs.
fn starter() -> Result<(), String> {
    let (starts, requests) = std::sync::mpsc::channel::<Start>();
    STARTER.set(starts).map_err(|_| "a second kernel starter thread".to_string())?;
    std::thread::Builder::new().name("kernel-starter".into()).spawn(move || {
        for (name, body, started) in requests {
            let _ = started.send(std::thread::Builder::new().name(name).stack_size(crate::stack::STACK_BYTES).spawn(body).map(drop));
        }
    }).map(drop).map_err(|e| format!("start the kernel's starter thread: {e}"))
}

/// Start a thread on the starter thread, with none of the calling thread's counters.
fn start_uncounted(name: String, body: Box<dyn FnOnce() + Send>) -> std::io::Result<()> {
    let (started, answer) = std::sync::mpsc::channel();
    STARTER.get().expect("the kernel's starter thread").send((name, body, started)).map_err(|_| std::io::Error::other("the kernel's starter thread ended"))?;
    answer.recv().map_err(|_| std::io::Error::other("the kernel's starter thread ended"))?
}

/// Serve a session's client from a thaw of the base it was opened on, with counters from zero, until it closes the
/// connection or quits.
fn serve_session(slot: &'static Slot, session: Session) -> Result<(), String> {
    let Session { listener, frozen, id, threads } = session;
    let stream = loop {
        let (stream, _) = listener.accept().map_err(|e| format!("accept a kernel session's client: {e}"))?;
        if leap_sys::process::peer_is_self_uid(&stream).unwrap_or(false) {
            break stream;
        }
    };
    slot.session.lock().unwrap().1 = None;
    drop(listener);
    let mut kernel = match frozen {
        Some(frozen) => Kernel { input: leap_kernel::snapshot::thaw(&frozen, threads), to: super::ToKernel::new() },
        None => Kernel::empty(threads),
    };
    let mut input = BufReader::new(stream.try_clone().map_err(|e| e.to_string())?);
    let mut output = BufWriter::new(stream);
    let mut endpoint = Endpoint::begin(id);
    send(&mut output, &endpoint.response(Ok(id.bytes()), None, false))?;
    let mut no_frozen = None;
    let res = match requests(&mut kernel, &mut input, &mut output, &mut endpoint, &mut no_frozen, process_trust())? {
        Stop::Closed => Ok(()),
        Stop::Quit => send(&mut output, &endpoint.response(Ok(Vec::new()), None, true)),
        Stop::Fork(..) | Stop::StartWriteImage(_, _) | Stop::Retire => Err("a session opens no sessions and is not retired".into()),
    };
    drop(kernel);
    if let Some(map) = endpoint.image.take() {
        let _ = crate::expr::release_mmap_pages(&map);
    }
    res
}

/// Wait until every session has ended.
fn wait_sessions() {
    let mut host = HOST.lock().unwrap();
    while host.live > 0 {
        host = ENDED.wait(host).unwrap();
    }
}

/// The client an endpoint thread serves, and its counters when it began to.
struct Endpoint {
    id: EndpointId,
    instructions: u64,
    cycles: u64,
    cpu: [u64; 2],
    last_cpu: [u64; 2],
    /// The base's: whether a request changed its input since the last session's freeze.
    changed: bool,
    /// The base worker's mapped bootstrap/restage image, retained for periodic and post-WriteImage `MADV_DONTNEED`.
    image: Option<std::sync::Arc<memmap2::Mmap>>,
    /// Base worker imports since the last `MADV_DONTNEED` pass on `image`.
    imports_since_image_trim: u32,
    /// Base worker imports since the last mimalloc `collect_pages()` pass.
    imports_since_collect: u32,
    /// Base worker `ImportSection` count since the last `LoadBootstrapImage`.
    replayed_count: usize,
}

impl Endpoint {
    fn begin(id: EndpointId) -> Self {
        Self {
            id,
            instructions: crate::instr::count_with_threads(),
            cycles: crate::instr::cycles_with_threads(),
            cpu: id.cpu_times(),
            last_cpu: [0; 2],
            changed: true,
            image: None,
            imports_since_image_trim: 0,
            imports_since_collect: 0,
            replayed_count: 0,
        }
    }

    fn response(&mut self, result: Result<Vec<u8>, RequestError>, diagnostic: Option<Diagnostic>, sample_cpu: bool) -> Response {
        if sample_cpu {
            let cpu = self.id.cpu_times();
            self.last_cpu = [cpu[0].saturating_sub(self.cpu[0]), cpu[1].saturating_sub(self.cpu[1])];
        }
        Response {
            result,
            diagnostic,
            instructions: crate::instr::difference(crate::instr::count_with_threads(), self.instructions),
            cpu: self.last_cpu,
            cycles: crate::instr::difference(crate::instr::cycles_with_threads(), self.cycles),
            counters_sound: crate::instr::counters_sound(),
        }
    }

    /// An endpoint on the calling thread with a slot of its own, outside any process's host.
    #[cfg(test)]
    fn local() -> Self {
        let slot: &'static Slot = Box::leak(Box::new(Slot {
            index: u32::MAX, cancel: Default::default(), session: Default::default(), is_session: false,
            checkers: leap_kernel::parse::checker_pool(endpoint_name(u32::MAX)),
        }));
        SLOT.set(Some(slot));
        Self::begin(EndpointId { pid: std::process::id(), slot: slot.index, serial: 0 })
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Stop {
    Fork(String, usize),
    StartWriteImage(std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>),
    Quit,
    Retire,
    Closed,
}

/// Imports on the base kernel worker between periodic `MADV_DONTNEED` trims of its mapped `kernel-*.image`,
/// dropping cold file-backed pages touched by finished sessions while leaving hot pages in the OS page cache.
const IMAGE_TRIM_IMPORTS: u32 = 8;

/// A session can run many batches before a module finishes. The base image backs
/// the whole process, so stagger trims across sessions with a shared counter.
const IMAGE_TRIM_BATCHES: u32 = 8;
static BATCHES_SINCE_IMAGE_TRIM: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

/// Serve requests until `Quit`, `Retire` (answered), EOF or irreversible failure (`Closed`), a fork or an image write.
fn requests(
    kernel: &mut Kernel,
    input: &mut impl Read,
    output: &mut impl Write,
    endpoint: &mut Endpoint,
    frozen: &mut Option<std::sync::Arc<leap_kernel::snapshot::Frozen>>,
    trust: &std::sync::Mutex<TrustState>,
) -> Result<Stop, String> {
    let mut initial = Store::empty();
    // The decoder's zero level and empty level list survive request-local arena resets.
    initial.lv.checkpoint();
    let mut store = Some(initial);
    // `kernel.to` maps `store`'s name/level/term handles into `kernel.input`; every fresh `Store` starts with a fresh
    // memo so `Stop::Fork` / `Stop::StartWriteImage` returning out of `requests` never leaves stale handles behind.
    kernel.to = super::ToKernel::new();
    let mut module = ModuleTransaction(None);
    let mut tentative = Tentative(Vec::new());
    let mut retiring = false;
    let mut imports_since_trim: u32 = 0;
    let mut is_root = false;
    // An import root's view, once entered: the checkpoint it lasts in, never committed.
    let mut root: Option<leap_kernel::parse::Checkpoint> = None;
    let mut check_details = VecDeque::new();
    loop {
        let Some(request) = receive_next(input)? else {
            return Ok(Stop::Closed);
        };
        // A cancellation is its check's: one signalled after the check ended is the next request's to forget.
        cancel_flag().store(false, std::sync::atomic::Ordering::Relaxed);
        // Whatever input an earlier request installed checks on the slot's own threads.
        kernel.input.bind_checkers(SLOT.get().expect("a kernel endpoint's thread").checkers.clone());
        if settles(&request) { tentative.settle(kernel)?; }
        if !matches!(request, Request::Fork(..) | Request::StartWriteImage(..) | Request::AwaitWriteImage(..)) { endpoint.changed = true; }
        let sample_cpu = matches!(
            request,
            Request::BeginModule(_)
                | Request::CommitModule(_)
                | Request::RollbackModule
                | Request::LoadBootstrapImage(..)
                | Request::LoadAndReplayBootstrap(..)
                | Request::LoadRootImage(..)
                | Request::WriteBootstrapImage(..)
                | Request::WriteImage(..)
                | Request::Quit
        );
        let check = matches!(request, Request::Check(..));
        let checking = matches!(request, Request::Check(..) | Request::CheckStrict(..) | Request::Tentative(..)
            | Request::Probe(..) | Request::KernelQuery(..) | Request::Inductive(..));
        let mut installed = None;
        let result = match request {
            Request::RegisterModule { index, name } => kernel.input.name_native_module(index, &name).map_err(|e| e.to_string()).and_then(|()| {
                if !in_session() && !is_root && module.0.is_none() {
                    publish_frozen(kernel, frozen, &mut endpoint.changed, endpoint.replayed_count)?;
                }
                Ok(Vec::new())
            }),
            Request::RegisterModules(mods) => {
                let mut res = Ok(Vec::new());
                for (index, name) in mods {
                    if let Err(e) = kernel.input.name_native_module(index, &name) {
                        res = Err(e.to_string());
                        break;
                    }
                }
                if res.is_ok() && !in_session() && !is_root && module.0.is_none() {
                    publish_frozen(kernel, frozen, &mut endpoint.changed, endpoint.replayed_count)?;
                }
                res
            }
            Request::RegisterUnexposedDefs(entries) => {
                let res = register_hidden(&mut kernel.input, entries).map(|()| Vec::new());
                if res.is_ok() && !in_session() && !is_root && module.0.is_none() {
                    publish_frozen(kernel, frozen, &mut endpoint.changed, endpoint.replayed_count)?;
                }
                res
            }
            Request::AllowPreexisting(pairs) => (|| -> Result<Vec<u8>, String> {
                let mut t = trust.lock().unwrap();
                t.try_sync_from_log()?;
                if t.build_started {
                    return Err("cannot register preexisting kernel sections after build started".into());
                }
                for (idx, hash) in pairs {
                    t.mark_committed(idx, hash)?;
                }
                Ok(Vec::new())
            })(),
            Request::ImportSection(m, at) => {
                let allowed = {
                    let mut t = trust.lock().unwrap();
                    if t.committed.contains(&(m.index, at.hash)) {
                        Ok(())
                    } else {
                        t.try_sync_from_log().and_then(|()| {
                            if t.committed.contains(&(m.index, at.hash)) {
                                Ok(())
                            } else if !t.build_started {
                                t.mark_committed(m.index, at.hash)
                            } else if module.0.is_none() && t.is_in_trusted_store(&at.path) {
                                Ok(())
                            } else {
                                Err(format!("refusing to import uncommitted kernel section for module {} ({})", m.name, crate::artifact::hex(&at.hash)))
                            }
                        })
                    }
                };
                allowed.and_then(|()| import_section(kernel, &m, &at)).map(|()| {
                    installed = Some(Installed::Import);
                    Vec::new()
                })
            }
            Request::ImportCachedSection(m, at) => {
                let allowed = {
                    let mut t = trust.lock().unwrap();
                    if t.committed.contains(&(m.index, at.hash)) {
                        Ok(())
                    } else {
                        t.try_sync_from_log().and_then(|()| {
                            if t.committed.contains(&(m.index, at.hash)) {
                                Ok(())
                            } else if t.begun.contains(&m.index) {
                                Err(format!("refusing to import cached kernel section for module {} already begun in this build", m.name))
                            } else if t.is_in_user_cache(&at.path) || !t.build_started || (module.0.is_none() && t.is_in_trusted_store(&at.path)) {
                                Ok(())
                            } else {
                                Err(format!("refusing to import cached kernel section outside user cache: {}", at.path.display()))
                            }
                        })
                    }
                };
                allowed.and_then(|()| import_section(kernel, &m, &at)).map(|()| {
                    installed = Some(Installed::Cached(m.index, at.hash));
                    Vec::new()
                })
            }
            Request::WriteBootstrapImage(path, set, base) => {
                let base = base.as_ref().map(|(p, secs)| (p.as_path(), secs.as_slice()));
                let reply = write_bootstrap_image(&path, &set, base);
                Ok(bincode::serialize(&reply).expect("serialize kernel image reply"))
            }
            Request::LoadBootstrapImage(path, sections, hidden) => load_bootstrap_image(&path, &sections)
                .and_then(|(mut input, map)| {
                    let _ = crate::expr::release_mmap_pages(&map);
                    let has_hidden = !hidden.is_empty();
                    // Validate the export forms on the incoming image before replacing the worker's live state.
                    register_hidden(&mut input, hidden)?;
                    is_root = false;
                    imports_since_trim = 0;
                    endpoint.imports_since_image_trim = 0;
                    endpoint.imports_since_collect = 0;
                    endpoint.replayed_count = 0;
                    *BASE_IMAGE.lock().unwrap() = Some(std::sync::Arc::downgrade(&map));
                    endpoint.image = Some(map);
                    *kernel = Kernel { input, to: super::ToKernel::new() };
                    if !in_session() && module.0.is_none() {
                        publish_frozen(kernel, frozen, &mut endpoint.changed, 0)?;
                        // Keep name and declaration pages visible to startup working-set recording.
                        // Release the transient wire names and discarded decode pages before opening lanes.
                        if has_hidden {
                            collect_pages();
                        } else if let Some(map) = endpoint.image.as_deref() {
                            let _ = crate::expr::release_mmap_pages(map);
                        }
                    }
                    Ok(Vec::new())
                }),
            Request::LoadAndReplayBootstrap(base, set) => (|| -> Result<Vec<u8>, String> {
                {
                    let mut t = trust.lock().unwrap();
                    t.try_sync_from_log()?;
                    if t.build_started || module.0.is_some() || root.is_some() {
                        return Err("LoadAndReplayBootstrap is only allowed before elaboration starts".into());
                    }
                }
                let (mut next_kernel, next_image, start) = if let Some((path, secs)) = base.as_ref()
                    && !secs.is_empty()
                    && secs.len() < set.sections.len()
                {
                    let (input, map) = load_bootstrap_image(path, secs)?;
                    let _ = crate::expr::release_mmap_pages(&map);
                    (Kernel { input, to: super::ToKernel::new() }, Some(map), secs.len())
                } else {
                    (Kernel::empty(bootstrap_threads()), None, 0)
                };
                if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
                    eprintln!(
                        "  kernel.image: live-replaying {}/{} modules (prefix {start})",
                        set.sections.len() - start,
                        set.sections.len()
                    );
                }
                for (m, _) in &set.sections[start..] {
                    next_kernel.input.name_native_module(m.index, &m.name).map_err(|e| e.to_string())?;
                }
                register_prefix_unexposed(&mut next_kernel, &set.unexposed_defs, &set.sections[..start])?;
                // A failed replay drops next_kernel. Its diagnostic belongs to the live endpoint.
                replay_bootstrap_sections(&mut next_kernel, &set.partial_axioms, &set.unexposed_defs, &set.sections[start..])
                    .map_err(|e| kernel.to.input_error(e))?;
                #[cfg(test)]
                if let Some(hook) = LOAD_REPLAY_BEFORE_COMMIT_HOOK.with(|h| h.borrow_mut().take()) {
                    hook();
                }
                release_checking_memory(&mut next_kernel)?;
                {
                    let mut t = trust.lock().unwrap();
                    t.commit_bootstrap_sections(&set.sections[start..])?;
                }
                is_root = false;
                imports_since_trim = 0;
                endpoint.imports_since_image_trim = 0;
                endpoint.imports_since_collect = 0;
                *BASE_IMAGE.lock().unwrap() = next_image.as_ref().map(std::sync::Arc::downgrade);
                endpoint.image = next_image;
                *kernel = next_kernel;
                endpoint.replayed_count = set.sections.len() - start;
                Ok(Vec::new())
            })(),
            Request::LoadRootImage(path, sections) => load_root_image(&path, &sections)
                .map(|(input, map)| {
                    is_root = true;
                    imports_since_trim = 0;
                    endpoint.imports_since_image_trim = 0;
                    endpoint.imports_since_collect = 0;
                    let _ = crate::expr::release_mmap_pages(&map);
                    endpoint.image = Some(map);
                    *kernel = Kernel { input, to: super::ToKernel::new() };
                    Vec::new()
                }),
            Request::NewRoot => {
                is_root = true;
                imports_since_trim = 0;
                endpoint.imports_since_image_trim = 0;
                endpoint.imports_since_collect = 0;
                endpoint.image = None;
                *kernel = Kernel { input: leap_kernel::parse::Input::new_root(std::num::NonZeroUsize::MIN), to: super::ToKernel::new() };
                Ok(Vec::new())
            }
            Request::EnterRoot { index, name, imports, partial_axioms, expose_all, expose_private_of } => {
                if root.is_some() || module.0.is_some() {
                    return Err("an import root is entered once, in a kernel of its own".into());
                }
                enter_root(kernel, index, &name, &imports, &partial_axioms, expose_all, &expose_private_of)
                    .map(|checkpoint| { root = Some(checkpoint); Vec::new() })
            }
            // A module the kernel cannot enter (an import clash) leaves no transaction behind.
            Request::BeginModule(m) => {
                let idx = m.index;
                module.begin(kernel, m).and_then(|()| {
                    if let Err(e) = trust.lock().unwrap().mark_begun(idx) {
                        let _ = module.rollback(kernel);
                        return Err(e);
                    }
                    Ok(Vec::new())
                })
            }
            Request::CommitModule(provenance) => {
                module.commit(kernel, provenance).map(|(index, hash, mut bytes)| {
                    installed = Some(Installed::Commit(index, hash));
                    bytes.splice(0..0, hash);
                    bytes
                })
            }
            Request::RollbackModule => module.rollback(kernel).map(|()| Vec::new()),
            Request::CheckDetails => {
                let (result, diagnostic) = check_details.pop_front().ok_or("no outstanding kernel refusal")?;
                send(output, &endpoint.response(result, diagnostic, false))?;
                continue;
            }
            Request::Check(bytes, budgets) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                tentative.layer(kernel, |kernel| check_recovering(kernel, st, &cs.iter().collect::<Vec<_>>(), &budgets))
                    .map(|refused| if refused.is_empty() { Vec::new() } else { bincode::serialize(&refused).expect("serialize refusals") })
            }
            Request::CheckStrict(bytes, budget) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_ref().unwrap();
                let cs: Vec<_> = cs.iter().collect();
                tentative.layer(kernel, |kernel| budget.check(kernel, st, &cs, None)).map(|()| Vec::new())
            }
            Request::Tentative(bytes, mutual, budget) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_ref().unwrap();
                let cs: Vec<_> = cs.iter().collect();
                tentative.layer(kernel, |kernel| check_within(kernel, st, &cs, mutual, budget)).map(|()| Vec::new())
            }
            Request::Probe(bytes, budget, mutual) => {
                let cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                probe_declarations(kernel, st, &cs.iter().collect::<Vec<_>>(), budget, mutual)
                    .map(|refused| if refused.is_empty() { Vec::new() } else { bincode::serialize(&refused).expect("serialize refusals") })
            }
            Request::Retract(depth) => tentative.retract(kernel, depth as usize).map(|()| Vec::new()),
            Request::KernelQuery(bytes, nlocals, op) => {
                let mut cs = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                let Some(at) = cs.len().checked_sub(op.arity()) else {
                    return Err("a kernel query without its query terms".into());
                };
                let queries = cs.split_off(at);
                let params = queries[0].lparams.clone();
                let terms: Vec<Expr> = queries.iter().map(|q| q.ready_value().expect("a query definition")).collect();
                kernel.query(st, &params, &cs, &terms, nlocals as usize, op).map(|answer| match answer {
                    super::Answer::Whnf(e) => {
                        let c = Const { name: Name::ANON, lparams: params, ty: e, kind: Kind::Def { value: e, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false };
                        Writer::transport(st, &[&c])
                    }
                    super::Answer::IsDefEq(b) => vec![u8::from(b)],
                    super::Answer::Checked => Vec::new(),
                })
            }
            Request::Declared(n) => {
                let st = store.as_mut().unwrap();
                let n = intern(st, n);
                Ok(vec![u8::from(kernel.declared(st, n))])
            }
            Request::Inductive(bytes) => {
                let block = decode(&mut store, &bytes);
                drop(bytes);
                let st = store.as_mut().unwrap();
                tentative.layer(kernel, |kernel| kernel.inductive(st, &block)).map(|out| Writer::transport(st, &out.iter().collect::<Vec<_>>()))
            }
            Request::Fork(name, threads) => {
                if module.0.is_some() { return Err("opening a kernel session inside a module".into()); }
                if let Err(e) = trust.lock().unwrap().mark_started() {
                    Err(e)
                } else {
                    if imports_since_trim > 0 {
                        // Trim decoded snapshot pages if over budget without forcing a global mimalloc purge on every fork;
                        // `ImportSection` runs the full `release_checking_memory` (including `mi_collect(true)`) every 32 imports.
                        kernel.input.release_checking_memory().map_err(|e| e.to_string())?;
                    }
                    return Ok(Stop::Fork(name, threads));
                }
            }
            Request::WriteImage(path, sections) => if module.0.is_some() {
                Err("restaging a kernel worker inside a module".into())
            } else {
                let res = leap_kernel::snapshot::write_bootstrap(&kernel.input, &path, &sections, crate::artifact::toolchain())
                    .map(|()| Vec::new()).map_err(|e| format!("{}: {e}", path.display()));
                // `write_bootstrap` streams the entire mapped base image; drop its clean PTEs before the replacement worker starts.
                if let Some(map) = endpoint.image.as_deref() {
                    let _ = crate::expr::release_mmap_pages(map);
                }
                res
            },
            Request::StartWriteImage(path, sections) => {
                if module.0.is_some() {
                    Err("restaging a kernel worker inside a module".into())
                } else {
                    return Ok(Stop::StartWriteImage(path, sections));
                }
            }
            Request::AwaitWriteImage(path) => await_write_image(&path).map(|()| Vec::new()),
            Request::PublishFrozen => {
                if !in_session() && !is_root && module.0.is_none() {
                    release_checking_memory(kernel)?;
                    publish_frozen(kernel, frozen, &mut endpoint.changed, endpoint.replayed_count)?;
                }
                Ok(Vec::new())
            }
            Request::Retire => { retiring = true; Ok(Vec::new()) }
            Request::Quit => return Ok(Stop::Quit),
        };
        // A successful installation closes the transaction. No later error can be
        // acknowledged as a refusal: even the next pipelined request must not run.
        let result = result.map_err(RequestError::Refused).and_then(|bytes| {
            if let Some(installed) = installed {
                installed.finish(kernel, endpoint, trust, &mut imports_since_trim, module.0.is_none())
                    .map_err(RequestError::Irreversible)?;
            }
            Ok(bytes)
        });
        let close = matches!(result, Err(RequestError::Irreversible(_)));
        let diagnostic = kernel.to.diagnostic.take().filter(|_| result.is_err());
        reset_request_terms(kernel, store.as_mut().unwrap());
        if checking && in_session()
            && BATCHES_SINCE_IMAGE_TRIM.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % IMAGE_TRIM_BATCHES == IMAGE_TRIM_BATCHES - 1
        {
            trim_base_image();
        }
        if kernel.input.take_large_checking_release() {
            collect_pages();
        }
        // A check never installs a module. Only the small receipt is unsolicited,
        // so sending another full request cannot deadlock with a large diagnostic.
        if check && !close && !matches!(&result, Ok(data) if data.is_empty()) {
            check_details.push_back((result, diagnostic));
            send(output, &endpoint.response(Ok(CHECK_DETAILS.to_vec()), None, false))?;
        } else {
            send(output, &endpoint.response(result, diagnostic, sample_cpu))?;
        }
        cancel_flag().store(false, std::sync::atomic::Ordering::Relaxed);
        if close { return Ok(Stop::Closed); }
        if retiring { return Ok(Stop::Retire); }
    }
}

/// Work remaining after the kernel accepted a module. Every failure here is irreversible.
enum Installed {
    Commit(u32, crate::artifact::Hash),
    Cached(u32, crate::artifact::Hash),
    Import,
}

impl Installed {
    fn finish(self, kernel: &mut Kernel, endpoint: &mut Endpoint,
        trust: &std::sync::Mutex<TrustState>, imports_since_trim: &mut u32, outside_module: bool) -> Result<(), String>
    {
        if matches!(self, Self::Commit(..)) && !in_session() {
            release_checking_memory(kernel)?;
        }
        if let Self::Commit(index, hash) | Self::Cached(index, hash) = self {
            let successor = {
                let mut t = trust.lock().unwrap();
                t.mark_committed(index, hash)?;
                t.successor
            };
            if let Some((pid, token)) = successor {
                forward_commit_to_successor(pid, token, index, hash)?;
            }
        }
        if in_session() { return Ok(()); }
        *imports_since_trim += 1;
        if outside_module {
            endpoint.replayed_count += 1;
            endpoint.imports_since_collect += 1;
            if !matches!(self, Self::Commit(..)) {
                endpoint.imports_since_image_trim += 1;
                if endpoint.imports_since_image_trim >= IMAGE_TRIM_IMPORTS {
                    endpoint.imports_since_image_trim = 0;
                    if let Some(map) = endpoint.image.as_deref() {
                        let _ = crate::expr::release_mmap_pages(map);
                    }
                }
            }
            if *imports_since_trim >= 32 {
                *imports_since_trim = 0;
                kernel.input.release_checking_memory().map_err(|e| e.to_string())?;
                if kernel.input.take_large_checking_release() {
                    endpoint.imports_since_collect = 0;
                    collect_pages();
                }
            }
            if endpoint.imports_since_collect >= 256 {
                endpoint.imports_since_collect = 0;
                collect_pages();
            }
        }
        Ok(())
    }
}

struct ModuleCheckpoint {
    input: leap_kernel::parse::Checkpoint,
    memo: super::Checkpoint,
}

impl ModuleCheckpoint {
    fn new(kernel: &mut Kernel) -> Result<Self, String> {
        let input = kernel.input.checkpoint().map_err(|e| kernel.to.input_error(e))?;
        Ok(Self { input, memo: kernel.to.checkpoint() })
    }
}

fn probe_declarations(
    kernel: &mut Kernel, st: &mut Store, cs: &[&Const], budget: Budget, mutual: bool,
) -> Result<Vec<Refusal>, String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let (prefix, candidates) = cs.split_at(budget.prefix.len());
    let result = (|| {
        let refused = if prefix.is_empty() { Vec::new() } else {
            check_recovering(kernel, st, prefix, &budget.prefix)?
        };
        // A checked-environment read asks for the prefix itself. A synchronous
        // addDecl needs only its candidate's verdict in that environment.
        if candidates.is_empty() { return Ok(refused) }
        budget.candidates.check(kernel, st, candidates, mutual.then_some(candidates.len()))?;
        Ok(Vec::new())
    })();
    let rollback = kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string());
    kernel.to.rollback(checkpoint.memo);
    rollback.and(result)
}

impl CheckLimit {
    fn check(self, kernel: &mut Kernel, st: &Store, cs: &[&Const], mutual: Option<usize>) -> Result<(), String> {
        leap_kernel::limits::with_limits(self.heartbeats, self.max_rec_depth, cancel_flag(), || kernel.check_finished_batch(st, cs, mutual))
    }

    fn unit(unit: &[(usize, &Const)], budgets: &[Self]) -> Self {
        let limits = unit.iter().filter_map(|(i, _)| budgets.get(*i));
        Self {
            heartbeats: limits.clone().map(|limit| limit.heartbeats).filter(|&n| n != 0).min().unwrap_or(0),
            max_rec_depth: limits.map(|limit| limit.max_rec_depth).filter(|&n| n != 0).min().unwrap_or(0),
        }
    }
}

/// A tentative layer is atomic: a prefix refusal propagates without installing an axiom.
fn check_within(kernel: &mut Kernel, st: &Store, cs: &[&Const], mutual: Option<usize>, budget: Budget) -> Result<(), String> {
    let (prefix, candidates) = cs.split_at(budget.prefix.len());
    if let Some(first) = budget.prefix.first() {
        if budget.prefix.iter().all(|b| b == first) {
            first.check(kernel, st, prefix, None)?;
        } else {
            for unit in units(st, prefix) {
                let limit = CheckLimit::unit(&unit, &budget.prefix);
                let decls: Vec<_> = unit.into_iter().map(|(_, c)| c).collect();
                limit.check(kernel, st, &decls, None)?;
            }
        }
    }
    if candidates.is_empty() { return Ok(()) }
    budget.candidates.check(kernel, st, candidates, mutual)
}

#[cfg(test)]
fn validate(kernel: &mut Kernel, st: &Store, cs: &[&Const], mutual: Option<usize>) -> Result<(), String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = kernel.to.declare_batch(st, &mut kernel.input, cs, mutual)
        .and_then(|()| kernel.input.flush().map_err(|e| e.to_string()));
    let rollback = kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string());
    kernel.to.rollback(checkpoint.memo);
    rollback.and(result)
}

/// The refusals among `refused` of the names `names`, in order, removed from it.
fn take_named(refused: &mut Vec<Refusal>, names: &[WireName]) -> Vec<Refusal> {
    let (taken, kept) = std::mem::take(refused).into_iter().partition(|r| names.contains(&r.name));
    *refused = kept;
    taken
}

/// A declaration the kernel refused in a `Check`, and what Lean's `addAsAxiom` put in its place.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Refusal {
    pub(crate) name: WireName,
    /// The kernel's error.
    pub message: String,
    /// Its structured exception, read before the refused declaration was rolled back.
    pub report: Option<super::report::Report>,
    pub fallback: Fallback,
}

impl Refusal {
    pub fn name(&self, st: &mut Store) -> Name {
        self.name.iter().fold(Name::ANON, |p, c| match c {
            Component::Str(s) => st.names.str(p, s),
            Component::Num(n) => st.names.num(p, *n),
        })
    }
}

/// `addAsAxiom`'s replacement for a refused declaration, in the order it tries them.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub enum Fallback {
    /// A safe axiom at the declaration's type (definitions and theorems).
    AtType,
    /// `axiom n : sorryAx.{1} Prop true`, without universe parameters.
    Sorry,
    /// Neither was accepted: the kernel has nothing of the name.
    None,
}

impl Fallback {
    /// `addAsAxiom`'s checked replacement, with the refused declaration's name.
    pub fn replacement(self, st: &mut Store, c: &Const) -> Option<Const> {
        let (ty, lparams) = match self {
            Self::AtType => (c.ty, c.lparams.clone()),
            Self::Sorry => {
                let sorry = st.names.of("sorryAx");
                let one = st.lv.succ(crate::level::LevelStore::ZERO);
                let f = st.cnst(sorry, &[one]);
                let prop = st.prop();
                let tt = st.names.of("Bool.true");
                let tt = st.cnst(tt, &[]);
                (st.apps(f, &[prop, tt]), Vec::new())
            }
            Self::None => return None,
        };
        Some(Const { name: c.name, lparams, ty, kind: Kind::Axiom, unsafe_: false })
    }
}

/// Lean's `addDeclCore` checking a batch of asynchronously added declarations: the batch at once, and when the kernel
/// refuses it, one declaration or mutual block at a time, a refused single declaration replaced as `addAsAxiom`
/// does while the rest of the batch is checked against the environment with the replacement. A refused block
/// refuses the request.
fn check_recovering(kernel: &mut Kernel, st: &mut Store, cs: &[&Const], budgets: &[CheckLimit]) -> Result<Vec<Refusal>, String> {
    assert!(budgets.is_empty() || budgets.len() == cs.len());
    if budgets.is_empty() || budgets.iter().all(|&budget| budget == budgets[0]) {
        let budget = budgets.first().copied().unwrap_or_default();
        if attempt(kernel, st, cs, budget)?.is_ok() {
            return Ok(Vec::new());
        }
    }
    let mut refused = Vec::new();
    for unit in units(st, cs) {
        let budget = CheckLimit::unit(&unit, budgets);
        let unit: Vec<&Const> = unit.into_iter().map(|(_, c)| c).collect();
        let Err((message, report)) = attempt(kernel, st, &unit, budget)? else { continue };
        let [c] = unit[..] else { return Err(message) };
        if matches!(c.kind, Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } | Kind::Quot(..)) {
            return Err(message);
        }
        // Lean retries in the same task. Only the individual declaration's
        // failure (or its own replacement's) can exhaust its recovery budget.
        let mut fallback = Fallback::None;
        if !report.as_ref().is_some_and(super::report::Report::exhausted) {
            for form in [Fallback::AtType, Fallback::Sorry] {
                if form == Fallback::AtType && !matches!(c.kind, Kind::Def { .. } | Kind::Thm { .. }) { continue }
                let a = form.replacement(st, c).unwrap();
                match attempt(kernel, st, &[&a], budget)? {
                    Ok(()) => { fallback = form; break }
                    Err((_, Some(r))) if r.exhausted() => break,
                    Err(_) => {}
                }
            }
        }
        refused.push(Refusal { name: name(st, c.name), message, report, fallback });
    }
    Ok(refused)
}

/// The declaration transactions `Kernel::declare` makes from a batch, with the original indices for their limits.
fn units<'a>(st: &Store, cs: &[&'a Const]) -> Vec<Vec<(usize, &'a Const)>> {
    let by_name: FxHashMap<Name, &Const> = cs.iter().map(|&c| (c.name, c)).collect();
    let indices: FxHashMap<Name, usize> = cs.iter().enumerate().map(|(i, c)| (c.name, i)).collect();
    let mut done = FxHashSet::default();
    let mut out = Vec::new();
    for &c in cs {
        if !done.insert(c.name) { continue }
        let mut members = vec![c.name];
        match &c.kind {
            Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                members = all.clone();
                for n in all {
                    if let Some(t) = by_name.get(n) && let Kind::Induct { ctors, .. } = &t.kind {
                        members.extend(ctors.iter().copied());
                    }
                }
                members.extend(cs.iter().filter_map(|r| match &r.kind {
                    Kind::Rec { all: a, .. } if a == all => Some(r.name),
                    _ => None,
                }));
            }
            Kind::Def { partial: true, .. } if !c.unsafe_ => {
                members.extend(c.all().iter().copied().filter(|&n| n != c.name));
            }
            Kind::Def { .. } if c.unsafe_ => {
                members.extend(super::unsafe_clique(st, c, &by_name, &done).iter().map(|d| d.name));
            }
            _ => {}
        }
        let mut unit = Vec::new();
        for n in members {
            if let Some(&i) = indices.get(&n) && (n == c.name || done.insert(n)) {
                unit.push((i, cs[i]));
            }
        }
        out.push(unit);
    }
    out
}

/// Check `cs` in a checkpoint of its own: kept when accepted; rolled back when refused, with the kernel's error and
/// its structured exception (read before the rollback invalidates its terms).
fn attempt(kernel: &mut Kernel, st: &Store, cs: &[&Const], budget: CheckLimit) -> Result<Result<(), (String, Option<super::report::Report>)>, String> {
    let checkpoint = ModuleCheckpoint::new(kernel)?;
    let result = leap_kernel::limits::with_limits(budget.heartbeats, budget.max_rec_depth, cancel_flag(), || kernel.check_finished(st, cs));
    match result {
        Ok(()) => {
            kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| kernel.to.input_error(e))?;
            Ok(Ok(()))
        }
        Err(message) => {
            kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
            kernel.to.rollback(checkpoint.memo);
            // Retrying as individual declarations or replacing one with an axiom
            // requires a verdict. Leave host failures for the request's caller.
            if matches!(kernel.to.diagnostic, Some(Diagnostic::Internal)) { return Err(message); }
            Ok(Err((message, kernel.take_report())))
        }
    }
}

/// The tentative layers of the worker: checked batches the elaborator has yet to publish, each in a checkpoint of
/// its own inside the module's transaction.
/// The layers a module's declarations are installed in, each retractable (with the layers after it) until the module
/// ends: a dropped environment takes its declarations back, as Lean's environments are values.
struct Tentative(Vec<ModuleCheckpoint>);

impl Tentative {
    /// What `install` installs, as a layer of its own: kept when it succeeds, rolled back when it fails.
    fn layer<T>(&mut self, kernel: &mut Kernel, install: impl FnOnce(&mut Kernel) -> Result<T, String>) -> Result<T, String> {
        let checkpoint = ModuleCheckpoint::new(kernel)?;
        match install(kernel) {
            Ok(out) => { self.0.push(checkpoint); Ok(out) }
            Err(e) => {
                kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
                kernel.to.rollback(checkpoint.memo);
                Err(e)
            }
        }
    }
    /// Roll back the layers from `depth` on, innermost first.
    fn retract(&mut self, kernel: &mut Kernel, depth: usize) -> Result<(), String> {
        while self.0.len() > depth {
            let checkpoint = self.0.pop().expect("a tentative layer");
            kernel.input.rollback(checkpoint.input).map_err(|e| e.to_string())?;
            kernel.to.rollback(checkpoint.memo);
        }
        Ok(())
    }
    /// Keep every layer in the enclosing transaction, innermost first.
    fn settle(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        while let Some(checkpoint) = self.0.pop() {
            kernel.input.commit_checkpoint(&checkpoint.input).map_err(|e| kernel.to.input_error(e))?;
        }
        Ok(())
    }
}

/// The transaction of the module being built: its declarations are accepted together at its end, and written as its
/// kernel section, or discarded before stock's stand-in replaces a failed build. Each request's own transactions
/// (declarations accepted or refused together, a query's temporary declarations) nest inside it.
struct ModuleTransaction(Option<(NativeModule, leap_kernel::parse::artifact::ModuleCheckpoint, super::Checkpoint)>);

impl ModuleTransaction {
    fn begin(&mut self, kernel: &mut Kernel, module: NativeModule) -> Result<(), String> {
        assert!(self.0.is_none(), "a module transaction is active");
        let checkpoint = module.with_kernel(&mut kernel.input, |input, m| input.begin_module_artifact(m)).map_err(|e| kernel.to.input_error(e))?;
        self.0 = Some((module, checkpoint, kernel.to.checkpoint()));
        Ok(())
    }
    /// Commit the module. A commit the kernel refuses discards the module there (`commit_module_artifact` rolls it
    /// back), and the conversion memo goes back with it: the transaction ends either way.
    fn commit(&mut self, kernel: &mut Kernel, provenance: Provenance) -> Result<(u32, crate::artifact::Hash, Vec<u8>), String> {
        let (module, checkpoint, memo) = self.0.take().expect("active module");
        let section = match module.with_kernel(&mut kernel.input, |input, m| input.commit_module_artifact(checkpoint, m, provenance.kernel())) {
            Ok(section) => section,
            Err(e) => {
                kernel.to.rollback(memo);
                release_checking_memory(kernel)?;
                return Err(kernel.to.input_error(e));
            }
        };
        Ok((module.index, section.hash, section.bytes))
    }
    /// A refused commit already discarded the module. An installed module cannot reach rollback on failure.
    fn rollback(&mut self, kernel: &mut Kernel) -> Result<(), String> {
        let Some((_, checkpoint, memo)) = self.0.take() else { return Ok(()) };
        kernel.input.rollback_module_artifact(checkpoint).map_err(|e| e.to_string())?;
        kernel.to.rollback(memo);
        release_checking_memory(kernel)
    }
}

/// Encoded section bytes replayed between checkpoints, rounded up to a module boundary.
const BOOTSTRAP_REPLAY_BYTES: u64 = 224 << 20;

/// Extend a loadable prefix or replay all sections in canonical order, returning the order written.
/// Write the kernel image of `set` at `path` over the image `base` covers a prefix of: its replay order, or none when the
/// base is refused and a section it covers is not in its file, a partial artifact's (`build::partial`), which this
/// process cannot complete.
fn write_bootstrap_image(
    path: &std::path::Path,
    set: &BootstrapSections,
    base: Option<(&std::path::Path, &[(u32, crate::artifact::Hash)])>,
) -> BootstrapImageReply {
    write_bootstrap_image_bounded(path, set, base, BOOTSTRAP_REPLAY_BYTES)
}

/// Whether the bytes of the section `at` are in its file.
fn in_file(at: &SectionAt) -> bool {
    std::fs::metadata(&at.path).is_ok_and(|m| at.offset.checked_add(at.len).is_some_and(|end| end <= m.len()))
}

fn write_bootstrap_image_bounded(
    path: &std::path::Path,
    set: &BootstrapSections,
    base: Option<(&std::path::Path, &[(u32, crate::artifact::Hash)])>,
    replay_bytes: u64,
) -> BootstrapImageReply {
    let sections = &set.sections[..];
    let mut order: Vec<_> = sections.iter().map(|(module, at)| (module.index, at.hash)).collect();
    // The encoder streams the mapped prefix into the next image.
    let load = |path: &std::path::Path, order: &[(u32, crate::artifact::Hash)]| {
        load_bootstrap_image_with(path, order, memmap2::Advice::Sequential)
            .map(|(input, _)| Kernel { input, to: super::ToKernel::new() })
    };
    let base = base.filter(|&(_, secs)| !secs.is_empty() && secs.len() < sections.len());
    let (mut kernel, mut start) = base
        .and_then(|(path, secs)| {
            let kernel = load(path, secs).inspect_err(|err| {
                if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
                    eprintln!("  kernel.image: rejected prefix: {err}");
                }
            }).ok()?;
            order[..secs.len()].copy_from_slice(secs);
            Some((kernel, secs.len()))
        })
        .unwrap_or_else(|| (Kernel::empty(std::num::NonZeroUsize::MIN), 0));
    if let Some((_, secs)) = base
        && start == 0
        && !sections[..secs.len()].iter().all(|(_, at)| in_file(at))
    {
        return Ok(None);
    }
    let save = |kernel: &Kernel, path: &std::path::Path, end| {
        leap_kernel::snapshot::write_bootstrap(&kernel.input, path, &order[..end], crate::artifact::toolchain())
            .map_err(|e| BootstrapImageError::Write(format!("{}: {e}", path.display())))
    };
    if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
        eprintln!("  kernel.image: replaying {}/{} modules (prefix {start})", sections.len() - start, sections.len());
    }
    let mut remaining = sections[start..].iter().map(|(_, at)| at.len).sum::<u64>();
    // The dependency cache writer lease owns this staging path until the image is published.
    let mut prefix = path.to_path_buf();
    prefix.as_mut_os_string().push(format!(".replay-{}", std::process::id()));
    loop {
        for (module, _) in &sections[start..] {
            kernel.input.name_native_module(module.index, &module.name).map_err(|e| e.to_string())?;
        }
        if remaining <= replay_bytes {
            register_prefix_unexposed(&mut kernel, &set.unexposed_defs, &sections[..start])?;
            replay_bootstrap_sections(&mut kernel, &set.partial_axioms, &set.unexposed_defs, &sections[start..])?;
            break;
        }
        // Divide the remaining bytes among the fewest batches that fit the budget before rounding to module boundaries.
        let batches = remaining.div_ceil(replay_bytes);
        let first = remaining.div_ceil(batches);
        let mut bytes = 0;
        let end = (start..sections.len()).find_map(|k| {
            bytes += sections[k].1.len;
            (bytes >= first).then_some(k + 1)
        }).expect("a replay batch has enough bytes");
        register_prefix_unexposed(&mut kernel, &set.unexposed_defs, &sections[..start])?;
        replay_bootstrap_sections(&mut kernel, &set.partial_axioms, &set.unexposed_defs, &sections[start..end])?;
        if end == sections.len() {
            break;
        }
        save(&kernel, &prefix, end)?;
        drop(kernel);
        collect_pages();
        let mapped = load(&prefix, &order[..end]);
        std::fs::remove_file(&prefix).map_err(|e| BootstrapImageError::Write(format!("{}: {e}", prefix.display())))?;
        kernel = mapped?;
        start = end;
        remaining -= bytes;
        if std::env::var_os("LEAP_LOG_STARTUP").is_some() {
            eprintln!("  kernel.image: checkpointed {end}/{} modules", sections.len());
        }
    }
    save(&kernel, path, sections.len())?;
    Ok(Some(order))
}

/// Resolve display names against this image's installed rows, including renamed copies.
fn register_hidden(input: &mut leap_kernel::parse::Input, entries: Vec<(u32, HiddenNames)>) -> Result<(), String> {
    for (mod_idx, names) in entries {
        names.register(input, mod_idx)?;
    }
    Ok(())
}

/// Register unexposed definitions for modules already present in a loaded bootstrap prefix image.
fn register_prefix_unexposed(
    kernel: &mut Kernel,
    unexposed_defs: &HiddenByModule,
    prefix: &[(NativeModule<u32>, SectionAt)],
) -> Result<(), String> {
    if prefix.is_empty() || unexposed_defs.is_empty() {
        return Ok(());
    }
    let in_prefix: rustc_hash::FxHashSet<u32> = prefix.iter().map(|(m, _)| m.index).collect();
    for (mod_idx, names) in unexposed_defs {
        if in_prefix.contains(mod_idx) {
            names.register(&mut kernel.input, *mod_idx)?;
        }
    }
    Ok(())
}

/// Keep the kernel's error type through both live imports and bootstrap replay.
fn import_artifact(
    input: &mut leap_kernel::parse::Input,
    module: &leap_kernel::parse::artifact::Module<'_>,
    bytes: &[u8],
    hash: crate::artifact::Hash,
) -> Result<(), leap_kernel::error::Error> {
    #[cfg(test)]
    if let Some(e) = IMPORT_FAILURE.take() { return Err(e); }
    input.import_module_artifact(module, bytes, hash).map(drop)
}

/// Read section bytes in parallel batches with `pread` so cold disk I/O overlaps with replay.
fn replay_bootstrap_sections(
    kernel: &mut Kernel,
    partial_axioms: &[(u32, WireName)],
    unexposed_defs: &HiddenByModule,
    tail: &[(NativeModule<u32>, SectionAt)],
) -> Result<(), leap_kernel::error::Error> {
    // An endpoint's image writer replays on the same checking threads as its requests.
    if let Some(slot) = SLOT.get() {
        kernel.input.bind_checkers(slot.checkers.clone());
    }
    let mut names = AxiomNames::new(partial_axioms);
    let mut import = |kernel: &mut Kernel, m: &NativeModule<u32>, bytes: &[u8], hash| -> Result<(), leap_kernel::error::Error> {
        let seen = names.seen(&mut kernel.input, m);
        m.with_kernel_axioms(&mut kernel.input, &seen, |input, m| import_artifact(input, m, bytes, hash))?;
        if let Some(ns) = unexposed_defs.get(&m.index) {
            ns.register(&mut kernel.input, m.index)?;
        }
        Ok(())
    };
    if tail.len() < 16 {
        for (m, at) in tail {
            import(kernel, m, &read_section_bytes(at)?, at.hash)?;
        }
    } else {
        const BATCH: usize = 64;
        std::thread::scope(|scope| -> Result<(), leap_kernel::error::Error> {
            let (tx, rx) = std::sync::mpsc::sync_channel::<Result<Vec<u8>, String>>(BATCH);
            let reader = scope.spawn(move || {
                for chunk in tail.chunks(BATCH) {
                    let batch = crate::build::par::map(chunk, |(_, at)| read_section_bytes(at));
                    for item in batch {
                        if tx.send(item).is_err() {
                            return;
                        }
                    }
                }
            });
            let mut result = Ok(());
            for (m, at) in tail {
                let bytes = match rx.recv() {
                    Ok(Ok(bytes)) => bytes,
                    Ok(Err(e)) => {
                        result = Err(e.into());
                        break;
                    }
                    Err(_) => {
                        result = Err(format!("{}: kernel section reader exited early", at.path.display()).into());
                        break;
                    }
                };
                if let Err(e) = import(kernel, m, &bytes, at.hash) {
                    result = Err(e);
                    break;
                }
            }
            drop(rx);
            reader.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
            result
        })?;
    }
    Ok(())
}

/// The dependencies' kernel image at `path`, mapped.
fn load_bootstrap_image(path: &std::path::Path, sections: &[(u32, crate::artifact::Hash)]) -> Result<(leap_kernel::parse::Input, std::sync::Arc<memmap2::Mmap>), String> {
    load_bootstrap_image_with(path, sections, memmap2::Advice::Random)
}

fn bootstrap_threads() -> std::num::NonZeroUsize {
    let n = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get).clamp(1, 4);
    std::num::NonZeroUsize::new(n).unwrap()
}

fn load_bootstrap_image_with(
    path: &std::path::Path,
    sections: &[(u32, crate::artifact::Hash)],
    advice: memmap2::Advice,
) -> Result<(leap_kernel::parse::Input, std::sync::Arc<memmap2::Mmap>), String> {
    let map = map_image_with(path, advice)?;
    let input = leap_kernel::snapshot::load_bootstrap_mapped(map.clone(), sections, crate::artifact::toolchain(), bootstrap_threads())
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((input, map))
}

/// The dependencies' kernel image at `path`, mapped, as an import root's kernel.
fn load_root_image(path: &std::path::Path, sections: &[(u32, crate::artifact::Hash)]) -> Result<(leap_kernel::parse::Input, std::sync::Arc<memmap2::Mmap>), String> {
    let cached = ROOT_IMAGE_CACHE.lock().unwrap().as_ref().filter(|(p, _)| p == path).and_then(|(_, w)| w.upgrade());
    let map = match cached {
        Some(m) => m,
        None => {
            let m = map_image(path)?;
            *ROOT_IMAGE_CACHE.lock().unwrap() = Some((path.to_path_buf(), std::sync::Arc::downgrade(&m)));
            m
        }
    };
    let input = leap_kernel::snapshot::load_bootstrap_mapped_root(map.clone(), sections, crate::artifact::toolchain(), std::num::NonZeroUsize::MIN)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((input, map))
}

fn map_image(path: &std::path::Path) -> Result<std::sync::Arc<memmap2::Mmap>, String> {
    // Checks read the image's records scattered over it: readahead around each fault would leave most of the image
    // resident in every worker.
    map_image_with(path, memmap2::Advice::Random)
}

fn map_image_with(path: &std::path::Path, advice: memmap2::Advice) -> Result<std::sync::Arc<memmap2::Mmap>, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let map = crate::artifact::map_immutable(&file).map_err(|e| format!("{}: {e}", path.display()))?;
    map.advise(advice).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(std::sync::Arc::new(map))
}

/// Enter import root `index` over `imports` in a root's kernel: the checkpoint its view lasts in.
fn enter_root(
    kernel: &mut Kernel,
    index: u32,
    name: &str,
    imports: &[u32],
    partial_axioms: &[(u32, WireName)],
    expose_all: bool,
    expose_private_of: &[u32],
) -> Result<leap_kernel::parse::Checkpoint, String> {
    let partial_axioms: Vec<_> = partial_axioms.iter().map(|(owner, name)| (*owner, kernel_name(&mut kernel.input, name))).collect();
    let checkpoint = kernel.input.checkpoint().map_err(|e| kernel.to.input_error(e))?;
    match kernel.input.enter_root_view(index, name, imports, &partial_axioms, expose_all, expose_private_of) {
        Ok(()) => Ok(checkpoint),
        Err(e) => {
            kernel.input.rollback(checkpoint).map_err(|e| e.to_string())?;
            Err(e.to_string())
        }
    }
}

/// Read a kernel section slice directly with `pread` (no `mmap`/`munmap` or `MADV_RANDOM` fault storms on sequential reads).
fn read_section_bytes(at: &SectionAt) -> Result<Vec<u8>, String> {
    use std::os::unix::fs::FileExt;
    let len = usize::try_from(at.len)
        .map_err(|_| format!("{}: the kernel section length overflows usize", at.path.display()))?;
    let file = std::fs::File::open(&at.path).map_err(|e| format!("{}: {e}", at.path.display()))?;
    let mut bytes = vec![0u8; len];
    file.read_exact_at(&mut bytes, at.offset)
        .map_err(|e| format!("{}: {e}", at.path.display()))?;
    Ok(bytes)
}

/// Install `module` from the kernel section at `at`. The kernel validates and replays the bytes it is handed.
fn import_section(kernel: &mut Kernel, module: &NativeModule, at: &SectionAt) -> Result<(), String> {
    let bytes = read_section_bytes(at)?;
    module.with_kernel(&mut kernel.input, |input, m| import_artifact(input, m, &bytes, at.hash))
        .map_err(|e| kernel.to.input_error(e))?;
    module.unexposed_defs.register(&mut kernel.input, module.index)
}

fn release_checking_memory(kernel: &mut Kernel) -> Result<(), String> {
    kernel.input.release_checking_memory().map_err(|e| e.to_string())?;
    let _ = kernel.input.take_large_checking_release();
    collect_pages();
    Ok(())
}

/// Return freed allocator pages to the system (mimalloc's `mi_collect(true)`).
pub(crate) fn collect_pages() { leap_sys::allocator::collect(true); }

/// Switch a forked child's default mimalloc heap so post-fork allocations do not CoW-dirty inherited slabs.
pub(crate) fn allocator_after_fork() { leap_sys::allocator::after_fork(); }

fn reset_request_terms(kernel: &mut Kernel, store: &mut Store) {
    kernel.to.reset();
    store.ex.rewind();
    store.ex.release_unused_pages();
    store.lv.rewind();
}

pub fn serve() {
    super::configure_rules();
    let parent = std::env::var("LEAP_KERNEL_PARENT_PID").ok().and_then(|v| v.parse::<i32>().ok());
    if !leap_sys::process::harden_kernel_worker(parent) {
        leap_sys::process::exit_now(1);
    }
    if std::env::var_os("LEAP_NO_INSTR").is_some() {
        crate::instr::disable();
    }
    // The base runs on a thread of its own, which carries its endpoint's name (the process's main thread names the
    // process): the first slot's.
    let result = starter().and_then(|()| std::thread::Builder::new().name(endpoint_name(0)).stack_size(crate::stack::STACK_BYTES)
        .spawn(|| run(Box::new(BufReader::new(std::io::stdin().lock())), Box::new(BufWriter::new(std::io::stdout().lock()))))
        .map_err(|e| format!("start the kernel's base thread: {e}"))
        .and_then(|base| base.join().unwrap_or_else(|_| Err("the kernel's base thread panicked".into()))));
    // A worker ends without the thread-local destructors and exit handlers `std::process::exit` runs, while its
    // sessions' threads may still run.
    let code = match result {
        Ok(()) => 0,
        Err(e) => { eprintln!("{e}"); 1 }
    };
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    leap_sys::process::exit_now(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_kernel_slots_preserve_imports_and_partial_owners() {
        let module = NativeModule {
            index: 4, name: "Target".into(),
            imports: vec![(0, [1; 32]), (1, [2; 32]), (2, [3; 32]), (3, [4; 32])],
            partial_axioms: vec![(2, vec![]), (3, vec![])],
            expose_all: false,
            expose_private_of: vec![1, 3],
            unexposed_defs: Default::default(),
        };
        let mut sources = KernelSources::default();
        assert_eq!(sources.image_module(module.clone()), module);
        // The image has siblings at 1 and 3. The packed set orders its imports
        // differently and the first newly built module follows all five slots.
        sources.image_slots = Some((vec![0, 4, 2], 5));
        let mapped = sources.image_module(module);
        assert_eq!(mapped.index, 6);
        assert_eq!(mapped.imports, vec![(0, [1; 32]), (4, [2; 32]), (2, [3; 32]), (5, [4; 32])]);
        assert_eq!(mapped.partial_axioms, vec![(2, vec![]), (5, vec![])]);
        assert_eq!(mapped.expose_private_of, vec![4, 5]);
        let hidden: HiddenNames = vec![vec![Component::Str("hidden".into())]].into();
        sources.unexposed_defs.insert(1, hidden.clone());
        sources.unexposed_defs.insert(3, hidden.clone());
        assert_eq!(sources.image_hidden(&sources.unexposed_defs, &[(4, [2; 32])]), vec![(4, hidden)]);
    }

    /// A kernel for a test's checks, on the calling thread as an endpoint of its own (its cancellation flag).
    fn test_kernel() -> Kernel {
        super::super::configure_rules();
        Endpoint::local();
        Kernel { input: leap_kernel::parse::Input::new(std::num::NonZeroUsize::MIN), to: super::super::ToKernel::new() }
    }

    const fn h(heartbeats: u64) -> CheckLimit { CheckLimit { heartbeats, max_rec_depth: 0 } }
    use crate::expr::BI;

    fn check(packet: Vec<u8>) -> Request {
        Request::Check(packet, Vec::new())
    }

    #[test]
    fn staged_limits_follow_the_written_declaration() {
        let mut st = Store::empty();
        let a = Const { name: st.names.of("a"), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let b = Const { name: st.names.of("b"), ..a.clone() };
        let zero = CheckLimit { heartbeats: 0, max_rec_depth: 811 };
        let local = CheckLimit { heartbeats: 31_789_000, max_rec_depth: 812 };
        let staged = [(a.clone(), zero), (b, local)];
        let outer = CheckLimit { heartbeats: 20_000_000, max_rec_depth: 647 };
        let mut prefix = [outer, outer];
        let (_, written) = Writer::transport_ordered(&st, &[&a, &staged[0].0, &staged[1].0]);
        Budget::apply_staged(&mut prefix, &written, &staged);
        assert_eq!(prefix, [outer, local]);
        Budget::apply_staged(&mut prefix, &[&staged[1].0, &staged[0].0], &staged);
        assert_eq!(prefix, [local, zero]);
    }

    #[test]
    fn transport_budgets_follow_deduplicated_inductive_order() {
        let mut st = Store::empty();
        let prop = st.prop();
        let axiom = Const { name: st.names.of("Budget.axiom"), lparams: vec![], ty: prop,
            kind: Kind::Axiom, unsafe_: false };
        let root = st.names.of("Budget.Unit");
        let ctor = st.names.str(root, "mk");
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let unit = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, lparams: vec![], ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false };
        let (packet, written) = Writer::transport_ordered(&st, &[&axiom, &axiom, &constructor, &block, &constructor]);
        let budgets: Vec<CheckLimit> = written.iter().map(|c| h(if c.name == axiom.name { 1_000_000 } else { 2_000_000 })).collect();
        assert_eq!(written.iter().map(|c| c.name).collect::<Vec<_>>(), [axiom.name, root, ctor]);
        let (mut st, decoded) = crate::ingest::read_module(st, &packet);
        assert_eq!(decoded.iter().map(|c| c.name).collect::<Vec<_>>(), [axiom.name, root, ctor]);
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32],
            imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        kernel.input.begin_module_artifact(&module).unwrap();
        assert!(check_recovering(&mut kernel, &mut st, &decoded.iter().collect::<Vec<_>>(), &budgets).unwrap().is_empty());

        let recursor = Const { name: st.names.of("Budget.Unit.rec"), lparams: vec![], ty: prop,
            kind: Kind::Rec { all: vec![root], nparams: 0, nindices: 0, nmotives: 0,
                nminors: 0, rules: vec![], k: false }, unsafe_: false };
        let (packet, written) = Writer::transport_ordered(&st, &[&block, &constructor, &recursor, &recursor]);
        let (_, decoded) = crate::ingest::read_module(st, &packet);
        assert_eq!(written.iter().map(|c| c.name).collect::<Vec<_>>(),
            decoded.iter().map(|c| c.name).collect::<Vec<_>>());
    }

    #[test]
    fn differing_budgets_keep_mutual_definitions_together() {
        let mut st = Store::empty();
        let prop = st.prop();
        let names = ["Budget.unsafeA", "Budget.unsafeB", "Budget.partialA", "Budget.partialB"]
            .map(|n| st.names.of(n));
        let values = names.map(|n| st.cnst(n, &[]));
        let cs: Vec<Const> = (0..4).map(|i| Const {
            name: names[i], lparams: vec![], ty: prop,
            kind: Kind::Def { value: values[i ^ 1], hints: Hints::Opaque,
                all: Block::Mutual(names[(i / 2) * 2..(i / 2) * 2 + 2].to_vec()), partial: i >= 2 },
            unsafe_: i < 2,
        }).collect();
        let refs: Vec<&Const> = cs.iter().collect();
        assert_eq!(units(&st, &refs).iter().map(Vec::len).collect::<Vec<_>>(), [2, 2]);
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32],
            imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        kernel.input.begin_module_artifact(&module).unwrap();
        assert!(check_recovering(&mut kernel, &mut st, &refs, &[h(1_000_000), h(2_000_000), h(3_000_000), h(4_000_000)]).unwrap().is_empty());
    }

    #[test]
    fn asynchronous_check_obeys_its_declaration_budget() {
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let two = st.lv.succ(one);
        let sort_one = st.sort(one);
        let sort_two = st.sort(two);
        let mut value = sort_one;
        let mut definitions = Vec::new();
        for i in 0..8 {
            let name = st.names.of(&format!("type_{i}"));
            definitions.push(Const { name, lparams: vec![], ty: sort_two,
                kind: Kind::Def { value, hints: Hints::Regular(1), all: Block::Alone, partial: false }, unsafe_: false });
            value = st.cnst(name, &[]);
        }
        let name = st.names.of("bounded");
        let c = Const { name, lparams: vec![], ty: value,
            kind: Kind::Def { value: prop, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: false };
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        kernel.input.begin_module_artifact(&module).unwrap();
        let prefix = definitions.iter().collect::<Vec<_>>();
        assert!(check_recovering(&mut kernel, &mut st, &prefix, &[]).unwrap().is_empty());
        // A kernel query can check the declaration in a tentative prefix before
        // normal submission. Retraction must leave the same check for replay.
        let mut layers = Tentative(Vec::new());
        let generous = Budget { prefix: vec![h(1_000_000)], candidates: h(1) };
        layers.layer(&mut kernel, |k| check_within(k, &st, &[&c], None, generous)).unwrap();
        layers.retract(&mut kernel, 0).unwrap();
        let bounded = Budget { prefix: vec![h(1)], candidates: h(0) };
        let error = layers.layer(&mut kernel, |k| check_within(k, &st, &[&c], None, bounded)).unwrap_err();
        assert!(error.contains("deterministic timeout"), "{error}");
        let staged = Budget { prefix: vec![], candidates: h(1) };
        let error = probe_declarations(&mut kernel, &mut st, &[&c], staged, false).unwrap_err();
        assert!(error.contains("deterministic timeout"), "{error}");
        let sibling = Const { name: st.names.of("sibling"), ty: prop, kind: Kind::Axiom, ..c.clone() };
        let refused = check_recovering(&mut kernel, &mut st, &[&c, &sibling], &[h(1), h(1)]).unwrap();
        assert_eq!(refused.len(), 1, "{refused:?}");
        assert_eq!(refused[0].name(&mut st), c.name);
        assert!(refused[0].report.as_ref().is_some_and(crate::kernel::report::Report::exhausted));
        assert_eq!(refused[0].fallback, Fallback::None);
        // The rejected declaration was not installed. An independent unlimited
        // declaration with its name can use the sibling checked in this batch.
        let ty = st.cnst(sibling.name, &[]);
        let retry = Const { ty, kind: Kind::Axiom, ..c };
        assert!(check_recovering(&mut kernel, &mut st, &[&retry], &[h(0)]).unwrap().is_empty());
    }

    #[test]
    fn only_a_heartbeat_timeout_exhausts_recovery() {
        use crate::kernel::report::{Exception, Report};
        for exception in [Exception::Interrupted, Exception::DeepRecursion, Exception::Other("deterministic timeout".into())] {
            assert!(!Report::without_terms(exception).exhausted());
        }
        assert!(Report::without_terms(Exception::DeterministicTimeout).exhausted());
    }

    fn register(index: u32) -> Request {
        Request::RegisterModule { index, name: format!("Module{index}") }
    }

    /// Module `index` without imports.
    fn native(index: u32) -> NativeModule {
        NativeModule { index, name: format!("Module{index}"), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }
    }

    /// The kernel section's fixture for the artifacts' format (`artifact::FORMAT`): an axiom, a definition, a theorem,
    /// an opaque constant with universe parameters, and an inductive type whose recursor the kernel makes, committed.
    #[test]
    fn kernel_section_format() {
        let mut st = Store::empty();
        let u = st.names.of("u");
        let lu = st.lv.param(u);
        let level = st.lv.succ(lu);
        let sort = st.sort(level);
        let prop = st.prop();
        let root = st.names.of("Format.Unit");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let ax = Const { name: st.names.of("Format.ax"), lparams: vec![u], ty: sort, kind: Kind::Axiom, unsafe_: false };
        let ax_ref = st.cnst(ax.name, &[lu]);
        let def = Const { name: st.names.of("Format.def"), lparams: vec![u], ty: sort, kind: Kind::Def { value: ax_ref, hints: Hints::Regular(2), all: Block::Alone, partial: false }, unsafe_: false };
        let p = Const { name: st.names.of("Format.p"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let p_ref = st.cnst(p.name, &[]);
        let h = Const { name: st.names.of("Format.h"), lparams: vec![], ty: p_ref, kind: Kind::Axiom, unsafe_: false };
        let h_ref = st.cnst(h.name, &[]);
        let thm = Const { name: st.names.of("Format.thm"), lparams: vec![], ty: p_ref, kind: Kind::Thm { value: h_ref.into(), all: Block::Alone }, unsafe_: false };
        let opaque = Const { name: st.names.of("Format.opaque"), lparams: vec![u], ty: sort, kind: Kind::Opaque { value: ax_ref, all: Block::Alone }, unsafe_: false };
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let block = Const { name: root, lparams: vec![], ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, lparams: vec![], ty: unit, kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false };
        // The section names the toolchain identity, which the format's hashes make: the fixture names none.
        let mut kernel = test_kernel();
        kernel.input.name_native_module(0, "Module0").unwrap();
        let module = leap_kernel::parse::artifact::Module { index: 0, name: "Module0", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let checkpoint = kernel.input.begin_module_artifact(&module).unwrap();
        assert!(check_recovering(&mut kernel, &mut st, &[&ax, &def, &p, &h, &thm, &opaque], &[]).unwrap().is_empty());
        kernel.inductive(&mut st, &[block, constructor]).unwrap();
        let section = kernel.input.commit_module_artifact(checkpoint, &module, Provenance::Source.kernel()).unwrap();
        crate::artifact::assert_format("kernel", &section.bytes);
    }

    /// A dependency, a module checked over it, and both installed again by a fresh kernel from their sections alone.
    #[test]
    fn sections_install_what_their_modules_committed() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let a_ref = st.cnst(a.name, &[]);
        let b = Const { name: st.names.of("b"), lparams: vec![], ty: prop, kind: Kind::Def { value: a_ref, hints: Hints::Regular(1), all: Block::Alone, partial: false }, unsafe_: false };
        let mut first = Vec::new();
        for request in [register(0), register(1), Request::BeginModule(native(0)), check(Writer::transport(&st, &[&a])),
            Request::CommitModule(Provenance::Source)] {
            send(&mut first, &request).unwrap();
        }
        let new_kernel = || test_kernel();
        let section = |result: Result<Vec<u8>, RequestError>| { let mut bytes = result.unwrap(); let rest = bytes.split_off(32); (<[u8; 32]>::try_from(bytes).unwrap(), rest) };
        let dir = std::env::temp_dir().join(format!("leap-sections-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str, (hash, bytes): &([u8; 32], Vec<u8>)| {
            let path = dir.join(name);
            std::fs::write(&path, bytes).unwrap();
            SectionAt { path, offset: 0, len: bytes.len() as u64, hash: *hash }
        };
        let run = |stream: Vec<u8>| { let mut output = Vec::new(); requests(&mut new_kernel(), &mut stream.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap(); output };
        // The dependency's section first: module 1 names its hash.
        send(&mut first, &Request::Quit).unwrap();
        let output = run(first);
        let mut output = output.as_slice();
        for _ in 0..4 { assert!(receive::<Response>(&mut output).unwrap().result.unwrap().is_empty()); }
        let dependency = section(receive::<Response>(&mut output).unwrap().result);
        // Module 1 is checked by a kernel that installed its dependency from the section, written where an artifact would hold it.
        let module1 = NativeModule { imports: vec![(0, dependency.0)], ..native(1) };
        let mut second = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &dependency)), Request::BeginModule(module1.clone()),
            check(Writer::transport(&st, &[&b])), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let output = run(second);
        let mut output = output.as_slice();
        for _ in 0..5 { assert!(receive::<Response>(&mut output).unwrap().result.unwrap().is_empty()); }
        let built = section(receive::<Response>(&mut output).unwrap().result);
        // A fresh kernel installs both from their sections.
        let mut third = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &dependency)), Request::ImportSection(module1, at("1", &built)),
            Request::Declared(name(&st, a.name)), Request::Declared(name(&st, b.name)), Request::Quit] {
            send(&mut third, &request).unwrap();
        }
        let output = run(third);
        let mut output = output.as_slice();
        for _ in 0..4 { receive::<Response>(&mut output).unwrap().result.unwrap(); }
        for expected in [vec![1], vec![1]] {
            assert_eq!(receive::<Response>(&mut output).unwrap().result.unwrap(), expected);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn module_rollback_discards_checked_commands_before_a_standin() {
        let mut st = Store::empty();
        let prop = st.prop();
        let sort_level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(sort_level);
        let kept = Const { name: st.names.of("kept"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let pending = Const { name: st.names.of("pending"), ..kept.clone() };
        let standin = Const { ty: sort, ..pending.clone() };
        // Refused, and no replacement is accepted either: its type names no constant.
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad = Const { name: st.names.of("bad"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..kept.clone() };
        let mut input = Vec::new();
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        // Module 1's build fails and is rolled back; it is entered again for its stand-in.
        for request in [register(0), register(1), Request::BeginModule(native(0)), check(packet(&kept)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), check(packet(&pending)), check(packet(&bad)), Request::RollbackModule,
            Request::Declared(name(&st, kept.name)), Request::Declared(name(&st, pending.name)), Request::Declared(name(&st, bad.name)),
            Request::BeginModule(native(1)), check(packet(&standin)), Request::CommitModule(Provenance::StandIn),
            Request::Declared(name(&st, pending.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for _ in 0..9 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        for expected in [vec![1], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        for _ in 0..3 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        let Response { result, .. } = receive(&mut output).unwrap();
        assert_eq!(result.unwrap(), [1]);
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 2);
    }

    #[test]
    fn queries_discard_their_auxiliaries_and_a_module_rollback_discards_the_rest() {
        let mut st = Store::empty();
        let prop = st.prop();
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let aux = Const { name: st.names.of("aux"), ..prefix.clone() };
        let value = st.cnst(aux.name, &[]);
        let ill_typed = st.app(prop, prop);
        let query = |value| Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..prefix.clone() };
        let mut input = Vec::new();
        for request in [register(3), Request::BeginModule(native(3)), check(Writer::transport(&st, &[&prefix])),
            Request::KernelQuery(Writer::transport(&st, &[&aux, &query(value)]), 0, super::super::Op::Check),
            Request::KernelQuery(Writer::transport(&st, &[&aux, &query(ill_typed)]), 0, super::super::Op::Check),
            check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, suffix.name)),
            Request::Declared(name(&st, aux.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, true, false, true, true] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![0], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 0);
    }

    #[test]
    fn refusals_are_taken_by_name_and_the_others_kept_in_order() {
        let mut st = Store::empty();
        let [a, b, c] = ["a", "b", "c"].map(|n| st.names.of(n));
        let refusal = |n| Refusal { name: name(&st, n), message: String::new(), report: None, fallback: Fallback::None };
        let mut refused = vec![refusal(a), refusal(b), refusal(c)];
        let taken = take_named(&mut refused, &[name(&st, c), name(&st, a)]);
        assert!(taken.iter().map(|r| r.name.clone()).eq([name(&st, a), name(&st, c)]));
        assert!(refused.iter().map(|r| r.name.clone()).eq([name(&st, b)]));
    }

    #[test]
    fn retracted_layers_are_submitted_again_and_settled_ones_are_not() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("a"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let b = Const { name: st.names.of("b"), ..a.clone() };
        let c = Const { name: st.names.of("c"), ..a.clone() };
        let env = Env::new(vec![a.clone(), b.clone()]);
        let names = |cs: Vec<&Const>| cs.iter().map(|c| c.name).collect::<Vec<_>>();
        let mut kept = Kept::default();
        kept.begin_module();
        kept.add_layer(&st, &env, &[&a]);
        kept.add_layer(&st, &env, &[&b]);
        assert!(kept.unchecked(&st, &[&a, &b], &env).is_empty());
        // Dropping `b` retracts its layer only; dropping `a` would retract both.
        assert_eq!(kept.layer_holding(&[b.name]), Some(1));
        assert_eq!(kept.layer_holding(&[c.name]), None);
        kept.retract(&env, 1);
        assert_eq!(names(kept.unchecked(&st, &[&a, &b], &env)), [b.name]);
        kept.settle();
        assert_eq!(kept.layer_holding(&[a.name]), None);
        // A candidate the environment does not have yet is confirmed by position once published, in its layer.
        kept.add_layer(&st, &env, &[&c]);
        let published = Env::new(vec![a.clone(), b.clone(), c.clone()]);
        assert!(kept.resolve(&st, &published, &mut Vec::new()).is_empty());
        assert!(kept.unchecked(&st, &[&c], &published).is_empty());
        kept.retract(&published, 0);
        assert_eq!(names(kept.unchecked(&st, &[&a, &c], &published)), [c.name]);
        kept.add_layer(&st, &published, &[&c]);
        kept.rollback_module();
        assert_eq!(names(kept.unchecked(&st, &[&a, &c], &published)), [a.name, c.name]);
    }

    /// A check confirms the constant it checked, never another constant of the same name: a candidate checked while
    /// the name is the environment's earlier constant confirms nothing of it, and the axiom the kernel holds for a
    /// refused installation confirms the axiom, not the refused declaration the environment keeps.
    #[test]
    fn retracted_proofs_keep_auxiliaries_before_the_reserved_signature() {
        let mut st = Store::empty();
        let ty = st.prop();
        let mut decl = |n: &str| Const { name: st.names.of(n), lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let [a, b, x, y] = ["a", "b", "x", "y"].map(&mut decl);
        let env = Env::new(vec![a.clone(), b.clone(), x.clone(), y.clone()]);
        let mut kept = Kept::default();
        kept.begin_module();
        kept.order_proof(&env, 0, &[x.clone(), a.clone(), y.clone()]);
        kept.parked.insert(Installation { index: 1, name: b.name });
        let cs = [&x, &a, &y];
        let replay = kept.with_parked(&st, (&env).into(), &cs);
        assert!(replay.iter().map(|c| c.name).eq([x.name, a.name, y.name, b.name]));
        kept.parked.extend([0, 2, 3].map(|index| Installation { name: env.name_at(index), index }));
        let replay = kept.with_parked(&st, (&env).into(), &[]);
        assert!(replay.iter().map(|c| c.name).eq([x.name, a.name, y.name, b.name]));
        kept.rollback_module();
        assert!(kept.proof_order.is_empty());
    }

    #[test]
    fn confirmations_follow_the_checked_constant() {
        let mut st = Store::empty();
        let prop = st.prop();
        let other = st.names.of("T");
        let other = st.cnst(other, &[]);
        let n = st.names.of("n");
        let first = Const { name: n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let second = Const { ty: other, ..first.clone() };
        let names = |cs: Vec<&Const>| cs.iter().map(|c| c.name).collect::<Vec<_>>();
        let env = Env::new(vec![first.clone()]);
        let mut kept = Kept::default();
        kept.begin_module();
        kept.add_layer(&st, &env, &[&second]);
        assert!(kept.resolve(&st, &env, &mut Vec::new()).is_empty());
        assert_eq!(names(kept.unchecked(&st, &[&first], &env)), [n]);
        kept.retract(&env, 0);
        // `first` is refused and the kernel holds `second` for it.
        kept.held.insert(0, second.clone());
        kept.add_layer(&st, &env, &[&second]);
        assert_eq!(names(kept.unchecked(&st, &[&first], &env)), [n]);
        assert!(kept.unchecked(&st, &[&second], &env).is_empty());

        // A retracted installation waits for its own branch even if another branch defines its name.
        let mut env = env;
        env.push_repeated(second);
        let retracted = kept.retract(&env, 0);
        kept.parked.extend(retracted);
        assert!(kept.with_parked(&st, (&env).into(), &[]).is_empty());
        env.point(0);
        let earlier = kept.with_parked(&st, (&env).into(), &[]);
        assert_eq!(earlier.len(), 1);
        assert!(std::ptr::eq(earlier[0], env.at(&st, 0)));
        kept.remove_replayed((&env).into(), &earlier);
        assert!(kept.parked.is_empty());
    }

    /// An import root's kernel has the build module's constants only through its imports' sections. A root's
    /// declaration identical to a constant the module had when the root was made is confirmed at the root's own
    /// position once published, never at the module's, and a retraction parks only the root's installation, which an
    /// environment version of the root without it does not replay.
    #[test]
    fn a_roots_kernel_confirms_and_parks_only_its_own_positions() {
        let mut st = Store::empty();
        let prop = st.prop();
        let q = Const { name: st.names.of("Quot"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        // The build module's `Quot`; the root is made after it.
        let mut env = Env::new(vec![q.clone()]);
        let own_from = env.len();
        let mut kept = Kept::default();
        // From the module's first position on, the module's identical constant would count as the checked one.
        assert!(kept.key(&st, &env, &q) == Some(Confirmed::At(0)));
        kept.add_layer(&st, Declarations::branch(&env, None, own_from), &[&q]);
        assert!(kept.confirmed.is_empty());
        let i = env.push_repeated(q.clone());
        assert!(kept.resolve(&st, Declarations::branch(&env, None, own_from), &mut Vec::new()).is_empty());
        assert!(kept.confirmed.contains(&Confirmed::At(i)) && !kept.confirmed.contains(&Confirmed::At(0)));
        let parked = kept.retract(&env, 0);
        assert!(parked == [Installation { name: q.name, index: i }]);
        kept.parked.extend(parked);
        env.point(0);
        assert!(kept.with_parked(&st, Declarations::branch(&env, None, own_from), &[]).is_empty());
        env.point(i);
        assert_eq!(kept.with_parked(&st, Declarations::branch(&env, None, own_from), &[]).len(), 1);
    }

    /// Kernel declaration tracking must decode lazy dependency constants on demand instead of panicking when
    /// checking a candidate whose name already exists in a lazy dependency snapshot.
    #[test]
    fn lazy_dependency_constants_decode_on_demand_in_declarations_and_kept() {
        let mut st = Store::empty();
        let a_name = st.names.of("LazyKernel.A");
        let prop = st.prop();
        let ax = Const { name: a_name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let src_env = Env::new(vec![ax.clone()]);
        let cs = [src_env.at(&st, 0)];
        let const_bytes = crate::build::const_section::write(&st, &cs, &src_env);

        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::env::temp_dir().join(format!("leap-kernel-lazy-{}-{nonce}", std::process::id()));
        let store_dir = root.join("artifacts");
        let snap_dir = root.join("snap");
        let header = crate::artifact::Header {
            module: "LazyKernel".into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
        };
        let hash = crate::artifact::store(&store_dir, &header, &[], &[(crate::artifact::Section::Constants, &const_bytes)]).unwrap();
        let art = crate::artifact::Artifact::open(&store_dir, &hash).unwrap();
        let (off, len, _) = art.place(crate::artifact::Section::Constants).unwrap();
        drop(art);

        let mut const_index = vec![u32::MAX; a_name.0 as usize + 1];
        const_index[a_name.0 as usize] = 0;
        let spec = crate::env::LazyDepsSpec {
            fallback_artifacts_dir: &store_dir,
            modules: &[(hash, off as u64, len as u64)],
            consts: &[(a_name, 0, 0, 0)],
            wf_lazy: &[],
            structural_lazy: &[],
            const_index: &const_index,
            module_recs: &[crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 1] }],
            repeated: &[],
            modules_txt: "LazyKernel\n",
            imports_txt: "\n",
            visibility_jsonl: "{\"module\":false,\"absent\":[],\"axioms\":[]}\n",
            export_format: "leap-artifact-test\n",
        };
        crate::env::save_lazy_deps(&snap_dir, &st.names, st.names.len() as u32, &spec).unwrap();
        let (st2, env2, _) = crate::env::load_in(&snap_dir, Some(&store_dir));
        let decls = Declarations::branch(&env2, None, 0);
        let (idx, decoded) = decls.get_indexed(&st2, a_name).expect("lazy dependency constant");
        assert_eq!(idx, 0);
        assert_eq!(decoded.name, a_name);
        let kept = Kept::default();
        assert!(kept.key(&st2, decls, decoded) == Some(Confirmed::At(0)));
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn tentative_layers_are_checked_once_and_retracted_or_kept() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let other = Const { name: st.names.of("other"), ..good.clone() };
        let after = Const { name: st.names.of("after"), ..good.clone() };
        let bad = Const { name: st.names.of("bad"), kind: Kind::Thm { value: prop.into(), all: Block::Alone }, ..good.clone() };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let declared = |c: &Const| Request::Declared(name(&st, c.name));
        let mut input = Vec::new();
        for request in [register(1), Request::BeginModule(native(1)), Request::Tentative(packet(&bad), None, Budget::NONE), Request::Tentative(packet(&good), None, Budget::NONE),
            Request::Retract(0), declared(&good), Request::Tentative(packet(&good), None, Budget::NONE), Request::Tentative(packet(&other), None, Budget::NONE),
            // A checked batch is a layer too: retracting it keeps the earlier ones.
            Request::Retract(1), declared(&other), declared(&good), check(packet(&after)), Request::Retract(1),
            Request::CommitModule(Provenance::Source), declared(&good), declared(&other), declared(&after), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        // `None`: an accepted request whose answer is the module's section.
        let expected: [Option<Result<Vec<u8>, ()>>; 17] = [Some(Ok(vec![])), Some(Ok(vec![])), Some(Err(())), Some(Ok(vec![])), Some(Ok(vec![])),
            Some(Ok(vec![0])), Some(Ok(vec![])), Some(Ok(vec![])), Some(Ok(vec![])), Some(Ok(vec![0])), Some(Ok(vec![1])), Some(Ok(vec![])),
            Some(Ok(vec![])), None, Some(Ok(vec![1])), Some(Ok(vec![0])), Some(Ok(vec![0]))];
        for (i, e) in expected.into_iter().enumerate() {
            let Response { result, .. } = receive(&mut output).unwrap();
            match e {
                Some(e) => assert_eq!(result.map_err(|_| ()), e, "response {i}"),
                None => { result.unwrap(); }
            }
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 1);
    }

    /// A module that declares a name an unrelated module already declared gets its own copy. Once a tentative layer
    /// installs that copy, retracting a later layer keeps it, and the module's batch resubmits the declaration as an
    /// identical one.
    #[test]
    fn a_kept_copy_is_redeclared_after_a_later_layer_is_retracted() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = Const { name: st.names.of("x"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let other = Const { name: st.names.of("other"), ..x.clone() };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let mut input = Vec::new();
        for request in [register(0), register(1),
            Request::BeginModule(native(0)), check(packet(&x)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), Request::Tentative(packet(&x), None, Budget::NONE), Request::Tentative(packet(&other), None, Budget::NONE), Request::Retract(1),
            check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for i in 0..11 {
            let Response { result, .. } = receive(&mut output).unwrap();
            let bytes = result.unwrap_or_else(|e| panic!("response {i}: {e:?}"));
            // Responses 3 and 9 are the checks: no refusals. 4 and 10 are sections.
            if i == 3 || i == 9 { assert!(bytes.is_empty(), "response {i} refused: {:?}", bincode::deserialize::<Vec<Refusal>>(&bytes).map(|r| r.len())); }
        }
        assert!(output.is_empty());
    }

    /// A module whose import holds a copy of a name (the import declared it outside the first declarer's closure)
    /// and that declares the name again redeclares that copy, identically.
    #[test]
    fn an_imported_copy_is_redeclared_by_an_importer() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = Const { name: st.names.of("x"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let packet = |c: &Const| Writer::transport(&st, &[c]);
        let section = |result: Result<Vec<u8>, RequestError>| { let mut bytes = result.unwrap(); let rest = bytes.split_off(32); (<[u8; 32]>::try_from(bytes).unwrap(), rest) };
        let mut first = Vec::new();
        for request in [register(0), register(1), register(2),
            Request::BeginModule(native(0)), check(packet(&x)), Request::CommitModule(Provenance::Source),
            Request::BeginModule(native(1)), check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut first, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut first.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for i in 0..8 {
            let Response { result, .. } = receive(&mut output).unwrap();
            if let Err(e) = result { panic!("response {i}: {e:?}") }
        }
        let copy = section(receive::<Response>(&mut output).unwrap().result);
        let module2 = NativeModule { imports: vec![(1, copy.0)], ..native(2) };
        let mut second = Vec::new();
        for request in [Request::BeginModule(module2), check(packet(&x)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let mut output = Vec::new();
        requests(&mut kernel, &mut second.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for i in 0..3 {
            let Response { result, .. } = receive(&mut output).unwrap();
            let bytes = result.unwrap_or_else(|e| panic!("module 2, response {i}: {e:?}"));
            if i == 1 { assert!(bytes.is_empty(), "module 2's check refused its redeclaration: {:?}", bincode::deserialize::<Vec<Refusal>>(&bytes).map(|r| r.len())); }
        }
    }

    #[test]
    fn a_refused_declaration_is_replaced_as_add_as_axiom_does_and_the_batch_goes_on() {
        let mut st = Store::empty();
        let prop = st.prop();
        let first = Const { name: st.names.of("first"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        // Its value is not a proof of its type, which is a proposition: an axiom at the type replaces it.
        let bad_thm = Const { name: st.names.of("badThm"), kind: Kind::Thm { value: prop.into(), all: Block::Alone }, ..first.clone() };
        // Its type names no constant: no replacement is accepted either.
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad_def = Const { name: st.names.of("badDef"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..first.clone() };
        let after = Const { name: st.names.of("after"), ..first.clone() };
        let declared = |c: &Const| Request::Declared(name(&st, c.name));
        let mut input = Vec::new();
        for request in [register(1), Request::BeginModule(native(1)), check(Writer::transport(&st, &[&first, &bad_thm, &bad_def, &after])), Request::CheckDetails,
            Request::CommitModule(Provenance::Source), declared(&first), declared(&bad_thm), declared(&bad_def), declared(&after), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for _ in 0..2 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        let Response { result, .. } = receive(&mut output).unwrap();
        assert_eq!(result.unwrap(), CHECK_DETAILS);
        let Response { result, .. } = receive(&mut output).unwrap();
        let refused: Vec<Refusal> = bincode::deserialize(&result.unwrap()).unwrap();
        let got: Vec<(Name, Fallback)> = refused.iter().map(|r| (r.name(&mut st), r.fallback)).collect();
        assert_eq!(got, [(bad_thm.name, Fallback::AtType), (bad_def.name, Fallback::None)]);
        let Response { result, .. } = receive(&mut output).unwrap();
        result.unwrap();
        for expected in [vec![1], vec![1], vec![0], vec![1]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
    }

    #[test]
    fn a_declaration_refused_without_replacement_leaves_the_module_transaction_usable() {
        let mut st = Store::empty();
        let prop = st.prop();
        let good = Const { name: st.names.of("good"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let nope = st.names.of("Nope");
        let nope = st.cnst(nope, &[]);
        let bad = Const { name: st.names.of("bad"), ty: nope, kind: Kind::Def { value: nope, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..good.clone() };
        let mut input = Vec::new();
        for request in [register(4), Request::BeginModule(native(4)), check(Writer::transport(&st, &[&bad])),
            check(Writer::transport(&st, &[&good])), Request::CommitModule(Provenance::Source),
            Request::Declared(name(&st, good.name)), Request::Declared(name(&st, bad.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for success in [true, true, true, true, true] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success, "{result:?}");
        }
        for expected in [vec![1], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn a_module_rollback_discards_inductive_blocks_and_the_declarations_around_them() {
        let mut st = Store::empty();
        let prop = st.prop();
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let prefix = Const { name: st.names.of("prefix"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let suffix = Const { name: st.names.of("suffix"), ..prefix.clone() };
        let block = Const { name: root, ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 }, ..prefix.clone() };
        let constructor = Const { name: ctor, ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..prefix.clone() };
        let mut input = Vec::new();
        for request in [register(5), Request::BeginModule(native(5)), check(Writer::transport(&st, &[&prefix])),
            Request::Inductive(Writer::transport(&st, &[&block, &constructor])),
            check(Writer::transport(&st, &[&suffix])), Request::RollbackModule,
            Request::Declared(name(&st, prefix.name)), Request::Declared(name(&st, root)),
            Request::Declared(name(&st, ctor)), Request::Declared(name(&st, suffix.name)), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for _ in 0..6 {
            let Response { result, .. } = receive(&mut output).unwrap();
            result.unwrap();
        }
        for expected in [vec![0], vec![0], vec![0], vec![0]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
    }

    #[test]
    fn request_universes_are_reclaimed_without_reusing_kernel_memos() {
        let mut source = Store::empty();
        let mut decoded = Store::empty();
        decoded.lv.checkpoint();
        let mut kernel = test_kernel();
        for i in 1..64 {
            let u = source.names.num(Name::ANON, i);
            let level = source.lv.param(u);
            let level = source.lv.succ(level);
            let ty = source.sort(level);
            let c = Const { name: source.names.num(Name::ANON, i + 64), lparams: vec![u], ty, kind: Kind::Axiom, unsafe_: false };
            let (store, cs) = crate::ingest::read_module(decoded, &Writer::transport(&source, &[&c]));
            decoded = store;
            kernel.check(&decoded, &cs.iter().collect::<Vec<_>>()).unwrap();
            reset_request_terms(&mut kernel, &mut decoded);
            assert_eq!(decoded.lv.len(), 1);
            assert_eq!(decoded.lv.list_len(), 1);
            assert!(kernel.declared(&decoded, cs[0].name));
        }
        assert_eq!(kernel.input.count(), 63);
    }

    #[test]
    fn completed_inductive_blocks_are_not_resent_with_later_declarations() {
        let mut st = Store::empty();
        let root = st.names.of("Unit");
        let ctor = st.names.str(root, "mk");
        let instance = st.names.of("unit");
        let level = st.lv.succ(crate::level::LevelStore::ZERO);
        let sort = st.sort(level);
        let ty = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: sort,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, ty,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, ..block.clone() };
        let value = Const { name: instance, ty, kind: Kind::Axiom, ..block.clone() };
        let cs = [&block, &constructor, &value];
        let env = Env::new(cs.iter().map(|c| (*c).clone()).collect());
        let at = |n| Confirmed::At(env.index_of(n).unwrap());
        let mut kept = Kept { confirmed: [at(root), at(ctor)].into_iter().collect(), ..Kept::default() };
        let pending = kept.unchecked(&st, &cs, &env);
        assert_eq!(pending.iter().map(|c| c.name).collect::<Vec<_>>(), [instance]);
        assert!(kept.unchecked(&st, &cs[..2], &env).is_empty());

        // An incomplete confirmation still has to transmit a decodable, whole inductive block.
        kept.confirmed = [at(root)].into_iter().collect();
        let partial = kept.unchecked(&st, &cs, &env);
        let (_, decoded) = crate::ingest::read_module(Store::empty(), &Writer::transport(&st, &partial));
        assert_eq!(decoded.len(), 3);
        let mut kernel = test_kernel();
        kernel.check(&st, &cs[..2]).unwrap();
        kernel.check(&st, &pending).unwrap();
        assert!(kernel.declared(&st, instance));
    }

    #[test]
    fn request_terms_are_reclaimed_and_declarations_checked_once() {
        let mut st = Store::empty();
        let prop = st.prop();
        let x = st.bvar(0);
        let y = st.bvar(1);
        let body = st.pi(Name::ANON, BI::Default, x, y);
        let ty = st.pi(Name::ANON, BI::Default, prop, body);
        let value = st.lam(Name::ANON, BI::Default, x, x);
        let value = st.lam(Name::ANON, BI::Default, prop, value);
        let good = Const { name: st.names.of("identity"), lparams: vec![], ty, kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false };
        let bad = Const { name: st.names.num(good.name, 17), kind: Kind::Thm { value: prop.into(), all: Block::Alone }, ..good.clone() };
        let other = Const { name: st.names.of("other"), ty: prop, kind: Kind::Axiom, ..good.clone() };
        let mut input = Vec::new();
        for c in [&good, &good, &bad, &other] { send(&mut input, &check(Writer::transport(&st, &[c]))).unwrap(); }
        let ill_typed = st.app(prop, prop);
        for value in [value, ill_typed] {
            let query = Const { name: Name::ANON, kind: Kind::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, ..good.clone() };
            send(&mut input, &Request::KernelQuery(Writer::transport(&st, &[&query]), 0, super::super::Op::Check)).unwrap();
        }
        send(&mut input, &Request::Declared(name(&st, good.name))).unwrap();
        send(&mut input, &Request::Declared(name(&st, bad.name))).unwrap();
        send(&mut input, &Request::Quit).unwrap();
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        // The refused theorem is replaced by an axiom at its type (`addAsAxiom`).
        for success in [true, true, true, true, true, false] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.is_ok(), success);
        }
        for expected in [vec![1], vec![1]] {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert_eq!(result.unwrap(), expected);
        }
        assert!(output.is_empty());
        assert_eq!(kernel.input.count(), 3);
    }

    #[test]
    fn requests_exits_cleanly_on_eof_between_requests() {
        let mut st = Store::empty();
        let prop = st.prop();
        let ax = Const { name: st.names.of("eof_ax"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut input = Vec::new();
        send(&mut input, &check(Writer::transport(&st, &[&ax]))).unwrap();
        // Close the input stream at a request boundary without sending `Request::Quit`.
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        let stop = requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        assert_eq!(stop, Stop::Closed);
        let mut out_slice = output.as_slice();
        let Response { result, .. } = receive(&mut out_slice).unwrap();
        assert!(result.is_ok());
        assert!(out_slice.is_empty());
    }

    #[test]
    fn requests_rejects_truncated_request_frame() {
        let mut st = Store::empty();
        let prop = st.prop();
        let ax = Const { name: st.names.of("trunc_ax"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut input = Vec::new();
        send(&mut input, &check(Writer::transport(&st, &[&ax]))).unwrap();
        input.truncate(2);
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        let err = requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap_err();
        assert!(err.contains("kernel worker read"), "{err}");
    }

    #[test]
    fn fork_async_reports_a_kernel_process_that_ended() {
        // The compiled `leap-elab` binary, in `target/<profile>/`, which holds the test binary at some depth.
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let mut kernel = BuildKernel::start_bin(&bin).unwrap();
        kernel.publish_frozen().unwrap();
        let name = |n: &str| format!("leap-test-fork-{}-{n}", std::process::id());
        let (session, _) = kernel.fork_async(&name("alive"), 4).unwrap();
        session.cancel();
        let pid = kernel.worker_pid().unwrap();
        leap_sys::process::kill(pid as i32, false).unwrap();
        while kernel.alive() { std::thread::sleep(std::time::Duration::from_millis(10)); }
        // No process answers at the fork socket.
        let err = kernel.fork_async(&name("gone"), 1).unwrap_err();
        assert!(!err.is_empty());
        // One that takes the request and hangs up, as a kernel process that ends while answering does.
        use std::os::linux::net::SocketAddrExt;
        let address = std::os::unix::net::SocketAddr::from_abstract_name(fork_socket(pid)).unwrap();
        let listener = std::os::unix::net::UnixListener::bind_addr(&address).unwrap();
        let hang_up = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut op = [0u8; 1];
            stream.read_exact(&mut op).unwrap();
        });
        let err = kernel.fork_async(&name("hung-up"), 1).unwrap_err();
        hang_up.join().unwrap();
        assert!(err.starts_with("kernel fork"), "{err}");
    }

    #[test]
    fn root_session_runs_on_existing_kernel_process_and_survives_task_thread_exit() {
        // Locate the compiled `leap-elab` binary next to `target/<profile>/deps/<test-bin>`.
        let bin = std::env::current_exe()
            .ok()
            .and_then(|p| p.parent()?.parent().map(|d| d.join("leap-elab")))
            .filter(|p| p.is_file());
        let Some(bin) = bin else { return };

        let parent_kernel = BuildKernel::start_bin(&bin).unwrap();
        let parent_pid = parent_kernel.worker_pid().unwrap();
        // Open an import root session on the existing kernel process from a short-lived task thread.
        let mut root_kernel = std::thread::spawn(move || {
            BuildKernel::open_root_with(
                || BuildKernel::open_session_on(parent_pid),
                &KernelSources::default(),
                &[],
                1,
                "_leap_import_root_1",
                &[],
                &[],
                true,
                &[],
                0,
            )
            .unwrap()
        })
        .join()
        .unwrap();
        assert_eq!(root_kernel.worker_pid(), Some(parent_pid));

        let mut st = Store::empty();
        let prop = st.prop();
        let ax = Const { name: st.names.of("after_task_exit"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut env = Env::new(Vec::new());
        env.push(ax.clone());
        root_kernel.check(&st, &env, &[&ax]).unwrap();
        assert!(root_kernel.declared(&st, ax.name));
        drop(root_kernel);
        drop(parent_kernel);
    }

    /// Fail the forward to a restage successor after the kernel accepted the module.
    fn worker_with_missing_successor() -> (BuildKernel, std::thread::JoinHandle<Stop>) {
        use std::os::fd::AsRawFd;
        let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
        let reader = client.try_clone().unwrap();
        let fd = reader.as_raw_fd();
        let thread = std::thread::spawn(move || {
            let mut ep = Endpoint::local();
            let mut inp = BufReader::new(server.try_clone().unwrap());
            let mut out = BufWriter::new(server);
            send(&mut out, &ep.response(Ok(ep.id.bytes()), None, false)).unwrap();
            let trust = std::sync::Mutex::new(TrustState { successor: Some((u32::MAX, [0; 16])), ..TrustState::new() });
            let stop = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust).unwrap();
            assert!(trust.into_inner().unwrap().committed.iter().any(|&(index, _)| index == 0));
            stop
        });
        let mut kernel = Worker::ready(None, Box::new(client), Box::new(reader), fd).unwrap();
        kernel.register_module(0, "Module0").unwrap();
        (kernel, thread)
    }

    #[test]
    fn failed_forward_after_commit_retires_kernel() {
        let (mut kernel, thread) = worker_with_missing_successor();
        kernel.begin_module(native(0)).unwrap();
        let RequestError::Irreversible(error) = kernel.commit_module(Provenance::StandIn).unwrap_err() else { panic!("expected irreversible commit") };
        assert!(error.contains("forward commit"), "{error}");
        assert!(kernel.rollback_module().is_err(), "a committed module cannot be rolled back");
        assert!(kernel.begin_module_async(native(0)).is_err());
        assert!(!kernel.alive());
        drop(kernel);
        assert_eq!(thread.join().unwrap(), Stop::Closed);
    }

    #[test]
    fn failed_forward_stops_before_pipelined_rollback() {
        let mut input = Vec::new();
        for request in [register(0), Request::BeginModule(native(0)), Request::CommitModule(Provenance::Source), Request::RollbackModule, Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut input = input.as_slice();
        let mut output = Vec::new();
        let trust = std::sync::Mutex::new(TrustState { successor: Some((u32::MAX, [0; 16])), ..TrustState::new() });
        let stop = requests(&mut test_kernel(), &mut input, &mut output, &mut Endpoint::local(), &mut None, &trust).unwrap();
        assert_eq!(stop, Stop::Closed);
        assert!(matches!(receive::<Request>(&mut input).unwrap(), Request::RollbackModule));
        let mut output = output.as_slice();
        for _ in 0..2 { receive::<Response>(&mut output).unwrap().result.unwrap(); }
        assert!(matches!(receive::<Response>(&mut output).unwrap().result, Err(RequestError::Irreversible(_))));
        assert!(output.is_empty());
    }

    #[test]
    #[should_panic(expected = "kernel lost while idle")]
    fn finish_cannot_report_idle_loss_as_a_refusal() {
        let (mut kernel, thread) = worker_with_missing_successor();
        kernel.begin_module(native(0)).unwrap();
        assert!(matches!(kernel.commit_module(Provenance::Source), Err(RequestError::Irreversible(_))));
        assert_eq!(thread.join().unwrap(), Stop::Closed);
        let _ = kernel.finish();
    }

    fn lost_during_begin() -> BuildKernel {
        let mut reply = Vec::new();
        let mut ep = Endpoint::local();
        send(&mut reply, &ep.response(Ok(ep.id.bytes()), None, false)).unwrap();
        // The worker greeted the client, then closed before answering the queued begin.
        let mut kernel = Worker::ready(None, Box::new(std::io::sink()), Box::new(std::io::Cursor::new(reply)), -1).unwrap();
        kernel.begin_module_async(native(0)).unwrap();
        kernel
    }

    #[test]
    #[should_panic(expected = "kernel lost during a request")]
    fn finish_cannot_report_queued_loss_as_a_refusal() {
        let _ = lost_during_begin().finish();
    }

    #[test]
    fn queued_loss_reaches_recovery_callers() {
        let mut kernel = lost_during_begin();
        assert!(kernel.publish_frozen().unwrap_err().starts_with(LOST_IN_REQUEST));
        assert!(!kernel.alive());

        let mut kernel = lost_during_begin();
        let cp = KernelCommandCheckpoint::empty(0);
        assert!(kernel.rollback_to_command(&cp).unwrap_err().starts_with(LOST_IDLE));
        assert!(!kernel.alive());
    }

    #[test]
    fn begin_reports_lost_install_to_the_driver() {
        let mut kernel = lost_during_begin();
        let error = kernel.begin_module(native(1)).unwrap_err();
        assert!(matches!(error, RequestError::Irreversible(reason) if reason.starts_with(LOST_IN_REQUEST)));
        assert!(!kernel.alive());
    }

    #[test]
    fn commit_cannot_rollback_after_queued_loss() {
        let mut kernel = lost_during_begin();
        let error = kernel.commit_module(Provenance::Source).unwrap_err();
        assert!(matches!(error, RequestError::Irreversible(reason) if reason.starts_with(LOST_IN_REQUEST)));
        assert!(!kernel.alive());
        assert!(kernel.rollback_module().is_err());
    }

    #[test]
    fn failed_forward_after_cached_import_retires_kernel() {
        let mut producer = test_kernel();
        producer.input.name_native_module(0, "Module0").unwrap();
        let mut module = ModuleTransaction(None);
        module.begin(&mut producer, native(0)).unwrap();
        let (_, hash, bytes) = module.commit(&mut producer, Provenance::Source).unwrap();
        let path = std::env::temp_dir().join(format!("leap-forward-{}.sec", std::process::id()));
        std::fs::write(&path, &bytes).unwrap();
        let at = SectionAt { path: path.clone(), offset: 0, len: bytes.len() as u64, hash };
        let (mut kernel, thread) = worker_with_missing_successor();
        let mut bad = at.clone();
        bad.hash[0] ^= 1;
        let refusal = kernel.import_cached_section(native(0), bad).unwrap_err();
        assert!(refusal.contains("hash mismatch"), "{refusal}");
        assert!(kernel.alive(), "the kernel refused the section before installing it");
        let error = kernel.import_cached_section(native(0), at.clone()).unwrap_err();
        assert!(error.contains("forward commit"), "{error}");
        assert!(!kernel.alive(), "the driver would retry on a live kernel");
        assert!(kernel.begin_module_async(native(0)).is_err());
        drop(kernel);
        assert_eq!(thread.join().unwrap(), Stop::Closed);

        let (mut kernel, thread) = worker_with_missing_successor();
        kernel.import_cached_section_async(native(0), at.clone()).unwrap();
        let error = kernel.begin_module(native(1)).unwrap_err();
        assert!(matches!(error, RequestError::Irreversible(reason) if reason.contains("forward commit")));
        assert!(!kernel.alive());
        drop(kernel);
        assert_eq!(thread.join().unwrap(), Stop::Closed);

        let (mut kernel, thread) = worker_with_missing_successor();
        kernel.import_cached_section_async(native(0), at).unwrap();
        assert!(kernel.flush_imports().unwrap_err().contains("forward commit"));
        assert!(!kernel.alive());
        drop(kernel);
        assert_eq!(thread.join().unwrap(), Stop::Closed);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn uncommitted_section_is_refused_after_build_starts() {
        let dir = std::env::temp_dir().join(format!("leap-kernel-trust-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut env = Env::new(Vec::new());
        env.push(a.clone());
        let packet = Writer::transport(&st, &[&a]);

        // Produce a valid section bytes blob in an independent kernel so its digest is NOT committed in the test kernel.
        let mut other_in = Vec::new();
        for req in [register(0), Request::BeginModule(native(0)), Request::Check(packet.clone(), Vec::new()), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut other_in, &req).unwrap();
        }
        let mut other_out = Vec::new();
        requests(&mut test_kernel(), &mut other_in.as_slice(), &mut other_out, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut cursor = other_out.as_slice();
        for _ in 0..3 { receive::<Response>(&mut cursor).unwrap().result.unwrap(); }
        let committed_bytes = receive::<Response>(&mut cursor).unwrap().result.unwrap();
        let forged_hash: crate::artifact::Hash = committed_bytes[..32].try_into().unwrap();
        let forged_sec = &committed_bytes[32..];
        let sec_path = dir.join("forged.sec");
        std::fs::write(&sec_path, forged_sec).unwrap();
        let forged_at = SectionAt { path: sec_path.clone(), offset: 0, len: forged_sec.len() as u64, hash: forged_hash };

        // Start a fresh kernel, begin module 1 (marking build_started), then try to import module 0's uncommitted section -> MUST FAIL.
        let trust = std::sync::Mutex::new(TrustState::new());
        let mut kernel = test_kernel();
        let mut reqs = Vec::new();
        for req in [
            register(0),
            register(1),
            Request::BeginModule(native(1)),
            Request::CommitModule(Provenance::Source),
            Request::ImportSection(native(0), forged_at.clone()),
            Request::AllowPreexisting(vec![(0, forged_hash)]),
            Request::ImportCachedSection(native(0), forged_at),
            Request::Quit,
        ] {
            send(&mut reqs, &req).unwrap();
        }
        let mut out = Vec::new();
        requests(&mut kernel, &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &trust).unwrap();
        let mut cursor = out.as_slice();
        for _ in 0..4 { assert!(receive::<Response>(&mut cursor).unwrap().result.is_ok()); }
        let RequestError::Refused(err_import) = receive::<Response>(&mut cursor).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err_import.contains("uncommitted kernel section"), "unexpected error: {err_import}");
        let RequestError::Refused(err_allow) = receive::<Response>(&mut cursor).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err_allow.contains("after build started"), "unexpected error: {err_allow}");
        let RequestError::Refused(err_cached) = receive::<Response>(&mut cursor).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err_cached.contains("outside user cache"), "unexpected error: {err_cached}");

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn committed_digest_gate_survives_kernel_restart_via_trust_log() {
        let dir = std::env::temp_dir().join(format!("leap-trust-restart-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let trust_log = dir.join("trust.log");

        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let b = Const { name: st.names.of("B"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let packet_a = Writer::transport(&st, &[&a]);
        let packet_b = Writer::transport(&st, &[&b]);

        // Kernel 1 commits module 0 and writes to the shared trust log before ending.
        let trust1 = std::sync::Mutex::new(TrustState::with_log(&trust_log).unwrap());
        let mut reqs1 = Vec::new();
        for req in [register(0), Request::BeginModule(native(0)), Request::Check(packet_a, Vec::new()), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut reqs1, &req).unwrap();
        }
        let mut out1 = Vec::new();
        requests(&mut test_kernel(), &mut reqs1.as_slice(), &mut out1, &mut Endpoint::local(), &mut None, &trust1).unwrap();
        let mut cursor = out1.as_slice();
        for _ in 0..3 { receive::<Response>(&mut cursor).unwrap().result.unwrap(); }
        let bytes_a = receive::<Response>(&mut cursor).unwrap().result.unwrap();
        let hash_a: crate::artifact::Hash = bytes_a[..32].try_into().unwrap();
        let path_a = dir.join("a.sec");
        std::fs::write(&path_a, &bytes_a[32..]).unwrap();
        let at_a = SectionAt { path: path_a, offset: 0, len: (bytes_a.len() - 32) as u64, hash: hash_a };

        // An independent kernel produces a valid section for module 1 that kernel 1 never committed.
        let mut other_in = Vec::new();
        for req in [register(1), Request::BeginModule(native(1)), Request::Check(packet_b, Vec::new()), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut other_in, &req).unwrap();
        }
        let mut other_out = Vec::new();
        requests(&mut test_kernel(), &mut other_in.as_slice(), &mut other_out, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut cursor = other_out.as_slice();
        for _ in 0..3 { receive::<Response>(&mut cursor).unwrap().result.unwrap(); }
        let bytes_b = receive::<Response>(&mut cursor).unwrap().result.unwrap();
        let hash_b: crate::artifact::Hash = bytes_b[..32].try_into().unwrap();
        let path_b = dir.join("b.sec");
        std::fs::write(&path_b, &bytes_b[32..]).unwrap();
        let at_b = SectionAt { path: path_b, offset: 0, len: (bytes_b.len() - 32) as u64, hash: hash_b };

        // Kernel 2 restarts from the same trust log: accepts module 0 (committed by kernel 1), refuses uncommitted
        // module 1, and refuses AllowPreexisting because build_started persisted across the restart.
        let trust2 = std::sync::Mutex::new(TrustState::with_log(&trust_log).unwrap());
        let mut reqs2 = Vec::new();
        for req in [
            register(0),
            register(1),
            Request::ImportSection(native(0), at_a),
            Request::ImportSection(native(1), at_b),
            Request::AllowPreexisting(vec![(1, hash_b)]),
            Request::Quit,
        ] {
            send(&mut reqs2, &req).unwrap();
        }
        let mut out2 = Vec::new();
        requests(&mut test_kernel(), &mut reqs2.as_slice(), &mut out2, &mut Endpoint::local(), &mut None, &trust2).unwrap();
        let mut cursor = out2.as_slice();
        for _ in 0..3 { assert!(receive::<Response>(&mut cursor).unwrap().result.is_ok()); }
        let RequestError::Refused(err_import) = receive::<Response>(&mut cursor).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err_import.contains("uncommitted kernel section"), "unexpected error: {err_import}");
        let RequestError::Refused(err_allow) = receive::<Response>(&mut cursor).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err_allow.contains("after build started"), "unexpected error: {err_allow}");

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn trust_log_uses_private_dir_and_refuses_symlinks() {
        use std::os::unix::fs::PermissionsExt;
        let path = create_trust_log_path().unwrap();
        let dir = path.parent().unwrap().to_path_buf();
        let mode = std::fs::metadata(&dir).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700, "trust log dir must be private 0700, got {mode:o}");

        let target = dir.join("target.log");
        std::fs::write(&target, b"").unwrap();
        std::os::unix::fs::symlink(&target, &path).unwrap();
        assert!(TrustLog::open(&path).is_err(), "TrustLog::open must refuse symlinks");

        std::fs::remove_file(&path).unwrap();
        std::fs::remove_file(&target).unwrap();
        let log = TrustLog::open(&path).unwrap();
        let file_mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(file_mode, 0o600, "trust log file must be 0600, got {file_mode:o}");
        drop(log);
        remove_trust_log(&path);
        assert!(!path.exists());
        assert!(!dir.exists());
    }

    #[test]
    fn lsp_trusted_store_allows_prebuilt_workspace_sections_after_fork() {
        let dir = std::env::temp_dir().join(format!("leap-trust-lsp-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let store = dir.join("artifacts");
        let outside = dir.join("outside");
        std::fs::create_dir_all(&store).unwrap();
        std::fs::create_dir_all(&outside).unwrap();

        let mut st = Store::empty();
        let prop = st.prop();
        let ax_a = Const { name: st.names.of("Lsp.DepA"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let ax_b = Const { name: st.names.of("Lsp.DepB"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let packet_a = Writer::transport(&st, &[&ax_a]);
        let packet_b = Writer::transport(&st, &[&ax_b]);

        // Produce two valid kernel sections from independent builds: one in the trusted store, one outside.
        let produce = |idx: u32, packet: Vec<u8>, path: std::path::PathBuf| {
            let mut reqs = Vec::new();
            for req in [register(idx), Request::BeginModule(native(idx)), Request::Check(packet, Vec::new()), Request::CommitModule(Provenance::Source), Request::Quit] {
                send(&mut reqs, &req).unwrap();
            }
            let mut out = Vec::new();
            requests(&mut test_kernel(), &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
            let mut cursor = out.as_slice();
            for _ in 0..3 { receive::<Response>(&mut cursor).unwrap().result.unwrap(); }
            let bytes = receive::<Response>(&mut cursor).unwrap().result.unwrap();
            let hash: crate::artifact::Hash = bytes[..32].try_into().unwrap();
            std::fs::write(&path, &bytes[32..]).unwrap();
            SectionAt { path, offset: 0, len: (bytes.len() - 32) as u64, hash }
        };
        let at_in = produce(0, packet_a, store.join("dep_a.sec"));
        let at_out = produce(1, packet_b, outside.join("dep_b.sec"));

        // Simulate an LSP template worker whose `build_started` is already set by an earlier `Request::Fork`.
        let mut ts = TrustState::new();
        ts.trusted_store = Some(std::fs::canonicalize(&store).unwrap());
        ts.mark_started().unwrap();
        let trust = std::sync::Mutex::new(ts);

        let mut reqs = Vec::new();
        for req in [
            register(0),
            register(1),
            Request::ImportSection(native(0), at_in),
            Request::ImportSection(native(1), at_out),
            Request::Quit,
        ] {
            send(&mut reqs, &req).unwrap();
        }
        let mut out = Vec::new();
        requests(&mut test_kernel(), &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &trust).unwrap();
        let mut cursor = out.as_slice();
        for _ in 0..3 { assert!(receive::<Response>(&mut cursor).unwrap().result.is_ok()); }
        let RequestError::Refused(err) = receive::<Response>(&mut cursor).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err.contains("uncommitted kernel section"), "unexpected error: {err}");

        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A module the kernel discarded with its refused commit is not rolled back again: the driver's rollback after the
    /// failure answers like any other, and the kernel takes the next module.
    #[test]
    fn a_rollback_after_a_refused_commit_is_answered() {
        let mut input = Vec::new();
        for request in [register(4), Request::BeginModule(native(4)), Request::RollbackModule, Request::RollbackModule,
            Request::BeginModule(native(4)), Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut input, &request).unwrap();
        }
        let mut kernel = test_kernel();
        let mut output = Vec::new();
        requests(&mut kernel, &mut input.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
        let mut output = output.as_slice();
        for _ in 0..6 {
            let Response { result, .. } = receive(&mut output).unwrap();
            assert!(result.is_ok(), "{result:?}");
        }
        assert!(output.is_empty());
    }

    #[test]
    fn write_bootstrap_image_extends_prefix_and_reads_parallel_batches() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = Const { name: st.names.of("A"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let a_ref = st.cnst(a.name, &[]);
        let b = Const {
            name: st.names.of("b"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: a_ref, hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let section = |result: Result<Vec<u8>, RequestError>| {
            let mut bytes = result.unwrap();
            let rest = bytes.split_off(32);
            (<[u8; 32]>::try_from(bytes).unwrap(), rest)
        };
        let run = |stream: Vec<u8>| {
            let mut output = Vec::new();
            requests(&mut test_kernel(), &mut stream.as_slice(), &mut output, &mut Endpoint::local(), &mut None, &std::sync::Mutex::new(TrustState::new())).unwrap();
            output
        };
        let dir = std::env::temp_dir().join(format!("leap-bootstrap-prefix-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let at = |name: &str, (hash, bytes): &([u8; 32], Vec<u8>)| {
            let path = dir.join(name);
            // Write with a non-zero offset prefix to exercise `read_exact_at`.
            let mut padded = vec![0xA5u8; 37];
            padded.extend_from_slice(bytes);
            std::fs::write(&path, &padded).unwrap();
            SectionAt { path, offset: 37, len: bytes.len() as u64, hash: *hash }
        };
        // Build module 0 (A), module 1 (b over A), and 16 independent empty modules to exercise the parallel path (>= 16).
        let mut first = Vec::new();
        for request in [register(0), Request::BeginModule(native(0)), check(Writer::transport(&st, &[&a])),
            Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut first, &request).unwrap();
        }
        let out0 = run(first);
        let mut out0 = out0.as_slice();
        for _ in 0..3 { assert!(receive::<Response>(&mut out0).unwrap().result.unwrap().is_empty()); }
        let sec0 = section(receive::<Response>(&mut out0).unwrap().result);

        let mod1 = NativeModule { imports: vec![(0, sec0.0)], ..native(1) };
        let mut second = Vec::new();
        for request in [register(0), register(1), Request::ImportSection(native(0), at("0", &sec0)),
            Request::BeginModule(mod1.clone()), check(Writer::transport(&st, &[&b])),
            Request::CommitModule(Provenance::Source), Request::Quit] {
            send(&mut second, &request).unwrap();
        }
        let out1 = run(second);
        let mut out1 = out1.as_slice();
        for _ in 0..5 { assert!(receive::<Response>(&mut out1).unwrap().result.unwrap().is_empty()); }
        let sec1 = section(receive::<Response>(&mut out1).unwrap().result);

        let mut all_sections = vec![(native(0), at("0", &sec0)), (mod1.clone(), at("1", &sec1))];
        for idx in 2u32..18u32 {
            let mut reqs = Vec::new();
            for request in [register(idx), Request::BeginModule(native(idx)),
                Request::CommitModule(Provenance::Source), Request::Quit] {
                send(&mut reqs, &request).unwrap();
            }
            let out = run(reqs);
            let mut out = out.as_slice();
            for _ in 0..2 { assert!(receive::<Response>(&mut out).unwrap().result.unwrap().is_empty()); }
            let sec = section(receive::<Response>(&mut out).unwrap().result);
            all_sections.push((native(idx), at(&format!("{idx}"), &sec)));
        }

        let bootstrap = |n: usize| BootstrapSections {
            partial_axioms: Vec::new(),
            unexposed_defs: Default::default(), sections: all_sections[..n].iter().map(|(m, at)| {
                (NativeModule { index: m.index, name: m.name.clone(), imports: m.imports.clone(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, at.clone())
            }).collect(),
        };
        let order: Vec<(u32, crate::artifact::Hash)> = all_sections.iter().map(|(m, a)| (m.index, a.hash)).collect();
        // The import can fail while flushing the kernel checkpoint. Both replay paths
        // use a temporary kernel, but the client must still see the internal failure.
        let fail_import = |request| {
            let mut stream = Vec::new();
            send(&mut stream, &register(0)).unwrap();
            send(&mut stream, &request).unwrap();
            send(&mut stream, &Request::Quit).unwrap();
            IMPORT_FAILURE.set(Some(leap_kernel::error::Error::Internal("checker unavailable".into())));
            let out = run(stream);
            let mut out = out.as_slice();
            receive::<Response>(&mut out).unwrap().result.unwrap();
            receive::<Response>(&mut out).unwrap()
        };
        let expected = "unexpected internal error: kernel: checker unavailable";
        for request in [
            Request::ImportSection(native(0), all_sections[0].1.clone()),
            Request::LoadAndReplayBootstrap(None, bootstrap(18)),
        ] {
            let reply = fail_import(request);
            assert!(matches!(reply.diagnostic, Some(Diagnostic::Internal)));
            assert!(matches!(reply.result, Err(RequestError::Refused(e)) if e == expected));
        }
        let failed = dir.join("failed.image");
        let reply = fail_import(Request::WriteBootstrapImage(failed.clone(), bootstrap(1), None));
        let result = bincode::deserialize::<BootstrapImageReply>(&reply.result.unwrap()).unwrap();
        assert!(matches!(result, Err(BootstrapImageError::Internal(e)) if e == expected));
        assert!(!failed.exists());

        // Write a prefix image for module 0 alone, then extend it with modules 1..18 (17 modules -> parallel path).
        let img_prefix = dir.join("prefix.image");
        write_bootstrap_image(&img_prefix, &bootstrap(1), None).unwrap().unwrap();
        let img_full = dir.join("full.image");
        write_bootstrap_image(&img_full, &bootstrap(all_sections.len()), Some((&img_prefix, &order[..1]))).unwrap().unwrap();

        // Replay with a checkpoint after every module, including the prefix holding A that b references.
        let img_bounded = dir.join("bounded.image");
        write_bootstrap_image_bounded(&img_bounded, &bootstrap(all_sections.len()), None, 1).unwrap().unwrap();

        // Both images resolve declarations from the prefix and the later replay.
        for image in [&img_full, &img_bounded] {
            let mut verify = Vec::new();
            for request in [Request::LoadBootstrapImage(image.clone(), order.clone(), vec![]),
                Request::Declared(name(&st, a.name)), Request::Declared(name(&st, b.name)), Request::Quit] {
                send(&mut verify, &request).unwrap();
            }
            let outv = run(verify);
            let mut outv = outv.as_slice();
            assert!(receive::<Response>(&mut outv).unwrap().result.unwrap().is_empty());
            assert_eq!(receive::<Response>(&mut outv).unwrap().result.unwrap(), vec![1]);
            assert_eq!(receive::<Response>(&mut outv).unwrap().result.unwrap(), vec![1]);
        }

        // Also verify clean fallback when the base image path is missing.
        let img_fallback = dir.join("fallback.image");
        write_bootstrap_image(&img_fallback, &bootstrap(2), Some((&dir.join("missing.image"), &order[..1]))).unwrap().unwrap();
        let (_input, map) = load_bootstrap_image(&img_fallback, &order[..2]).unwrap();
        crate::expr::release_mmap_pages(&map).unwrap();

        // A base refused over a section it covers that is not in its file, a partial artifact's: no image, so that the
        // client completes the section and asks again without the base; a base taken needs none of it.
        let mut partial = bootstrap(2);
        let short = dir.join("short.section");
        let at0 = &mut partial.sections[0].1;
        std::fs::write(&short, &std::fs::read(&at0.path).unwrap()[..at0.offset as usize]).unwrap();
        at0.path = short;
        assert_eq!(write_bootstrap_image(&dir.join("refused.image"), &partial, Some((&dir.join("missing.image"), &order[..1]))).unwrap(), None);
        assert!(!dir.join("refused.image").exists());
        assert!(write_bootstrap_image(&dir.join("based.image"), &partial, Some((&img_prefix, &order[..1]))).unwrap().is_some());

        // WriteImage + Retire release clean mapped image pages and still answer declarations cleanly.
        let img_restaged = dir.join("restaged.image");
        let mut reqs = Vec::new();
        for request in [
            Request::LoadBootstrapImage(img_full.clone(), order.clone(), vec![]),
            Request::WriteImage(img_restaged.clone(), order.clone()),
            Request::Declared(name(&st, a.name)),
            Request::Declared(name(&st, b.name)),
            Request::Retire,
        ] {
            send(&mut reqs, &request).unwrap();
        }
        let outr = run(reqs);
        let mut outr = outr.as_slice();
        assert!(receive::<Response>(&mut outr).unwrap().result.unwrap().is_empty());
        assert!(receive::<Response>(&mut outr).unwrap().result.unwrap().is_empty());
        assert_eq!(receive::<Response>(&mut outr).unwrap().result.unwrap(), vec![1]);
        assert_eq!(receive::<Response>(&mut outr).unwrap().result.unwrap(), vec![1]);
        assert!(receive::<Response>(&mut outr).unwrap().result.unwrap().is_empty());
        assert!(img_restaged.is_file());

        // A prefix image whose sections were installed in completion order (permuted topological order, e.g. 0, 2, 1)
        // can be loaded and extended into a larger bootstrap image.
        let mut perm_reqs = Vec::new();
        for request in [
            register(0), register(1), register(2),
            Request::ImportSection(all_sections[0].0.clone(), all_sections[0].1.clone()),
            Request::ImportSection(all_sections[2].0.clone(), all_sections[2].1.clone()),
            Request::ImportSection(all_sections[1].0.clone(), all_sections[1].1.clone()),
            Request::WriteImage(dir.join("perm-prefix.image"), vec![order[0], order[2], order[1]]),
            Request::Quit,
        ] {
            send(&mut perm_reqs, &request).unwrap();
        }
        let outp = run(perm_reqs);
        let mut outp = outp.as_slice();
        for _ in 0..7 { assert!(receive::<Response>(&mut outp).unwrap().result.unwrap().is_empty()); }
        assert!(outp.is_empty());
        let perm_order = vec![order[0], order[2], order[1]];
        let mut extended = order[..5].to_vec();
        extended[..3].copy_from_slice(&perm_order);

        // Both candidates advertise 0, 2, 1. The second image holds only module 0, so the
        // worker must replay from scratch and report canonical order to the cache writer.
        for (prefix, output, expected) in [
            (dir.join("perm-prefix.image"), "perm-ext.image", &extended[..]),
            (img_prefix, "replayed.image", &order[..5]),
        ] {
            let checkpointed = dir.join(format!("checkpointed-{output}"));
            let recorded = write_bootstrap_image_bounded(&checkpointed, &bootstrap(5), Some((&prefix, &perm_order)), 1).unwrap().unwrap();
            assert_eq!(recorded, expected);
            load_bootstrap_image(&checkpointed, &recorded).unwrap();

            let path = dir.join(output);
            let mut stream = Vec::new();
            send(&mut stream, &Request::WriteBootstrapImage(path.clone(), bootstrap(5), Some((prefix, perm_order.clone())))).unwrap();
            send(&mut stream, &Request::Quit).unwrap();
            let reply = run(stream);
            let bytes = receive::<Response>(&mut reply.as_slice()).unwrap().result.unwrap();
            let recorded = bincode::deserialize::<BootstrapImageReply>(&bytes).unwrap().unwrap().unwrap();
            assert_eq!(recorded, expected);
            let (_input, map) = load_bootstrap_image(&path, &recorded).unwrap();
            crate::expr::release_mmap_pages(&map).unwrap();
        }

        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_request_mentions_the_names_it_declares_uses_or_has_the_kernel_generate() {
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let root = st.names.of("Absent.T");
        let ctor = st.names.str(root, "mk");
        let unit = st.cnst(root, &[]);
        let block = Const { name: root, lparams: vec![], ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![root], ctors: vec![ctor],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false };
        let constructor = Const { name: ctor, lparams: vec![], ty: unit,
            kind: Kind::Ctor { induct: root, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false };
        let structure = st.names.of("Absent.S");
        let used = st.names.of("Absent.used");
        let operand = st.cnst(used, &[]);
        let projection = st.proj(structure, 0, operand);
        let axiom = Const { name: st.names.of("Absent.ax"), lparams: vec![], ty: projection, kind: Kind::Axiom, unsafe_: false };
        let env = Env::new(vec![block.clone(), constructor.clone(), axiom.clone()]);
        let set = |names: &[&str], st: &mut Store| names.iter().map(|n| st.names.of(n)).collect::<FxHashSet<Name>>();
        for generated in ["Absent.T.rec", "Absent.T.rec_1"] {
            let names = set(&[generated], &mut st);
            assert!(mentions_any(&st, &env, &[&block, &constructor], &[], &names), "{generated}");
            assert!(!mentions_any(&st, &env, &[&axiom], &[], &names), "{generated}");
        }
        for mentioned in ["Absent.S", "Absent.used"] {
            let names = set(&[mentioned], &mut st);
            assert!(mentions_any(&st, &env, &[&axiom], &[], &names), "{mentioned}");
            assert!(mentions_any(&st, &env, &[], &[projection], &names), "{mentioned}");
        }
        let unrelated = set(&["Absent.other", "Absent.ax.rec"], &mut st);
        assert!(!mentions_any(&st, &env, &[&block, &constructor, &axiom], &[prop], &unrelated));
    }

    #[test]
    fn check_stand_in_respects_limits_explicit_zero_and_prevents_partial_commits() {
        use std::os::unix::net::UnixStream;
        let (client_rw, server_rw) = UnixStream::pair().unwrap();
        let client_r = client_rw.try_clone().unwrap();
        let server_r = server_rw.try_clone().unwrap();
        let client_fd = std::os::fd::AsRawFd::as_raw_fd(&client_r);
        let server_thread = std::thread::spawn(move || {
            let mut ep = Endpoint::local();
            let mut out = BufWriter::new(server_rw);
            let mut inp = BufReader::new(server_r);
            send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
            let trust = std::sync::Mutex::new(TrustState::new());
            let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust);
        });
        let mut bk = Worker::ready(None, Box::new(client_rw), Box::new(client_r), client_fd).unwrap();

        let mut st = Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let nat_n = st.names.of("MyNat");
        let zero_n = st.names.of("MyNat.zero");
        let succ_n = st.names.of("MyNat.succ");
        let nat_e = st.cnst(nat_n, &[]);
        let zero_e = st.cnst(zero_n, &[]);
        let succ_e = st.cnst(succ_n, &[]);
        let n_name = st.names.of("n");
        let succ_ty = st.pi(n_name, crate::expr::BI::Default, nat_e, nat_e);
        let c_nat = Const { name: nat_n, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false };
        let c_zero = Const { name: zero_n, lparams: vec![], ty: nat_e, kind: Kind::Axiom, unsafe_: false };
        let c_succ = Const { name: succ_n, lparams: vec![], ty: succ_ty, kind: Kind::Axiom, unsafe_: false };
        let mut deep_val = zero_e;
        for _ in 0..48 {
            deep_val = st.app(succ_e, deep_val);
        }
        let deep_n = st.names.of("Deep.val");
        let c_deep = Const {
            name: deep_n,
            lparams: vec![],
            ty: nat_e,
            kind: Kind::Def { value: deep_val, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let bad_n = st.names.of("Bad.def");
        let c_bad = Const {
            name: bad_n,
            lparams: vec![],
            ty: type0, // wrong type: `zero_e : Nat`, not `Type`
            kind: Kind::Def { value: zero_e, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let env = Env::new(vec![c_nat.clone(), c_zero.clone(), c_succ.clone(), c_deep.clone(), c_bad.clone()]);

        let native = |index: u32| NativeModule { index, name: format!("M{index}"), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        bk.register_module(0, "M0").unwrap();
        bk.register_module(1, "M1").unwrap();
        bk.register_module(2, "M2").unwrap();

        // 1. Tiny heartbeat cap rejects `c_deep` with `kind == "timeout"` and rolls back cleanly.
        bk.begin_module(native(0)).unwrap();
        let tight_hb = Limits { heartbeats: 10, max_rec_depth: 512, cancelled: &|| false };
        let err = bk.check_stand_in(&st, &env, &[&c_nat, &c_zero, &c_succ, &c_deep], &tight_hb).unwrap_err();
        assert_eq!(err.kind, "timeout", "expected timeout kind, got {err:?}");
        assert!(matches!(err.report.as_ref().map(|r| &r.exception), Some(crate::kernel::report::Exception::DeterministicTimeout)));
        assert!(!bk.declared(&st, nat_n), "atomic CheckStrict must roll back prefix on failure");
        assert!(!bk.declared(&st, deep_n));
        bk.rollback_module().unwrap();

        // 2. Tiny maxRecDepth rejects `c_deep` (48 nested apps > 1*16 frames) with `kind == "maxRecDepth"`.
        bk.begin_module(native(0)).unwrap();
        let tight_depth = Limits { heartbeats: 0, max_rec_depth: 1, cancelled: &|| false };
        let err = bk.check_stand_in(&st, &env, &[&c_nat, &c_zero, &c_succ, &c_deep], &tight_depth).unwrap_err();
        assert_eq!(err.kind, "maxRecDepth", "expected maxRecDepth kind, got {err:?}");
        assert!(matches!(err.report.as_ref().map(|r| &r.exception), Some(crate::kernel::report::Exception::DeepRecursion)));
        assert!(!bk.declared(&st, nat_n));
        bk.rollback_module().unwrap();

        // 3. Defense in depth: even if `kernel.check` records a refusal and substitutes an axiom,
        // `commit_module(Provenance::StandIn)` MUST reject and `rollback_module` MUST clear `refused`/`report`.
        bk.begin_module(native(1)).unwrap();
        bk.check(&st, &env, &[&c_nat, &c_zero, &c_bad]).unwrap();
        let commit_err = bk.commit_module(Provenance::StandIn).unwrap_err();
        assert!(matches!(commit_err, RequestError::Refused(ref reason) if reason.contains("refusing to commit stand-in")), "{commit_err:?}");
        bk.rollback_module().unwrap();
        assert!(bk.take_refusals().is_empty(), "rollback_module must clear stale refusals");
        assert!(bk.take_report().is_none(), "rollback_module must clear stale report");

        // 4. Explicit zero limits (`heartbeats: 0, max_rec_depth: 0`) remain unlimited and commit cleanly
        // on the very same worker after earlier refusals and rollbacks.
        bk.begin_module(native(2)).unwrap();
        bk.check_stand_in(&st, &env, &[&c_nat, &c_zero, &c_succ, &c_deep], &Limits::NONE).unwrap();
        let (_hash, section) = bk.commit_module(Provenance::StandIn).unwrap();
        assert!(!section.is_empty());
        assert!(bk.declared(&st, deep_n));

        drop(bk);
        server_thread.join().unwrap();
    }

    fn test_command_kernel() -> (BuildKernel, std::thread::JoinHandle<()>) {
        use std::os::unix::net::UnixStream;
        let (client_rw, server_rw) = UnixStream::pair().unwrap();
        let client_r = client_rw.try_clone().unwrap();
        let server_r = server_rw.try_clone().unwrap();
        let client_fd = std::os::fd::AsRawFd::as_raw_fd(&client_r);
        let server_thread = std::thread::spawn(move || {
            let mut ep = Endpoint::local();
            let mut out = BufWriter::new(server_rw);
            let mut inp = BufReader::new(server_r);
            send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
            let trust = std::sync::Mutex::new(TrustState::new());
            let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust);
        });
        let bk = Worker::ready(None, Box::new(client_rw), Box::new(client_r), client_fd).unwrap();

        (bk, server_thread)
    }

    #[test]
    fn early_proof_checks_bind_their_original_answers_at_publication() {
        use crate::branch_terms::{BranchTerms, TermRoots};
        use crate::env::{LazyExpr, Proof, ProofValue};
        let (mut kernel, thread) = test_command_kernel();
        kernel.register_module(0, "Module0").unwrap();
        kernel.begin_module(native(0)).unwrap();
        let mut st = Store::empty();
        let p = Const { name: st.names.of("P"), lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let ty = st.cnst(p.name, &[]);
        let mut env = Env::new(vec![p.clone()]);
        let index = env.len();
        let theorem = Const {
            name: st.names.of("result"), lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: LazyExpr::Pending(index), all: Block::Alone },
        };
        let (proof, writer) = Proof::channel();
        env.push_with_proof(theorem, Some(proof));
        // The helper's value has type Prop instead of P. The kernel
        // recovers with an axiom that the enclosing theorem can use.
        let helper = Const {
            name: st.names.of("helper"), lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: ty.into(), all: Block::Alone },
        };
        let value = st.cnst(helper.name, &[]);
        writer.finish(Some(ProofValue {
            value: BranchTerms::relative(&st, &TermRoots { exprs: vec![value], ..Default::default() }),
            nested: None,
        }));
        let staged = [helper.clone(), env.completed_theorem(&st, index).unwrap()].map(|c| (c, CheckLimit::default()));
        kernel.submit_proof(&mut st, &env, &[&p], &[], &staged).unwrap();
        let through = kernel.submitted();
        kernel.submit_proof(&mut st, &env, &[&p], &[], &staged).unwrap();
        assert_eq!(kernel.submitted(), through);
        assert!(kernel.proof_staged(&env, env.name_at(index), index));
        let replacement = kernel.checked_replacement(&mut st, &env, helper.name).unwrap().unwrap().unwrap();
        assert!(matches!(replacement.kind, Kind::Axiom));
        assert!(kernel.checked_axioms(&mut st, &env).iter().any(|c| c.name == helper.name));
        assert!(kernel.take_refusals().is_empty());
        let aux = env.push(helper.clone());
        kernel.published(&st, &env, aux);
        assert!(env.complete_proof(&st, index));
        kernel.published(&st, &env, index);
        kernel.submit(&st, &env, &[env.at(&st, aux), env.at(&st, index)]).unwrap();
        assert_eq!(kernel.submitted(), through);
        let refused = kernel.take_refusals();
        assert_eq!(refused.len(), 1, "{refused:?}");
        assert_eq!(refused[0].name(&mut st), helper.name);
        let replacement = kernel.checked_replacement(&mut st, &env, helper.name).unwrap().unwrap().unwrap();
        assert!(matches!(replacement.kind, Kind::Axiom));
        assert!(kernel.declared(&st, env.name_at(index)));
        kernel.rollback_module().unwrap();
        drop(kernel);
        thread.join().unwrap();
    }

    #[test]
    fn early_proof_checks_share_one_alpha_equivalent_realization() {
        let (mut kernel, thread) = test_command_kernel();
        kernel.register_module(0, "Module0").unwrap();
        kernel.begin_module(native(0)).unwrap();
        let mut st = Store::empty();
        let p = Const { name: st.names.of("P"), lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let ty = st.cnst(p.name, &[]);
        let mut env = Env::new(vec![p.clone()]);
        let mut realization = |binder| {
            let n = st.names.of(binder);
            let prop = st.pi(n, crate::expr::BI::Default, ty, ty);
            let arg = st.bvar(0);
            let value = st.lam(n, crate::expr::BI::Default, ty, arg);
            Const { name: st.names.of("realized"), lparams: Vec::new(), ty: prop, unsafe_: false,
                kind: Kind::Thm { value: value.into(), all: Block::Alone } }
        };
        let first = realization("first");
        let later = realization("later");
        assert!(!same(&st, &first, &later));
        kernel.submit_proof(&mut st, &env, &[&p], std::slice::from_ref(&first), &[]).unwrap();
        let through = kernel.submitted();
        kernel.submit_proof(&mut st, &env, &[&p], &[later], &[]).unwrap();
        assert_eq!(kernel.submitted(), through);
        let i = env.push(first);
        kernel.published(&st, &env, i);
        kernel.submit(&st, &env, &[env.at(&st, i)]).unwrap();
        assert_eq!(kernel.submitted(), through);
        assert!(kernel.take_refusals().is_empty());
        kernel.rollback_module().unwrap();
        drop(kernel);
        thread.join().unwrap();
    }

    #[test]
    fn early_proof_refusal_is_discarded_with_its_tentative_layer() {
        let (mut kernel, thread) = test_command_kernel();
        kernel.register_module(0, "Module0").unwrap();
        kernel.begin_module(native(0)).unwrap();
        let mut st = Store::empty();
        let p = Const { name: st.names.of("P"), lparams: Vec::new(), ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        let ty = st.cnst(p.name, &[]);
        let mut env = Env::new(vec![p.clone()]);
        let helper = Const { name: st.names.of("helper"), lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: ty.into(), all: Block::Alone } };
        kernel.submit_proof(&mut st, &env, &[&p], &[], &[(helper.clone(), CheckLimit::default())]).unwrap();
        assert!(kernel.take_refusals().is_empty());
        kernel.retract(&env, &[p.name]);
        assert!(kernel.checked_replacement(&mut st, &env, helper.name).unwrap().is_none());
        assert!(kernel.checked_axioms(&mut st, &env).is_empty());
        let i = env.push(helper.clone());
        kernel.published(&st, &env, i);
        kernel.submit(&st, &env, &[&p, env.at(&st, i)]).unwrap();
        kernel.finish().unwrap();
        let refused = kernel.take_refusals();
        assert_eq!(refused.len(), 1, "{refused:?}");
        assert_eq!(refused[0].name(&mut st), helper.name);
        kernel.rollback_module().unwrap();
        drop(kernel);
        thread.join().unwrap();
    }

    /// The peer supplies replies one fragment at a time. Nonblocking reads
    /// turn an accidental wait into an immediate test failure.
    fn scripted_checks() -> (BuildKernel, std::os::unix::net::UnixStream) {
        use std::os::fd::AsRawFd;
        let (client, mut peer) = std::os::unix::net::UnixStream::pair().unwrap();
        client.set_nonblocking(true).unwrap();
        let fd = client.as_raw_fd();
        let mut endpoint = Endpoint::local();
        send(&mut peer, &endpoint.response(Ok(endpoint.id.bytes().to_vec()), None, false)).unwrap();
        let mut bk = Worker::ready(None, Box::new(std::io::sink()), Box::new(client), fd).unwrap();
        let BuildKernel::Background(w) = &mut bk else { unreachable!() };
        w.kept.begin_module();
        (bk, peer)
    }

    fn check_reply(result: Result<Vec<u8>, RequestError>) -> Response {
        Response { result, diagnostic: None, instructions: 0, cpu: [0; 2], cycles: 0, counters_sound: true }
    }

    #[test]
    fn interleaved_checker_replies_charge_each_increment_once() {
        crate::instr::after_fork();
        let (mut a, mut b) = (Totals::default(), Totals::default());
        a.charge(100, 200, [10, 20]);
        b.charge(10, 20, [1, 2]);
        assert_eq!(crate::instr::background(), 110);
        a.charge(130, 260, [13, 26]);
        b.charge(10, 20, [1, 2]);
        assert_eq!(crate::instr::background(), 140);
        assert_eq!(crate::instr::background_cycles(), 280);
        assert_eq!(crate::instr::background_cpu_times(), [14, 28]);
        assert!(crate::instr::counters_sound());
        a.charge(120, 260, [13, 26]);
        assert!(!crate::instr::counters_sound());
        assert_eq!(crate::instr::background(), 140);
    }

    #[test]
    fn invalid_worker_counters_reach_the_build_even_when_the_total_increases() {
        let (mut bk, mut peer) = scripted_checks();
        let BuildKernel::Background(w) = &mut bk else { unreachable!() };
        crate::instr::after_fork();
        let mut reply = check_reply(Ok(Vec::new()));
        reply.instructions = w.reported.instructions + 1;
        reply.counters_sound = false;
        send(&mut peer, &reply).unwrap();
        w.read_reply().unwrap().unwrap();
        assert!(!crate::instr::counters_sound());
    }

    #[test]
    fn internal_error_is_not_a_declaration_refusal() {
        use leap_kernel::error::Error;
        let mut k = test_kernel();
        let st = Store::empty();
        let reason = "cannot create checker thread";
        assert_eq!(k.to.check_error(&st, &k.input, Error::Invalid(reason.into())), reason);
        assert!(k.take_report().is_some());
        let message = k.to.check_error(&st, &k.input, Error::Internal(reason.into()));
        assert_eq!(message, format!("unexpected internal error: kernel: {reason}"));

        // An editor can catch a synchronous failure, but cannot publish the module.
        let (mut bk, mut peer) = scripted_checks();
        let mut reply = check_reply(Err(RequestError::Refused(message.clone())));
        reply.diagnostic = k.to.diagnostic.take();
        send(&mut peer, &reply).unwrap();
        let BuildKernel::Background(w) = &mut bk else { unreachable!() };
        assert_eq!(w.answer().unwrap().unwrap_err(), message);
        assert_eq!(bk.finish().unwrap_err(), message);
        assert_eq!(bk.internal_failure(), Some(message.as_str()));
        assert!(bk.take_report().is_none());
        assert!(bk.take_refusals().is_empty());
        send(&mut peer, &check_reply(Ok(Vec::new()))).unwrap();
        bk.rollback_module().unwrap();
        assert_eq!(bk.internal_failure(), None);
        bk.finish().unwrap();
    }

    #[test]
    fn internal_failure_supersedes_batch_errors_and_invalidates_earlier_commands() {
        let (mut bk, mut peer) = scripted_checks();
        let BuildKernel::Background(w) = &mut bk else { unreachable!() };
        w.submitted = 3;
        w.deferred_failure = Some(CheckFailure::Batch { at: CheckId(2), reason: "failed batch".into() });
        let mut reply = check_reply(Err(RequestError::Refused("host failure".into())));
        reply.diagnostic = Some(Diagnostic::Internal);
        send(&mut peer, &reply).unwrap();
        assert_eq!(w.answer().unwrap().unwrap_err(), "host failure");
        assert_eq!(bk.internal_failure(), Some("host failure"));
        assert_eq!(bk.finish_through(CheckId(1)).unwrap_err(), "host failure");
        let mut st = Store::empty();
        let name = st.names.of("dropped");
        assert_eq!(bk.try_declared(&st, name).unwrap_err(), "host failure");
    }

    #[test]
    fn internal_import_failure_invalidates_the_session_before_begin_module() {
        let (mut bk, mut peer) = scripted_checks();
        let BuildKernel::Background(w) = &mut bk else { unreachable!() };
        w.kept.rollback_module();
        w.pending_imports = 1;
        let mut reply = check_reply(Err(RequestError::Refused("host failure".into())));
        reply.diagnostic = Some(Diagnostic::Internal);
        send(&mut peer, &reply).unwrap();
        assert_eq!(bk.flush_imports().unwrap_err(), "host failure");
        assert_eq!(bk.internal_failure(), Some("host failure"));
    }

    #[test]
    fn command_poll_never_waits_for_a_partial_receipt_or_for_later_checks() {
        let (mut bk, mut peer) = scripted_checks();
        let mut st = Store::empty();
        let mut env = Env::new(Vec::new());
        let mut submit = |name| {
            let c = Const { name: st.names.of(name), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
            env.push(c.clone());
            bk.submit(&st, &env, &[&c]).unwrap();
            bk.submitted()
        };
        let first = submit("First");
        let second = submit("Second");
        let third = submit("Third");
        let response = bincode::serialize(&check_reply(Ok(Vec::new()))).unwrap();
        peer.write_all(&response[..2]).unwrap();
        assert!(!bk.poll_checks().unwrap());
        assert!(!bk.completed(first));
        peer.write_all(&response[2..]).unwrap();
        send(&mut peer, &check_reply(Ok(CHECK_DETAILS.to_vec()))).unwrap();
        bk.finish_through(first).unwrap();
        assert!(!bk.poll_checks().unwrap());
        assert!(bk.completed(first));
        assert!(!bk.completed(second));
        assert!(!bk.poll_checks().unwrap());
        send(&mut peer, &check_reply(Ok(Vec::new()))).unwrap();
        send(&mut peer, &check_reply(Ok(bincode::serialize(&Vec::<Refusal>::new()).unwrap()))).unwrap();
        bk.finish_through(second).unwrap();
        assert!(bk.completed(second));
        assert!(!bk.completed(third));
        assert!(bk.poll_checks().unwrap());
        assert!(bk.completed(third));
    }

    #[test]
    fn a_fatal_check_only_poisons_its_own_suffix() {
        let (mut bk, mut peer) = scripted_checks();
        let mut st = Store::empty();
        let mut env = Env::new(Vec::new());
        let cp = bk.command_checkpoint(0).unwrap();
        let mut ids = Vec::new();
        for n in ["First", "Second", "Third"] {
            let c = Const { name: st.names.of(n), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
            env.push(c.clone());
            bk.submit(&st, &env, &[&c]).unwrap();
            ids.push(bk.submitted());
        }
        let predicted = bk.command_checkpoint(env.len()).unwrap();
        let first = st.names.of("First");
        let refusal = Refusal {
            name: name(&st, first), message: "first refusal".into(), fallback: Fallback::AtType, report: None,
        };
        for result in [
            Ok(CHECK_DETAILS.to_vec()), Ok(CHECK_DETAILS.to_vec()), Ok(Vec::new()),
            Ok(bincode::serialize(&vec![refusal]).unwrap()), Err(RequestError::Refused("second failed".into())),
        ] {
            send(&mut peer, &check_reply(result)).unwrap();
        }
        assert_eq!(bk.finish_through(ids[1]).unwrap_err(), "second failed");
        assert_eq!(bk.internal_failure(), None);
        bk.finish_through(ids[0]).unwrap();
        assert_eq!(bk.take_refusals_of(&st, &[first])[0].message, "first refusal");
        assert!(bk.command_checkpoint(env.len()).is_err());
        assert!(!bk.completed(ids[2]));
        let later = Const { name: st.names.of("Later"), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        env.push(later.clone());
        assert_eq!(bk.submit(&st, &env, &[&later]).unwrap_err(), "second failed");
        assert_eq!(bk.submitted(), ids[2]);
        assert!(!bk.rollback_to_command(&predicted).unwrap());
        assert_eq!(bk.finish().unwrap_err(), "second failed");
        send(&mut peer, &check_reply(Ok(Vec::new()))).unwrap();
        assert!(bk.rollback_to_command(&cp).unwrap());
        bk.command_checkpoint(0).unwrap();
    }

    #[test]
    fn command_checkpoint_requires_a_live_worker_with_imports_ready() {
        let (mut bk, _peer) = scripted_checks();
        for step in 0..4 {
            let BuildKernel::Background(w) = &mut bk else { unreachable!() };
            w.pending_bootstrap = (step == 0).then(Vec::new);
            w.pending_imports = usize::from(step == 1);
            w.import_failure = (step == 2).then(|| "failed import".into());
            w.lost = (step == 3).then(|| "lost endpoint".into());
            assert!(bk.command_checkpoint(0).is_err());
        }
    }

    #[test]
    fn command_check_window_delivers_large_refusals_in_order() {
        let (mut bk, server_thread) = test_command_kernel();
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        bk.register_module(0, "Pipeline").unwrap();
        bk.begin_module(NativeModule {
            index: 0, name: "Pipeline".into(), imports: vec![], partial_axioms: vec![], expose_all: true,
            expose_private_of: Vec::new(), unexposed_defs: Default::default(),
        }).unwrap();
        let mut decls = Vec::new();
        let mut checks = Vec::new();
        for i in 0..CHECK_WINDOW {
            // Both the request and a refusal containing the name exceed a Unix socket's capacity.
            let name = st.names.of(&format!("Decl{i}{}", "x".repeat(512 << 10)));
            let c = Const {
                name, lparams: vec![], ty: prop, unsafe_: false,
                kind: Kind::Def { value: type0, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            };
            decls.push(c);
            let env = Env::new(decls.clone());
            bk.submit(&st, &env, &[decls.last().unwrap()]).unwrap();
            checks.push(bk.submitted());
        }
        let BuildKernel::Background(w) = &bk else { unreachable!() };
        assert_eq!(w.pending.len(), CHECK_WINDOW);
        assert!(w.kept.tentative.is_empty());
        for (i, &id) in checks.iter().enumerate() {
            bk.finish_through(id).unwrap();
            let refused = bk.take_refusals();
            assert_eq!(refused.len(), 1);
            assert!(refused[0].name == name(&st, decls[i].name));
            assert!(bk.completed(id));
            if let Some(&next) = checks.get(i + 1) { assert!(!bk.completed(next)); }
        }
        bk.rollback_module().unwrap();
        drop(bk);
        server_thread.join().unwrap();
    }

    #[test]
    fn command_checkpoint_and_rollback_retracts_layers_without_resubmit() {
        let (mut bk, server_thread) = test_command_kernel();

        let mut st = Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let nat_n = st.names.of("CpNat");
        let zero_n = st.names.of("CpNat.zero");
        let val_n = st.names.of("Cp.val");
        let nat_e = st.cnst(nat_n, &[]);
        let zero_e = st.cnst(zero_n, &[]);
        let c_nat = Const { name: nat_n, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false };
        let c_zero = Const { name: zero_n, lparams: vec![], ty: nat_e, kind: Kind::Axiom, unsafe_: false };
        let c_bad = Const {
            name: val_n,
            lparams: vec![],
            ty: type0, // wrong type: `zero_e : CpNat`, not `Type`
            kind: Kind::Def { value: zero_e, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_good = Const {
            name: val_n,
            lparams: vec![],
            ty: nat_e,
            kind: Kind::Def { value: zero_e, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };

        let native = NativeModule { index: 0, name: "CpMod".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        bk.register_module(0, "CpMod").unwrap();
        bk.begin_module(native).unwrap();
        let cp0 = bk.command_checkpoint(0).unwrap();

        let env1 = Env::new(vec![c_nat.clone()]);
        bk.submit(&st, &env1, &[&c_nat]).unwrap();
        let first = bk.submitted();
        let cp1 = bk.command_checkpoint(env1.len()).unwrap();

        let env2 = Env::new(vec![c_nat.clone(), c_zero.clone()]);
        bk.submit(&st, &env2, &[&c_zero]).unwrap();
        let second = bk.submitted();
        let cp2 = bk.command_checkpoint(env2.len()).unwrap();

        // Submit an erroneous command after cp2: kernel refuses `c_bad`.
        let env_bad = Env::new(vec![c_nat.clone(), c_zero.clone(), c_bad.clone()]);
        bk.submit(&st, &env_bad, &[&c_bad]).unwrap();
        let third = bk.submitted();
        let speculative = bk.command_checkpoint(env_bad.len()).unwrap();
        // This declaration uses the axiom installed by the preceding refusal.
        let child = Const {
            name: st.names.of("Cp.child"), ty: st.cnst(val_n, &[]), kind: Kind::Axiom, lparams: vec![], unsafe_: false,
        };
        let env_child = Env::new(vec![c_nat.clone(), c_zero.clone(), c_bad.clone(), child.clone()]);
        bk.submit(&st, &env_child, &[&child]).unwrap();
        let fourth = bk.submitted();
        assert!(!bk.completed(first));
        bk.finish_through(first).unwrap();
        assert!(bk.completed(first) && !bk.completed(second));
        assert!(bk.take_refusals().is_empty());
        bk.finish_through(third).unwrap();
        assert!(bk.completed(second) && !bk.completed(fourth));
        assert_eq!(bk.take_refusals().len(), 1);
        bk.finish().unwrap();
        assert!(bk.take_refusals().is_empty());
        assert!(bk.declared(&st, child.name));
        assert!(!bk.rollback_to_command(&speculative).unwrap());

        // O(1) rollback to cp2 keeps `CpNat` & `CpNat.zero`, drops `Cp.val` and its fallback/refusal state.
        assert!(bk.rollback_to_command(&cp2).unwrap());
        assert!(bk.declared(&st, nat_n));
        assert!(bk.declared(&st, zero_n));
        assert!(!bk.declared(&st, val_n));

        // Re-submitting valid `Cp.val` succeeds cleanly without re-checking the prefix.
        let env_good = Env::new(vec![c_nat.clone(), c_zero.clone(), c_good.clone()]);
        bk.submit(&st, &env_good, &[&c_good]).unwrap();
        bk.finish().unwrap();
        assert!(bk.take_refusals().is_empty());
        assert!(bk.declared(&st, val_n));

        // Roll back further to cp1: keeps `CpNat`, drops `CpNat.zero` and `Cp.val`.
        assert!(bk.rollback_to_command(&cp1).unwrap());
        assert!(bk.declared(&st, nat_n));
        assert!(!bk.declared(&st, zero_n));
        assert!(!bk.declared(&st, val_n));

        // Roll back to cp0: drops everything in the module.
        assert!(bk.rollback_to_command(&cp0).unwrap());
        assert!(!bk.declared(&st, nat_n));
        assert!(!bk.declared(&st, zero_n));

        // A checkpoint taken before a retracted prefix layer safely rejects fast rollback (`Ok(false)`).
        assert!(!bk.rollback_to_command(&cp2).unwrap());

        bk.rollback_module().unwrap();
        drop(bk);
        server_thread.join().unwrap();
    }

    #[test]
    fn ws_fallback_after_fork_replays_preexisting_and_non_prefix_without_post_fork_allow_preexisting() {
        use std::sync::Mutex;
        let dir = std::env::temp_dir().join(format!("leap-ws-fallback-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let mut st = crate::env::Store::empty();
        let decl = |st: &mut crate::env::Store, sym: &str| {
            let n = st.names.of(sym);
            let ty = st.prop();
            crate::env::Const { name: n, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }
        };
        let d_dep = decl(&mut st, "DepA");
        let d_pre = decl(&mut st, "PreB");
        let d_non = decl(&mut st, "NonPrefixC");
        let make_section = |index: u32, mod_name: &str, c: &crate::env::Const, fname: &str| {
            let pkt = Writer::transport(&st, &[c]);
            let mut reqs = Vec::new();
            for r in [
                Request::RegisterModule { index, name: mod_name.into() },
                Request::BeginModule(NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }),
                Request::Check(pkt, Vec::new()),
                Request::CommitModule(Provenance::Source),
                Request::Quit,
            ] {
                send(&mut reqs, &r).unwrap();
            }
            let mut out = Vec::new();
            requests(&mut test_kernel(), &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &Mutex::new(TrustState::new())).unwrap();
            let mut cur = out.as_slice();
            for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }
            let bytes = receive::<Response>(&mut cur).unwrap().result.unwrap();
            let hash: crate::artifact::Hash = bytes[..32].try_into().unwrap();
            let path = dir.join(fname);
            std::fs::write(&path, &bytes[32..]).unwrap();
            (NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, SectionAt { path, offset: 0, len: (bytes.len() - 32) as u64, hash })
        };
        let (m_dep, at_dep) = make_section(0, "Dep", &d_dep, "dep.sec");
        let (m_pre, at_pre) = make_section(1, "Pre", &d_pre, "pre.sec");
        let (m_non, at_non) = make_section(2, "NonPrefix", &d_non, "non.sec");
        let dep_img = dir.join("dep.image");
        write_bootstrap_image(&dep_img, &BootstrapSections { partial_axioms: Vec::new(), unexposed_defs: Default::default(), sections: vec![(m_dep.clone(), at_dep.clone())] }, None).unwrap().unwrap();
        let ws_img = dir.join("ws.image");
        write_bootstrap_image(&ws_img, &BootstrapSections { partial_axioms: Vec::new(), unexposed_defs: Default::default(), sections: vec![(m_dep.clone(), at_dep.clone()), (m_pre.clone(), at_pre.clone())] }, None).unwrap().unwrap();

        let trust = Mutex::new(TrustState::new());
        let mut kernel = test_kernel();
        // Phase 1: startup loads ws_img, registers non-prefix module 2, and allows preexisting module 1 BEFORE any Fork.
        let mut reqs1 = Vec::new();
        for r in [
            Request::LoadBootstrapImage(ws_img, vec![(0, at_dep.hash), (1, at_pre.hash)], vec![]),
            Request::RegisterModules(vec![(2, "NonPrefix".into())]),
            Request::AllowPreexisting(vec![(1, at_pre.hash)]),
            Request::Quit,
        ] {
            send(&mut reqs1, &r).unwrap();
        }
        let mut out1 = Vec::new();
        requests(&mut kernel, &mut reqs1.as_slice(), &mut out1, &mut Endpoint::local(), &mut None, &trust).unwrap();
        let mut cur1 = out1.as_slice();
        for _ in 0..3 { assert!(receive::<Response>(&mut cur1).unwrap().result.is_ok()); }

        // Phase 2: simulate a round-0 fork setting `build_started = true` and a lane committing non-prefix module 2.
        {
            let mut t = trust.lock().unwrap();
            t.mark_started().unwrap();
            t.mark_committed(2, at_non.hash).unwrap();
        }

        // Phase 3: stale prefix member triggers fallback AFTER build_started:
        // - AllowPreexisting is rejected (proving pre-fork registration is required)
        // - LoadBootstrapImage(dep_img) + RegisterModules([1, 2]) + ImportSection(pre 1) + ImportSection(non-prefix 2)
        //   succeeds and keeps DepA, PreB, and NonPrefixC all declared.
        let mut reqs2 = Vec::new();
        for r in [
            Request::AllowPreexisting(vec![(1, at_pre.hash)]),
            Request::LoadBootstrapImage(dep_img, vec![(0, at_dep.hash)], vec![]),
            Request::RegisterModules(vec![(1, "Pre".into()), (2, "NonPrefix".into())]),
            Request::ImportSection(NativeModule { index: m_pre.index, name: m_pre.name.clone(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, at_pre),
            Request::ImportSection(NativeModule { index: m_non.index, name: m_non.name.clone(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, at_non),
            Request::Declared(name(&st, d_dep.name)),
            Request::Declared(name(&st, d_pre.name)),
            Request::Declared(name(&st, d_non.name)),
            Request::Quit,
        ] {
            send(&mut reqs2, &r).unwrap();
        }
        let mut out2 = Vec::new();
        requests(&mut kernel, &mut reqs2.as_slice(), &mut out2, &mut Endpoint::local(), &mut None, &trust).unwrap();
        let mut cur2 = out2.as_slice();
        let RequestError::Refused(err_allow) = receive::<Response>(&mut cur2).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(err_allow.contains("after build started"), "unexpected allow error: {err_allow}");
        for _ in 0..4 { assert!(receive::<Response>(&mut cur2).unwrap().result.is_ok()); }
        assert_eq!(receive::<Response>(&mut cur2).unwrap().result.unwrap(), vec![1]);
        assert_eq!(receive::<Response>(&mut cur2).unwrap().result.unwrap(), vec![1]);
        assert_eq!(receive::<Response>(&mut cur2).unwrap().result.unwrap(), vec![1]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn stand_in_fresh_scope_rejects_stale_unresolved_and_preliminary_state() {
        use std::os::fd::AsRawFd;
        let start_pair = || {
            let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
            let client_rw = client.try_clone().unwrap();
            let client_r = client;
            let client_fd = client_r.as_raw_fd();
            let server_rw = server.try_clone().unwrap();
            let server_r = server;
            let server_thread = std::thread::spawn(move || {
                let mut ep = Endpoint::local();
                let mut out = BufWriter::new(server_rw);
                let mut inp = BufReader::new(server_r);
                send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
                let trust = std::sync::Mutex::new(TrustState::new());
                let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust);
            });
            let bk = Worker::ready(None, Box::new(client_rw), Box::new(client_r), client_fd).unwrap();
            (bk, server_thread)
        };

        let (mut bk, server_thread) = start_pair();
        let mut st = Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let nat_n = st.names.of("ScopeNat");
        let zero_n = st.names.of("ScopeNat.zero");
        let target_n = st.names.of("Repeated.target");
        let valid_n = st.names.of("Valid.ctrl");
        let nat_e = st.cnst(nat_n, &[]);
        let zero_e = st.cnst(zero_n, &[]);
        let c_nat = Const { name: nat_n, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false };
        let c_zero = Const { name: zero_n, lparams: vec![], ty: nat_e, kind: Kind::Axiom, unsafe_: false };
        let c_good_target = Const {
            name: target_n,
            lparams: vec![],
            ty: nat_e,
            kind: Kind::Def { value: zero_e, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_bad_target = Const {
            name: target_n,
            lparams: vec![],
            ty: type0, // ill-typed: `zero_e : ScopeNat`, not `Type`
            kind: Kind::Def { value: zero_e, hints: Hints::Regular(0), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_valid = Const { name: valid_n, lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };

        let mut env = Env::new(vec![c_nat.clone(), c_zero.clone()]);
        let native = |index: u32| NativeModule { index, name: format!("S{index}"), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        for idx in 0..4 {
            bk.register_module(idx, &format!("S{idx}")).unwrap();
        }

        // 1. Stale `unresolved` from an earlier committed module MUST be cleared at `commit_module`
        // and MUST NOT let pre-`begin_module` `published` skip strict checking of a same-named bad decl.
        bk.begin_module(native(0)).unwrap();
        bk.check(&st, &env, &[&c_nat, &c_zero]).unwrap();
        // `c_good_target` is not in `env`, so `check_tentative` records `target_n` in `unresolved`.
        bk.check_tentative(&mut st, &env, &[], &[&c_good_target], false, &Limits::NONE).unwrap();
        if let BuildKernel::Background(w) = &bk {
            assert!(w.kept.unresolved.iter().any(|u| u.name == target_n));
        }
        bk.commit_module(Provenance::Source).unwrap();
        if let BuildKernel::Background(w) = &bk {
            assert!(w.kept.unresolved.is_empty(), "commit_module must clear unresolved names");
            assert!(w.kept.tentative.is_empty(), "commit_module must clear tentative layers");
        }

        // Simulate `install_stand_in` publishing a same-named ill-typed decl BEFORE `begin_module`.
        let bad_idx = env.push(c_bad_target.clone());
        bk.published(&st, &env, bad_idx);
        bk.begin_module(native(1)).unwrap();
        let err = bk.check_stand_in(&st, &env, &[&c_nat, &c_zero, &c_bad_target], &Limits::NONE).unwrap_err();
        assert_eq!(err.kind, "kernel", "expected kernel rejection of ill-typed target, got {err:?}");
        assert!(!bk.declared(&st, target_n), "atomic CheckStrict must roll back on refusal");
        bk.rollback_module().unwrap();

        // 2. Even if `Kept::confirmed` already holds `Confirmed::At(bad_idx)`, `check_stand_in` MUST still
        // strictly check every newly added stand-in declaration unconditionally.
        bk.begin_module(native(1)).unwrap();
        if let BuildKernel::Background(w) = &mut bk {
            w.kept.confirmed.insert(Confirmed::At(bad_idx));
        }
        let err = bk.check_stand_in(&st, &env, &[&c_nat, &c_zero, &c_bad_target], &Limits::NONE).unwrap_err();
        assert_eq!(err.kind, "kernel", "check_stand_in must not skip via prior Kept::confirmed");
        bk.rollback_module().unwrap();
        if let BuildKernel::Background(w) = &mut bk {
            w.kept.confirmed.remove(&Confirmed::At(bad_idx));
        }

        // 3. Outstanding preliminary_only / parked / unresolved state MUST block both `check_stand_in`
        // and `commit_module(Provenance::StandIn)`.
        let valid_idx = env.push(c_valid.clone());
        bk.begin_module(native(2)).unwrap();
        if let BuildKernel::Background(w) = &mut bk { w.kept.preliminary_only.insert(valid_idx); }
        assert!(bk.check_stand_in(&st, &env, &[&c_valid], &Limits::NONE).is_err());
        assert!(bk.commit_module(Provenance::StandIn).is_err());
        bk.rollback_module().unwrap();

        bk.begin_module(native(2)).unwrap();
        bk.park([Installation { name: valid_n, index: valid_idx }]);
        assert!(bk.check_stand_in(&st, &env, &[&c_valid], &Limits::NONE).is_err());
        assert!(bk.commit_module(Provenance::StandIn).is_err());
        bk.rollback_module().unwrap();

        bk.begin_module(native(2)).unwrap();
        bk.check_tentative(&mut st, &env, &[], &[&c_nat, &c_zero, &c_good_target], false, &Limits::NONE).unwrap();
        assert!(bk.check_stand_in(&st, &env, &[&c_valid], &Limits::NONE).is_err());
        assert!(bk.commit_module(Provenance::StandIn).is_err());
        bk.rollback_module().unwrap();

        // 4. Untouched valid stand-in control commits cleanly on the same worker.
        bk.begin_module(native(3)).unwrap();
        bk.check_stand_in(&st, &env, &[&c_valid], &Limits::NONE).unwrap();
        let (_hash, section) = bk.commit_module(Provenance::StandIn).unwrap();
        assert!(!section.is_empty());
        assert!(bk.declared(&st, valid_n));

        drop(bk);
        server_thread.join().unwrap();

        // 5. Non-module client control (`EnterRoot` / `RootKernels`): `published` outside a module
        // MUST continue resolving `unresolved` entries into `Confirmed::At`.
        let (mut bk_root, root_thread) = start_pair();
        if let BuildKernel::Background(w) = &mut bk_root {
            w.request(&Request::NewRoot);
            w.done().unwrap();
            w.request(&Request::EnterRoot { index: 0, name: "Root".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new() });
            w.done().unwrap();
            assert!(!w.kept.in_module());
        }
        let mut root_env = Env::new(vec![]);
        bk_root.check_tentative(&mut st, &root_env, &[], &[&c_valid], false, &Limits::NONE).unwrap();
        let root_idx = root_env.push(c_valid.clone());
        bk_root.published(&st, &root_env, root_idx);
        if let BuildKernel::Background(w) = &bk_root {
            assert!(w.kept.unresolved.is_empty(), "non-module published must resolve unresolved entries");
            assert!(w.kept.confirmed.contains(&Confirmed::At(root_idx)));
        }
        drop(bk_root);
        root_thread.join().unwrap();
    }

    #[test]
    fn pending_decide_identity_confirm_mismatch_probe_and_commit_guard() {
        use std::os::fd::AsRawFd;
        let start_pair = || {
            let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
            let client_rw = client.try_clone().unwrap();
            let client_r = client;
            let client_fd = client_r.as_raw_fd();
            let server_rw = server.try_clone().unwrap();
            let server_r = server;
            let server_thread = std::thread::Builder::new()
                .stack_size(crate::stack::STACK_BYTES)
                .spawn(move || {
                    let mut ep = Endpoint::local();
                    let mut out = BufWriter::new(server_rw);
                    let mut inp = BufReader::new(server_r);
                    send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
                    let trust = std::sync::Mutex::new(TrustState::new());
                    let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust);
                })
                .unwrap();
            let bk = Worker::ready(None, Box::new(client_rw), Box::new(client_r), client_fd).unwrap();
            (bk, server_thread)
        };

        let mut st = Store::empty();
        let prop = st.prop();
        let p_n = st.names.of("P");
        let p_e = st.cnst(p_n, &[]);
        let hp_n = st.names.of("hp");
        let hp_e = st.cnst(hp_n, &[]);
        let lem_n = st.names.of("decide_proof_1");
        let lem_e = st.cnst(lem_n, &[]);
        let dep_n = st.names.of("uses_decide_proof");
        let c_p = BuildKernel::persist_const(&mut st, &Const { name: p_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false }).unwrap();
        let c_hp = BuildKernel::persist_const(&mut st, &Const { name: hp_n, lparams: vec![], ty: p_e, kind: Kind::Axiom, unsafe_: false }).unwrap();
        // Build `c_lem_ephemeral` BEFORE persisting so its `Expr`s are genuinely ephemeral, then persist a
        // separate copy so persistence + rewind survival is exercised.
        let lem_ty_ephem = st.pi(Name::ANON, crate::expr::BI::Default, p_e, p_e);
        let b0 = st.bvar(0);
        let lem_val_ephem = st.lam(Name::ANON, crate::expr::BI::Default, p_e, b0);
        assert!(!st.ex.is_lasting(lem_ty_ephem) && !st.ex.is_lasting(lem_val_ephem));
        let c_lem_ephemeral = Const {
            name: lem_n,
            lparams: vec![],
            ty: lem_ty_ephem,
            kind: Kind::Thm { value: crate::env::LazyExpr::from(lem_val_ephem), all: Block::Alone },
            unsafe_: false,
        };
        let c_lem_persisted = BuildKernel::persist_const(&mut st, &c_lem_ephemeral).unwrap();
        assert!(st.ex.is_lasting(c_lem_persisted.ty));
        assert_ne!(c_lem_ephemeral.ty, c_lem_persisted.ty, "ephemeral and persisted Expr IDs must differ");
        // Same name and SAME statement (`P -> P`), but DIFFERENT (ill-typed) proof body `hp : P`,
        // exercising proof-body equality rather than only type equality.
        let c_lem_bad = BuildKernel::persist_const(&mut st, &Const {
            name: lem_n,
            lparams: vec![],
            ty: lem_ty_ephem,
            kind: Kind::Thm { value: crate::env::LazyExpr::from(hp_e), all: Block::Alone },
            unsafe_: false,
        }).unwrap();
        let c_dep = BuildKernel::persist_const(&mut st, &Const {
            name: dep_n,
            lparams: vec![],
            ty: lem_ty_ephem,
            kind: Kind::Thm { value: crate::env::LazyExpr::from(lem_e), all: Block::Alone },
            unsafe_: false,
        }).unwrap();
        let native = |index: u32| NativeModule {
            index,
            name: format!("PD{index}"),
            imports: Vec::new(),
            partial_axioms: Vec::new(),
            expose_all: true,
            expose_private_of: Vec::new(),
            unexposed_defs: Default::default(),
        };

        // 1. Identical publication confirms `pending_decide` across an ephemeral `Store` rewind and skips re-checking;
        // unconsumed `pending_decide` blocks both `command_checkpoint` and `commit_module(Provenance::Source)`.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(0, "PD0").unwrap();
            let mut env = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(0)).unwrap();
            bk.check(&st, &env, &[&c_p, &c_hp]).unwrap();
            bk.check_pending_decide(&mut st, &env, &[], &c_lem_ephemeral, &Limits::NONE).unwrap();
            // Simulate declaration-end ephemeral rewind between check and publication.
            st.ex.rewind();
            st.lv.rewind();
            assert!(bk.command_checkpoint(env.len()).is_err(), "unconsumed pending decide must block checkpoint");
            assert!(bk.commit_module(Provenance::Source).is_err(), "unconsumed pending decide must refuse commit");
            let idx = env.push(c_lem_persisted.clone());
            bk.published(&st, &env, idx);
            if let BuildKernel::Background(w) = &bk {
                assert!(w.kept.unresolved.is_empty(), "identical publication must consume pending decide");
                assert!(w.kept.confirmed.contains(&Confirmed::At(idx)));
                assert!(w.kept.unchecked(&st, &[&c_lem_persisted], &env).is_empty(), "confirmed lemma must not re-check");
            }
            bk.check(&st, &env, &[&c_lem_persisted]).unwrap();
            assert!(bk.take_refusals().is_empty());
            bk.commit_module(Provenance::Source).unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 2. Same-name DIFFERENT constant published via `published`: must NOT confirm, must retract and refuse on check.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(1, "PD1").unwrap();
            let mut env1 = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(1)).unwrap();
            bk.check(&st, &env1, &[&c_p, &c_hp]).unwrap();
            bk.check_pending_decide(&mut st, &env1, &[], &c_lem_persisted, &Limits::NONE).unwrap();
            let bad_idx = env1.push(c_lem_bad.clone());
            bk.published(&st, &env1, bad_idx);
            if let BuildKernel::Background(w) = &bk {
                assert!(w.kept.unresolved.is_empty(), "mismatched publication must clear stale unresolved");
                assert!(!w.kept.confirmed.contains(&Confirmed::At(bad_idx)), "mismatched constant must not confirm");
                assert_eq!(w.kept.unchecked(&st, &[&c_lem_bad], &env1).len(), 1, "mismatched constant must still check");
            }
            assert!(!bk.declared(&st, lem_n), "mismatched publication must retract old tentative layer");
            bk.check(&st, &env1, &[&c_lem_bad]).unwrap();
            let refusals = bk.take_refusals();
            assert_eq!(refusals.len(), 1, "kernel must refuse the mismatched ill-typed constant, got {refusals:?}");
            bk.rollback_module().unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 3. Same-name DIFFERENT constant arriving via `Kept::resolve` (without `published`): must NOT confirm and must refuse.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(2, "PD2").unwrap();
            let mut env2 = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(2)).unwrap();
            bk.check(&st, &env2, &[&c_p, &c_hp]).unwrap();
            bk.check_pending_decide(&mut st, &env2, &[], &c_lem_persisted, &Limits::NONE).unwrap();
            let bad_idx2 = env2.push(c_lem_bad.clone());
            // Exercise `Worker::resolve` directly (without `published`): must retract stale layer and not confirm `bad_idx2`.
            if let BuildKernel::Background(w) = &mut bk {
                let env_view = Declarations::branch(&env2, None, w.own_from);
                w.resolve(&st, env_view);
                assert!(w.kept.unresolved.is_empty(), "resolve must clear mismatched unresolved entry");
                assert!(!w.kept.confirmed.contains(&Confirmed::At(bad_idx2)), "resolve must not confirm mismatched constant");
                assert_eq!(w.kept.unchecked(&st, &[&c_lem_bad], env_view).len(), 1);
            }
            assert!(!bk.declared(&st, lem_n), "resolve must retract stale pending decide layer on mismatch");
            bk.check(&st, &env2, &[&c_lem_bad]).unwrap();
            let refusals2 = bk.take_refusals();
            assert_eq!(refusals2.len(), 1, "resolve must reject mismatched constant and re-check it, got {refusals2:?}");
            if let BuildKernel::Background(w) = &bk {
                assert!(w.kept.fallbacks.contains_key(&bad_idx2), "refused mismatched constant must record a kernel fallback");
            }
            bk.rollback_module().unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 4. Intervening `probe_declarations` with dependent staged prefix referencing `lem_n` must retract
        // the pending decide layer cleanly and succeed with zero duplicate-declaration refusal.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(3, "PD3").unwrap();
            let env3 = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(3)).unwrap();
            bk.check(&st, &env3, &[&c_p, &c_hp]).unwrap();
            bk.check_pending_decide(&mut st, &env3, &[], &c_lem_persisted, &Limits::NONE).unwrap();
            let probe_refusals = bk.probe_declarations(
                &mut st,
                &env3,
                &[],
                &[(c_lem_persisted.clone(), CheckLimit::default())],
                &[&c_dep],
                false,
                &Limits::NONE,
            ).unwrap();
            assert!(probe_refusals.is_empty(), "dependent staged probe must succeed without duplicate error: {probe_refusals:?}");
            assert!(!bk.declared(&st, lem_n), "probe must leave pending decide retracted");
            bk.commit_module(Provenance::Source).unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 5. Scoped `retract_pending_decide` retracts only the owned pending decide name, leaving parent layers intact.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(4, "PD4").unwrap();
            let env4 = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(4)).unwrap();
            bk.check(&st, &env4, &[&c_p, &c_hp]).unwrap();
            bk.check_pending_decide(&mut st, &env4, &[], &c_lem_persisted, &Limits::NONE).unwrap();
            bk.retract_pending_decide(&env4, &[p_n]);
            assert!(bk.declared(&st, p_n) && bk.declared(&st, lem_n), "retract_pending_decide must ignore non-owned names");
            bk.retract_pending_decide(&env4, &[lem_n]);
            assert!(bk.declared(&st, p_n) && !bk.declared(&st, lem_n), "retract_pending_decide must retract owned decide layer");
            bk.commit_module(Provenance::Source).unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }
    }

    #[test]
    fn pending_decide_retract_replays_shared_layer_prefix_for_query_inductive_and_submit() {
        use std::os::fd::AsRawFd;
        let start_pair = || {
            let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
            let client_rw = client.try_clone().unwrap();
            let client_r = client;
            let client_fd = client_r.as_raw_fd();
            let server_rw = server.try_clone().unwrap();
            let server_r = server;
            let server_thread = std::thread::Builder::new()
                .stack_size(crate::stack::STACK_BYTES)
                .spawn(move || {
                    let mut ep = Endpoint::local();
                    let mut out = BufWriter::new(server_rw);
                    let mut inp = BufReader::new(server_r);
                    send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
                    let trust = std::sync::Mutex::new(TrustState::new());
                    let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust);
                })
                .unwrap();
            let bk = Worker::ready(None, Box::new(client_rw), Box::new(client_r), client_fd).unwrap();
            (bk, server_thread)
        };

        let mut st = Store::empty();
        let prop = st.prop();
        let p_n = st.names.of("SharedP");
        let p_e = st.cnst(p_n, &[]);
        let hp_n = st.names.of("shared_hp");
        let hp_e = st.cnst(hp_n, &[]);
        let lem_n = st.names.of("shared_decide_proof");
        let lem_e = st.cnst(lem_n, &[]);
        let uses_p_n = st.names.of("uses_shared_p");
        let uses_d_n = st.names.of("uses_unconsumed_d");
        let ind_n = st.names.of("WrapSharedP");
        let ind_e = st.cnst(ind_n, &[]);
        let ctor_n = st.names.of("WrapSharedP.mk");
        let ctor_ty = st.pi(Name::ANON, crate::expr::BI::Default, p_e, ind_e);

        let c_p = BuildKernel::persist_const(&mut st, &Const { name: p_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false }).unwrap();
        let c_hp = BuildKernel::persist_const(&mut st, &Const { name: hp_n, lparams: vec![], ty: p_e, kind: Kind::Axiom, unsafe_: false }).unwrap();
        let c_lem = BuildKernel::persist_const(&mut st, &Const {
            name: lem_n,
            lparams: vec![],
            ty: p_e,
            kind: Kind::Thm { value: crate::env::LazyExpr::from(hp_e), all: Block::Alone },
            unsafe_: false,
        }).unwrap();
        let c_uses_p = BuildKernel::persist_const(&mut st, &Const {
            name: uses_p_n,
            lparams: vec![],
            ty: p_e,
            kind: Kind::Thm { value: crate::env::LazyExpr::from(hp_e), all: Block::Alone },
            unsafe_: false,
        }).unwrap();
        let c_uses_d = BuildKernel::persist_const(&mut st, &Const {
            name: uses_d_n,
            lparams: vec![],
            ty: p_e,
            kind: Kind::Thm { value: crate::env::LazyExpr::from(lem_e), all: Block::Alone },
            unsafe_: false,
        }).unwrap();
        let c_ind = BuildKernel::persist_const(&mut st, &Const {
            name: ind_n,
            lparams: vec![],
            ty: prop,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![ind_n], ctors: vec![ctor_n], is_rec: false, reflexive: false, nnested: 0 },
            unsafe_: false,
        }).unwrap();
        let c_ctor = BuildKernel::persist_const(&mut st, &Const {
            name: ctor_n,
            lparams: vec![],
            ty: ctor_ty,
            kind: Kind::Ctor { induct: ind_n, cidx: 0, nparams: 0, nfields: 1 },
            unsafe_: false,
        }).unwrap();
        let native = |index: u32| NativeModule {
            index,
            name: format!("SharedPD{index}"),
            imports: Vec::new(),
            partial_axioms: Vec::new(),
            expose_all: true,
            expose_private_of: Vec::new(),
            unexposed_defs: Default::default(),
        };

        // 1. Live prefix `P`/`hp` first installed via the same `check_pending_decide` call as `D`
        // (installed in its own layer below `D`), followed directly by a kernel query referencing `hp`:
        // retracting `D` leaves `P`/`hp` installed and removes `D`.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(0, "SharedPD0").unwrap();
            let env = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(0)).unwrap();
            bk.check_pending_decide(&mut st, &env, &[&c_p, &c_hp], &c_lem, &Limits::NONE).unwrap();
            if let BuildKernel::Background(w) = &bk {
                assert_eq!(w.kept.tentative.len(), 2, "prefix and pending decide must occupy separate layers");
            }
            assert!(bk.declared(&st, p_n) && bk.declared(&st, hp_n) && bk.declared(&st, lem_n));
            // Query directly (as when `kernel_pending` is empty) referencing `hp`.
            let ans = bk.query(&mut st, &env, &[], &[], &[hp_e], 0, crate::kernel::Op::Check).unwrap();
            assert!(matches!(ans, crate::kernel::Answer::Checked));
            assert!(bk.declared(&st, p_n) && bk.declared(&st, hp_n), "prefix layer must stay installed");
            assert!(!bk.declared(&st, lem_n), "intervening query must retract unconsumed pending decide");
            assert!(bk.query(&mut st, &env, &[], &[], &[lem_e], 0, crate::kernel::Op::Check).is_err(), "retracted decide must not be visible");
            bk.commit_module(Provenance::Source).unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 2. Stacked layer after `D`: `D1` pending, then a second pending decide `D2` is stacked above `D1`
        // and published/confirmed before an intervening query referencing `D2`: retracting `D1` also retracts
        // `D2`'s layer and parks `D2`, and `query` replays `D2` before running so both `P` and `D2` stay available.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(1, "SharedPD1").unwrap();
            let lem2_n = st.names.of("stacked_decide_proof_2");
            let lem2_e = st.cnst(lem2_n, &[]);
            let c_lem2 = BuildKernel::persist_const(&mut st, &Const {
                name: lem2_n,
                lparams: vec![],
                ty: p_e,
                kind: Kind::Thm { value: crate::env::LazyExpr::from(hp_e), all: Block::Alone },
                unsafe_: false,
            }).unwrap();
            let mut env = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(1)).unwrap();
            bk.check_pending_decide(&mut st, &env, &[&c_p, &c_hp], &c_lem, &Limits::NONE).unwrap();
            bk.check_pending_decide(&mut st, &env, &[], &c_lem2, &Limits::NONE).unwrap();
            let lem2_idx = env.push(c_lem2.clone());
            bk.published(&st, &env, lem2_idx);
            let ans = bk.query(&mut st, &env, &[], &[], &[lem2_e], 0, crate::kernel::Op::Check).unwrap();
            assert!(matches!(ans, crate::kernel::Answer::Checked), "stacked confirmed layer must be replayed after retracting earlier pending decide");
            assert!(bk.declared(&st, p_n) && bk.declared(&st, lem2_n));
            assert!(!bk.declared(&st, lem_n), "unconsumed D1 must be gone");
            bk.commit_module(Provenance::Source).unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 3. Prefix `[P, hp]` + `[D]` followed directly by `inductive` referencing `P`: `P` stays installed and `D` is gone.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(2, "SharedPD2").unwrap();
            let env = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(2)).unwrap();
            bk.check_pending_decide(&mut st, &env, &[&c_p, &c_hp], &c_lem, &Limits::NONE).unwrap();
            let out = bk.inductive(&mut st, &env, &[c_ind.clone(), c_ctor.clone()]).unwrap();
            assert!(out.iter().any(|c| c.name == ind_n), "inductive referencing P must succeed");
            assert!(bk.declared(&st, p_n) && bk.declared(&st, hp_n), "prefix must stay installed");
            assert!(!bk.declared(&st, lem_n), "intervening inductive must retract unconsumed pending decide");
            bk.rollback_module().unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 4. Prefix `[P, hp]` + `[D]` followed by `submit`/`check` of unrelated `uses_p` and `uses_d`:
        // `submit` must retract unconsumed `D`, keep `P`/`hp`, accept `uses_p`, and refuse `uses_d`.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(3, "SharedPD3").unwrap();
            let mut env = Env::new(vec![c_p.clone(), c_hp.clone()]);
            bk.begin_module(native(3)).unwrap();
            bk.check_pending_decide(&mut st, &env, &[&c_p, &c_hp], &c_lem, &Limits::NONE).unwrap();
            let _ = env.push(c_uses_p.clone());
            let _ = env.push(c_uses_d.clone());
            bk.check(&st, &env, &[&c_uses_p, &c_uses_d]).unwrap();
            let refusals = bk.take_refusals();
            assert_eq!(refusals.len(), 1, "only uses_unconsumed_d must be refused, got {refusals:?}");
            assert_eq!(refusals[0].name, name(&st, uses_d_n));
            assert!(bk.declared(&st, p_n) && bk.declared(&st, uses_p_n));
            assert!(!bk.declared(&st, lem_n), "submit must not keep unconsumed pending decide");
            bk.rollback_module().unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }

        // 5. Error recovery (`publish_refused`): check a replacement axiom via `check_tentative`, then publish
        // the refused preliminary theorem via `published_held` with its `CheckLimit`. Must confirm `Confirmed::Held`
        // without retracting the recovery layer, accept a dependent theorem, and preserve the held axiom + limit on replay.
        {
            let (mut bk, server_thread) = start_pair();
            bk.register_module(4, "SharedPD4").unwrap();
            let rec_n = st.names.of("refused_thm");
            let rec_e = st.cnst(rec_n, &[]);
            let dep_rec_n = st.names.of("uses_refused_thm");
            let c_rec_axiom = BuildKernel::persist_const(&mut st, &Const {
                name: rec_n,
                lparams: vec![],
                ty: p_e,
                kind: Kind::Axiom,
                unsafe_: false,
            }).unwrap();
            // Preliminary ill-typed theorem retained for elaboration while the kernel holds `c_rec_axiom`.
            let c_rec_prelim = BuildKernel::persist_const(&mut st, &Const {
                name: rec_n,
                lparams: vec![],
                ty: p_e,
                kind: Kind::Thm { value: crate::env::LazyExpr::from(p_e), all: Block::Alone },
                unsafe_: false,
            }).unwrap();
            let c_dep_rec = BuildKernel::persist_const(&mut st, &Const {
                name: dep_rec_n,
                lparams: vec![],
                ty: p_e,
                kind: Kind::Thm { value: crate::env::LazyExpr::from(rec_e), all: Block::Alone },
                unsafe_: false,
            }).unwrap();
            let mut env = Env::new(vec![c_p.clone()]);
            bk.begin_module(native(4)).unwrap();
            bk.check(&st, &env, &[&c_p]).unwrap();
            bk.check_tentative(&mut st, &env, &[], &[&c_rec_axiom], false, &Limits::NONE).unwrap();
            let rec_idx = env.push(c_rec_prelim.clone());
            bk.published_held(&st, &env, rec_idx, c_rec_axiom.clone());
            bk.limit_pending(rec_idx, 123_456, 789);
            if let BuildKernel::Background(w) = &bk {
                assert!(w.kept.unresolved.is_empty(), "published_held must confirm recovery axiom without retracting");
                assert!(w.kept.confirmed.contains(&Confirmed::Held(rec_idx)));
                assert!(!w.kept.confirmed.contains(&Confirmed::At(rec_idx)), "refused preliminary theorem must not be confirmed as At");
                assert_eq!(w.limits.get(&rec_idx), Some(&CheckLimit { heartbeats: 123_456, max_rec_depth: 789 }));
            }
            assert!(bk.declared(&st, rec_n), "recovery axiom layer must stay installed");
            let dep_idx = env.push(c_dep_rec.clone());
            bk.check(&st, &env, &[&c_dep_rec]).unwrap();
            assert!(bk.take_refusals().is_empty(), "dependent theorem must check cleanly against held recovery axiom");
            assert!(bk.declared(&st, dep_rec_n));
            // Retracting and replaying must replay `c_rec_axiom` (NOT `c_rec_prelim`) with its recorded limit.
            let retracted = bk.retract(&env, &[rec_n]);
            bk.park(retracted);
            let _ = dep_idx;
            bk.check(&st, &env, &[&c_dep_rec]).unwrap();
            assert!(bk.take_refusals().is_empty(), "replay must use held recovery axiom, not refused preliminary theorem");
            bk.commit_module(Provenance::Source).unwrap();
            drop(bk);
            server_thread.join().unwrap();
        }
    }

    #[test]
    fn ws_fallback_then_restage_with_pending_module_succeeds_and_checks_complete() {
        use std::os::fd::AsRawFd;
        use std::sync::{Arc, Mutex};
        let dir = std::env::temp_dir().join(format!("leap-ws-fallback-restage-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = Store::empty();
        let decl = |st: &mut Store, sym: &str| {
            let n = st.names.of(sym);
            let ty = st.prop();
            Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }
        };
        let d_dep = decl(&mut st, "FbDep");
        let d_pre = decl(&mut st, "FbPre");
        let d_after = decl(&mut st, "FbAfter");
        let d_pend1 = decl(&mut st, "FbPend1");
        let d_pend2 = decl(&mut st, "FbPend2");

        let make_section = |index: u32, mod_name: &str, c: &Const, fname: &str| {
            let pkt = Writer::transport(&st, &[c]);
            let mut reqs = Vec::new();
            for r in [
                Request::RegisterModule { index, name: mod_name.into() },
                Request::BeginModule(NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }),
                Request::Check(pkt, Vec::new()),
                Request::CommitModule(Provenance::Source),
                Request::Quit,
            ] {
                send(&mut reqs, &r).unwrap();
            }
            let mut out = Vec::new();
            requests(&mut test_kernel(), &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &Mutex::new(TrustState::new())).unwrap();
            let mut cur = out.as_slice();
            for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }
            let bytes = receive::<Response>(&mut cur).unwrap().result.unwrap();
            let hash: crate::artifact::Hash = bytes[..32].try_into().unwrap();
            let path = dir.join(fname);
            std::fs::write(&path, &bytes[32..]).unwrap();
            (
                NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                SectionAt { path, offset: 0, len: (bytes.len() - 32) as u64, hash },
            )
        };

        let (m_dep, at_dep) = make_section(0, "Dep", &d_dep, "dep.sec");
        let (m_pre, at_pre) = make_section(1, "Pre", &d_pre, "pre.sec");
        let (m_after, at_after) = make_section(2, "BuiltAfter", &d_after, "after.sec");

        let dep_img = dir.join("dep.image");
        write_bootstrap_image(&dep_img, &BootstrapSections { partial_axioms: Vec::new(), unexposed_defs: Default::default(), sections: vec![(m_dep.clone(), at_dep.clone())] }, None).unwrap().unwrap();
        let ws_img = dir.join("ws.image");
        write_bootstrap_image(
            &ws_img,
            &BootstrapSections { partial_axioms: Vec::new(), unexposed_defs: Default::default(), sections: vec![(m_dep.clone(), at_dep.clone()), (m_pre.clone(), at_pre.clone())] },
            None,
        ).unwrap().unwrap();

        let trust = Arc::new(Mutex::new(TrustState::new()));
        let mut servers = Vec::new();
        let mut start_worker = || -> Result<BuildKernel, String> {
            let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
            let client_rw = client.try_clone().unwrap();
            let client_fd = client.as_raw_fd();
            let server_rw = server.try_clone().unwrap();
            let t = trust.clone();
            let handle = std::thread::spawn(move || {
                let mut ep = Endpoint::local();
                let mut out = BufWriter::new(server_rw);
                let mut inp = BufReader::new(server);
                send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
                let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &t);
            });
            servers.push(handle);
            Worker::ready(None, Box::new(client_rw), Box::new(client), client_fd)
        };

        let mut bk = start_worker().unwrap();
        // 1. Load workspace image [0, 1], register complement [2, 3, 4], allow preexisting [1, 2].
        bk.load_bootstrap_image(&ws_img, vec![(0, at_dep.hash), (1, at_pre.hash)], vec![]).unwrap();
        bk.register_modules(&[(2, "BuiltAfter".into()), (3, "StillPending".into()), (4, "PendingTwo".into())]).unwrap();
        bk.allow_preexisting(vec![(1, at_pre.hash), (2, at_after.hash)]).unwrap();

        // 2. Fallback: reload dep image [0], register all workspace modules [1, 2, 3, 4], replay 1 and 2.
        bk.load_bootstrap_image(&dep_img, vec![(0, at_dep.hash)], vec![]).unwrap();
        bk.register_modules(&[
            (1, "Pre".into()),
            (2, "BuiltAfter".into()),
            (3, "StillPending".into()),
            (4, "PendingTwo".into()),
        ]).unwrap();
        bk.import_section_async(NativeModule { index: m_pre.index, name: m_pre.name.clone(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, at_pre.clone()).unwrap();
        bk.import_section_async(NativeModule { index: m_after.index, name: m_after.name.clone(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, at_after.clone()).unwrap();

        // 3. Restage while modules 3 and 4 are still absent from the snapshot.
        let restage1 = dir.join("restage-1.image");
        bk.write_image(&restage1).unwrap();
        let snap1 = bk.installed_sections().to_vec();
        bk.restage_with(&mut start_worker, &restage1, snap1, &[], &[]).expect("restage after ws fallback must succeed with pending modules");
        if let BuildKernel::Background(w) = &bk {
            assert_eq!(w.registered, vec![(3, "StillPending".into()), (4, "PendingTwo".into())]);
        }

        // 4. All prior declarations stay visible on the swapped zygote worker; a lane commits module 3, and the
        //    zygote imports it before triggering a second restage while module 4 is still pending.
        assert!(bk.declared(&st, d_dep.name));
        assert!(bk.declared(&st, d_pre.name));
        assert!(bk.declared(&st, d_after.name));
        let (m_p3, at_p3) = make_section(3, "StillPending", &d_pend1, "pend1.sec");
        trust.lock().unwrap().mark_committed(3, at_p3.hash).unwrap();
        bk.import_section_async(
            NativeModule { index: m_p3.index, name: m_p3.name.clone(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
            at_p3.clone(),
        ).unwrap();
        assert!(bk.declared(&st, d_pend1.name));

        // 5. A second restage (with module 3 now in snapshot and module 4 still pending) also succeeds without
        //    carrying stale or duplicate registrations across the swap, and module 4 checks completely.
        let restage2 = dir.join("restage-2.image");
        bk.write_image(&restage2).unwrap();
        let snap2 = bk.installed_sections().to_vec();
        bk.restage_with(&mut start_worker, &restage2, snap2, &[], &[])
            .expect("second restage must preserve clean pending registrations");
        if let BuildKernel::Background(w) = &bk {
            assert_eq!(w.registered, vec![(4, "PendingTwo".into())]);
        }
        let env = crate::env::Env::new(Vec::new());
        bk.begin_module(NativeModule { index: 4, name: "PendingTwo".into(), imports: vec![(0, at_dep.hash), (1, at_pre.hash), (2, at_after.hash), (3, at_p3.hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }).unwrap();
        bk.check(&st, &env, &[&d_pend2]).unwrap();
        let (_h4, _bytes4) = bk.commit_module(Provenance::Source).unwrap();
        assert!(bk.declared(&st, d_dep.name));
        assert!(bk.declared(&st, d_pre.name));
        assert!(bk.declared(&st, d_after.name));
        assert!(bk.declared(&st, d_pend1.name));
        assert!(bk.declared(&st, d_pend2.name));

        drop(bk);
        for h in servers { h.join().unwrap(); }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn failed_load_bootstrap_image_preserves_client_bookkeeping() {
        use std::os::fd::AsRawFd;
        use std::sync::{Arc, Mutex};
        let dir = std::env::temp_dir().join(format!("leap-failed-reload-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = Store::empty();
        let decl = |st: &mut Store, sym: &str| {
            let n = st.names.of(sym);
            let ty = st.prop();
            Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }
        };
        let d_dep = decl(&mut st, "FrDep");
        let d_pre = decl(&mut st, "FrPre");
        let d_pend = decl(&mut st, "FrPend");
        let make_section = |index: u32, mod_name: &str, c: &Const, fname: &str| {
            let pkt = Writer::transport(&st, &[c]);
            let mut reqs = Vec::new();
            for r in [
                Request::RegisterModule { index, name: mod_name.into() },
                Request::BeginModule(NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }),
                Request::Check(pkt, Vec::new()),
                Request::CommitModule(Provenance::Source),
                Request::Quit,
            ] {
                send(&mut reqs, &r).unwrap();
            }
            let mut out = Vec::new();
            requests(&mut test_kernel(), &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &Mutex::new(TrustState::new())).unwrap();
            let mut cur = out.as_slice();
            for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }
            let bytes = receive::<Response>(&mut cur).unwrap().result.unwrap();
            let hash: crate::artifact::Hash = bytes[..32].try_into().unwrap();
            let path = dir.join(fname);
            std::fs::write(&path, &bytes[32..]).unwrap();
            (
                NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                SectionAt { path, offset: 0, len: (bytes.len() - 32) as u64, hash },
            )
        };
        let (m_dep, at_dep) = make_section(0, "Dep", &d_dep, "dep.sec");
        let (m_pre, at_pre) = make_section(1, "Pre", &d_pre, "pre.sec");
        let dep_img = dir.join("dep.image");
        write_bootstrap_image(&dep_img, &BootstrapSections { partial_axioms: Vec::new(), unexposed_defs: Default::default(), sections: vec![(m_dep.clone(), at_dep.clone())] }, None).unwrap().unwrap();

        let trust = Arc::new(Mutex::new(TrustState::new()));
        let mut servers = Vec::new();
        let mut start_worker = || -> Result<BuildKernel, String> {
            let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
            let client_rw = client.try_clone().unwrap();
            let client_fd = client.as_raw_fd();
            let server_rw = server.try_clone().unwrap();
            let t = trust.clone();
            let handle = std::thread::spawn(move || {
                let mut ep = Endpoint::local();
                let mut out = BufWriter::new(server_rw);
                let mut inp = BufReader::new(server);
                send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
                let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &t);
            });
            servers.push(handle);
            Worker::ready(None, Box::new(client_rw), Box::new(client), client_fd)
        };

        let mut bk = start_worker().unwrap();
        bk.load_bootstrap_image(&dep_img, vec![(0, at_dep.hash)], vec![]).unwrap();
        bk.register_modules(&[(1, "Pre".into()), (2, "Pend".into())]).unwrap();
        bk.allow_preexisting(vec![(1, at_pre.hash)]).unwrap();
        bk.import_section_async(NativeModule { index: m_pre.index, name: m_pre.name.clone(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }, at_pre.clone()).unwrap();

        let installed_before = bk.installed_sections().to_vec();
        let replayed_before = bk.replayed_since_image();
        assert!(replayed_before > 0);
        let registered_before = match &bk { BuildKernel::Background(w) => w.registered.clone(), _ => unreachable!() };

        // Failed reload (missing image) must return Err and leave client installed/replayed/registered untouched.
        let err = bk.load_bootstrap_image(&dir.join("does-not-exist.image"), vec![(0, at_dep.hash)], vec![]).unwrap_err();
        assert!(!err.is_empty());
        assert_eq!(bk.installed_sections(), installed_before.as_slice());
        assert_eq!(bk.replayed_since_image(), replayed_before);
        if let BuildKernel::Background(w) = &bk {
            assert_eq!(w.registered, registered_before);
        }

        // A bad export form on an otherwise valid image must leave the previous kernel installed.
        let hidden = vec![(0, vec![wire_name(&st.names, d_dep.name)].into())];
        let err = bk.load_bootstrap_image(&dep_img, vec![(0, at_dep.hash)], hidden).unwrap_err();
        assert!(err.contains("non-partial definition"), "{err}");
        assert_eq!(bk.installed_sections(), installed_before.as_slice());
        assert_eq!(bk.replayed_since_image(), replayed_before);
        if let BuildKernel::Background(w) = &bk {
            assert_eq!(w.registered, registered_before);
        }

        // Subsequent restage and checking of pending module 2 still succeed cleanly.
        let restage_img = dir.join("restage-after-err.image");
        bk.write_image(&restage_img).unwrap();
        bk.restage_with(&mut start_worker, &restage_img, installed_before, &[], &[]).unwrap();
        let env = crate::env::Env::new(Vec::new());
        bk.begin_module(NativeModule { index: 2, name: "Pend".into(), imports: vec![(0, at_dep.hash), (1, at_pre.hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }).unwrap();
        bk.check(&st, &env, &[&d_pend]).unwrap();
        let _ = bk.commit_module(Provenance::Source).unwrap();
        assert!(bk.declared(&st, d_dep.name));
        assert!(bk.declared(&st, d_pre.name));
        assert!(bk.declared(&st, d_pend.name));

        drop(bk);
        for h in servers { h.join().unwrap(); }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn pipelined_requests_settle_a_pending_bootstrap_load_first() {
        use std::os::fd::AsRawFd;
        use std::sync::{Arc, Mutex};
        let dir = std::env::temp_dir().join(format!("leap-pipelined-bootstrap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = Store::empty();
        let decl = |st: &mut Store, sym: &str| {
            let n = st.names.of(sym);
            let ty = st.prop();
            Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }
        };
        let d_dep = decl(&mut st, "PbDep");
        let d_next = decl(&mut st, "PbNext");
        let make_section = |index: u32, mod_name: &str, c: &Const, fname: &str| {
            let mut reqs = Vec::new();
            for r in [
                Request::RegisterModule { index, name: mod_name.into() },
                Request::BeginModule(NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }),
                Request::Check(Writer::transport(&st, &[c]), Vec::new()),
                Request::CommitModule(Provenance::Source),
                Request::Quit,
            ] {
                send(&mut reqs, &r).unwrap();
            }
            let mut out = Vec::new();
            requests(&mut test_kernel(), &mut reqs.as_slice(), &mut out, &mut Endpoint::local(), &mut None, &Mutex::new(TrustState::new())).unwrap();
            let mut cur = out.as_slice();
            for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }
            let bytes = receive::<Response>(&mut cur).unwrap().result.unwrap();
            let hash: crate::artifact::Hash = bytes[..32].try_into().unwrap();
            let path = dir.join(fname);
            std::fs::write(&path, &bytes[32..]).unwrap();
            (
                NativeModule { index, name: mod_name.into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                SectionAt { path, offset: 0, len: (bytes.len() - 32) as u64, hash },
            )
        };
        let (m_dep, at_dep) = make_section(0, "Dep", &d_dep, "dep.sec");
        let (_, at_next) = make_section(1, "Next", &d_next, "next.sec");
        let m_next = NativeModule { index: 1, name: "Next".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        let dep_img = dir.join("dep.image");
        write_bootstrap_image(&dep_img, &BootstrapSections { partial_axioms: Vec::new(), unexposed_defs: Default::default(), sections: vec![(m_dep, at_dep.clone())] }, None).unwrap().unwrap();

        let trust = Arc::new(Mutex::new(TrustState::new()));
        let mut servers = Vec::new();
        let mut start_worker = || -> BuildKernel {
            let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
            let client_rw = client.try_clone().unwrap();
            let client_fd = client.as_raw_fd();
            let server_rw = server.try_clone().unwrap();
            let t = trust.clone();
            servers.push(std::thread::spawn(move || {
                let mut ep = Endpoint::local();
                let mut out = BufWriter::new(server_rw);
                let mut inp = BufReader::new(server);
                send(&mut out, &ep.response(Ok(ep.id.bytes().to_vec()), None, false)).unwrap();
                let _ = requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &t);
            }));
            Worker::ready(None, Box::new(client_rw), Box::new(client), client_fd).unwrap()
        };

        // Each pipelined sender, issued while the image load is in flight, takes the load's reply first: the load's
        // sections become the installed ones before the request's own entry, and the request's reply is its own. The
        // image does not name module 1, so the kernel refuses the request and that refusal reaches `flush_imports`.
        let senders: [(&str, fn(&mut BuildKernel, NativeModule, SectionAt) -> Result<(), String>); 3] = [
            ("import_section_async", |bk, m, at| bk.import_section_async(m, at)),
            ("import_cached_section_async", |bk, m, at| bk.import_cached_section_async(m, at)),
            ("begin_module_async", |bk, m, _| bk.begin_module_async(m)),
        ];
        for (label, sender) in senders {
            let mut bk = start_worker();
            bk.load_bootstrap_image_async(&dep_img, vec![(0, at_dep.hash)], vec![]).unwrap();
            assert!(bk.has_pending_bootstrap());
            sender(&mut bk, m_next.clone(), at_next.clone()).unwrap();
            assert!(!bk.has_pending_bootstrap(), "{label} must settle the bootstrap load before sending");
            let mut expected = vec![(0, at_dep.hash)];
            if label != "begin_module_async" {
                expected.push((1, at_next.hash));
            }
            assert_eq!(bk.installed_sections(), expected.as_slice(), "{label}");
            assert!(bk.flush_imports().is_err(), "{label}: the kernel refuses a module the image does not name");
            assert_eq!(bk.installed_sections()[0], (0, at_dep.hash), "{label}");
            drop(bk);
        }

        for h in servers { h.join().unwrap(); }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn check_strict_after_fork_does_not_reuse_stale_name_memo() {
        use std::sync::Mutex;

        // Build three modules whose constant names deliberately assign colliding `Store::names` IDs
        // once a `Stop::Fork` return drops `requests`'s local `Store` and creates a fresh `Store::empty()`.
        let mut st1 = Store::empty();
        let a_base = st1.names.of("Pkg.Alpha.Base");
        let a_prop = st1.prop();
        let c_base = Const { name: a_base, lparams: vec![], ty: a_prop, kind: Kind::Axiom, unsafe_: false };
        let pkt_m0 = Writer::transport(&st1, &[&c_base]);

        let mut st2 = Store::empty();
        // Intern an unrelated prefix first so `Pkg.Other.Helper` occupies the low name IDs in pass 1.
        let other = st2.names.of("Pkg.Other.Helper");
        let a_base2 = st2.names.of("Pkg.Alpha.Base");
        let c_other = Const {
            name: other,
            lparams: vec![],
            ty: st2.cnst(a_base2, &[]),
            kind: Kind::Axiom,
            unsafe_: false,
        };
        let pkt_m1 = Writer::transport(&st2, &[&c_other]);

        let mut st3 = Store::empty();
        // In pass 2 (fresh `Store`), `Pkg.Alpha.Base` gets interned at the same low IDs that belonged to
        // `Pkg.Other` in pass 1; a stale `kernel.to.names` would rewrite `Pkg.Alpha.Base` into `Pkg.Other.Base`.
        let a_base3 = st3.names.of("Pkg.Alpha.Base");
        let leaf = st3.names.of("Pkg.Gamma.Leaf");
        let c_leaf = Const {
            name: leaf,
            lparams: vec![],
            ty: st3.cnst(a_base3, &[]),
            kind: Kind::Axiom,
            unsafe_: false,
        };
        let pkt_m2 = Writer::transport(&st3, &[&c_leaf]);

        let mut kernel = test_kernel();
        let mut ep = Endpoint::local();
        let mut frozen = None;
        let trust = Mutex::new(TrustState::new());

        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        let mut reqs1 = Vec::new();
        for r in [
            Request::RegisterModules(vec![(0, "M0".into()), (1, "M1".into()), (2, "M2".into())]),
            Request::BeginModule(m0.clone()),
            Request::CheckStrict(pkt_m0, h(0)),
            Request::CommitModule(Provenance::Source),
        ] {
            send(&mut reqs1, &r).unwrap();
        }
        let mut out1 = Vec::new();
        let stop0 = requests(&mut kernel, &mut reqs1.as_slice(), &mut out1, &mut ep, &mut frozen, &trust).unwrap();
        assert_eq!(stop0, Stop::Closed);
        let mut cur = out1.as_slice();
        for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }
        let m0_bytes = receive::<Response>(&mut cur).unwrap().result.unwrap();
        let m0_hash: crate::artifact::Hash = m0_bytes[..32].try_into().unwrap();

        // Pass 1: check M1 (populating `kernel.to.names` with `Pkg.Other.Helper` at low IDs) then `Fork`.
        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, m0_hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        let mut reqs2 = Vec::new();
        for r in [
            Request::BeginModule(m1),
            Request::CheckStrict(pkt_m1, h(0)),
            Request::CommitModule(Provenance::Source),
            Request::Fork("unused-session".into(), 0),
        ] {
            send(&mut reqs2, &r).unwrap();
        }
        let mut out2 = Vec::new();
        let stop1 = requests(&mut kernel, &mut reqs2.as_slice(), &mut out2, &mut ep, &mut frozen, &trust).unwrap();
        assert_eq!(stop1, Stop::Fork("unused-session".into(), 0));
        let mut cur = out2.as_slice();
        for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }

        // Pass 2: fresh `Store` in `requests` on the same `kernel`; checking M2 must resolve `Pkg.Alpha.Base` cleanly.
        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(0, m0_hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        let mut reqs3 = Vec::new();
        for r in [
            Request::BeginModule(m2),
            Request::CheckStrict(pkt_m2, h(0)),
            Request::CommitModule(Provenance::Source),
            Request::Quit,
        ] {
            send(&mut reqs3, &r).unwrap();
        }
        let mut out3 = Vec::new();
        let stop2 = requests(&mut kernel, &mut reqs3.as_slice(), &mut out3, &mut ep, &mut frozen, &trust).unwrap();
        assert_eq!(stop2, Stop::Quit);
        let mut cur = out3.as_slice();
        for _ in 0..3 { receive::<Response>(&mut cur).unwrap().result.unwrap(); }
    }

    #[test]
    fn repack_sessions_run_concurrently_and_commit_trusted_sections() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let dir = std::env::temp_dir().join(format!("leap-repack-sessions-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut base = BuildKernel::start_bin(&bin).unwrap();
        base.register_modules(&[(0, "M0".into()), (1, "M1".into()), (2, "M2".into()), (3, "M3".into())]).unwrap();

        let mut st = Store::empty();
        let prop = st.prop();
        let base_n = st.names.of("Pkg.Base");
        let left_n = st.names.of("Pkg.Left");
        let right_n = st.names.of("Pkg.Right");
        let bad_n = st.names.of("Pkg.Bad");
        let missing_n = st.names.of("Pkg.Missing");

        let c_base = Const { name: base_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_left = Const { name: left_n, lparams: vec![], ty: st.cnst(base_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_right = Const { name: right_n, lparams: vec![], ty: st.cnst(base_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_bad = Const { name: bad_n, lparams: vec![], ty: st.cnst(missing_n, &[]), kind: Kind::Axiom, unsafe_: false };

        let env = crate::env::Env::new(Vec::new());
        base.begin_module(NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() }).unwrap();
        base.check(&st, &env, &[&c_base]).unwrap();
        let (m0_hash, _) = base.commit_module(Provenance::Source).unwrap();
        base.publish_frozen().unwrap();

        let sock = |tag: &str| format!("leap-test-repack-{}-{tag}", std::process::id());
        let (s1, s2, s3) = (sock("m1"), sock("m2"), sock("m3"));
        base.fork_async(&s1, 2).unwrap();
        base.fork_async(&s2, 2).unwrap();
        base.fork_async(&s3, 1).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, m0_hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(0, m0_hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        let m3 = NativeModule { index: 3, name: "M3".into(), imports: vec![(0, m0_hash)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };

        let r1 = BuildKernel::start_repack_session(&s1, &[], m1.clone(), Some(Writer::transport(&st, &[&c_left])), Provenance::Source).unwrap();
        let r2 = BuildKernel::start_repack_session(&s2, &[], m2.clone(), Some(Writer::transport(&st, &[&c_right])), Provenance::Source).unwrap();
        let r3 = BuildKernel::start_repack_session(&s3, &[], m3, Some(Writer::transport(&st, &[&c_bad])), Provenance::Source).unwrap();

        let (h1, b1) = r1.finish().unwrap();
        let (h2, b2) = r2.finish().unwrap();
        assert!(r3.finish().is_err(), "repack referencing unknown constant must fail cleanly");

        let p1 = dir.join("m1.sec");
        let p2 = dir.join("m2.sec");
        std::fs::write(&p1, &b1).unwrap();
        std::fs::write(&p2, &b2).unwrap();

        base.import_section_async(m1, SectionAt { path: p1, offset: 0, len: b1.len() as u64, hash: h1 }).unwrap();
        base.import_section_async(m2, SectionAt { path: p2, offset: 0, len: b2.len() as u64, hash: h2 }).unwrap();
        assert!(base.declared(&st, left_n));
        assert!(base.declared(&st, right_n));
        assert!(!base.declared(&st, bad_n));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn pipelined_import_failure_poisons_worker_across_drain_ready_and_fork() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let dir = std::env::temp_dir().join(format!("leap-pipelined-err-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Produce a valid kernel section for M1 on a separate worker so it is uncommitted on `base`.
        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("Pkg.A");
        let b_n = st.names.of("Pkg.B");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_b = Const { name: b_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());

        let mut producer = BuildKernel::start_bin(&bin).unwrap();
        producer.register_modules(&[(0, "M0".into()), (1, "M1".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        producer.begin_module(m0.clone()).unwrap();
        producer.check(&st, &env, &[&c_a]).unwrap();
        let (h0, sec0) = producer.commit_module(Provenance::Source).unwrap();
        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        producer.begin_module(m1.clone()).unwrap();
        producer.check(&st, &env, &[&c_b]).unwrap();
        let (h1, sec1) = producer.commit_module(Provenance::Source).unwrap();
        drop(producer);

        let p0 = dir.join("m0.sec");
        let p1 = dir.join("m1.sec");
        std::fs::write(&p0, &sec0).unwrap();
        std::fs::write(&p1, &sec1).unwrap();

        let mut base = BuildKernel::start_bin(&bin).unwrap();
        base.register_modules(&[(0, "M0".into()), (1, "M1".into())]).unwrap();
        base.import_section(m0, SectionAt { path: p0, offset: 0, len: sec0.len() as u64, hash: h0 }).unwrap();
        base.publish_frozen().unwrap();
        // Forking once marks `build_started = true`, so uncommitted `ImportSection(M1)` is rejected.
        let sock_init = format!("leap-test-poison-init-{}", std::process::id());
        let _ = base.fork_async(&sock_init, 1).unwrap();

        base.import_section_async(m1, SectionAt { path: p1, offset: 0, len: sec1.len() as u64, hash: h1 }).unwrap();
        let err = base.flush_imports().expect_err("uncommitted pipelined import must fail");
        assert!(err.contains("refusing to import uncommitted kernel section"), "{err}");

        // Even if a caller ignored the first error, the failure must remain sticky across `drain_ready`,
        // `flush_imports`, `fork_async`, and `start_restage`.
        assert!(base.drain_ready().is_err(), "drain_ready must keep reporting poisoned import failure");
        assert!(base.flush_imports().is_err(), "flush_imports must keep reporting poisoned import failure");
        let sock_after = format!("leap-test-poison-after-{}", std::process::id());
        assert!(base.fork_async(&sock_after, 1).is_err(), "fork_async must refuse after failed pipelined import");
        assert!(base.start_restage(&dir.join("restage.image")).is_err(), "start_restage must refuse after failed pipelined import");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn sync_import_cached_section_commits_before_session_drop_and_forwards_across_restage() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-cached-sync-restage-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let cache_artifacts = crate::elab::lean_meta::cache_dir().join("artifacts");
        std::fs::create_dir_all(&cache_artifacts).unwrap();
        let cache_m1 = cache_artifacts.join(format!(".test-cached-m1-{pid}.sec"));
        let cache_m2 = cache_artifacts.join(format!(".test-cached-m2-{pid}.sec"));
        struct Cleanup(Vec<std::path::PathBuf>);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                for p in &self.0 {
                    let _ = std::fs::remove_file(p);
                }
            }
        }
        let _cleanup = Cleanup(vec![cache_m1.clone(), cache_m2.clone()]);

        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("Pkg.A");
        let b_n = st.names.of("Pkg.B");
        let c_n = st.names.of("Pkg.C");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_b = Const { name: b_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_c = Const { name: c_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());

        let mut producer = BuildKernel::start_bin(&bin).unwrap();
        producer.register_modules(&[(0, "M0".into()), (1, "M1".into()), (2, "M2".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        producer.begin_module(m0.clone()).unwrap();
        producer.check(&st, &env, &[&c_a]).unwrap();
        let (h0, sec0) = producer.commit_module(Provenance::Source).unwrap();
        let boot_img = dir.join("boot.image");
        producer.write_image(&boot_img).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        producer.begin_module(m1.clone()).unwrap();
        producer.check(&st, &env, &[&c_b]).unwrap();
        let (h1, sec1) = producer.commit_module(Provenance::Source).unwrap();

        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        producer.begin_module(m2.clone()).unwrap();
        producer.check(&st, &env, &[&c_c]).unwrap();
        let (h2, sec2) = producer.commit_module(Provenance::Source).unwrap();
        drop(producer);

        let build_m1 = dir.join("build-m1.sec");
        std::fs::write(&build_m1, &sec1).unwrap();
        std::fs::write(&cache_m1, &sec1).unwrap();
        std::fs::write(&cache_m2, &sec2).unwrap();

        // Start a base worker (without trust_log, exercising in-memory `forward_commit_to_successor` across restage).
        let mut base = BuildKernel::start_bin_with_trust(&bin, None, None, false, None).unwrap();
        base.load_bootstrap_image(&boot_img, vec![(0, h0)], vec![]).unwrap();
        base.register_modules(&[(1, "M1".into()), (2, "M2".into())]).unwrap();
        base.publish_frozen().unwrap();

        // Fork a lane session on the pre-restage worker, then restage `base` to a successor worker while the
        // session is still live.
        let sock_lane = format!("leap-test-cached-lane-{pid}");
        let _ = base.fork_async(&sock_lane, 1).unwrap();
        let mut lane = BuildKernel::connect(&sock_lane).unwrap();

        let restage_img = dir.join("restage.image");
        let snap = base.start_restage(&restage_img).unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while !restage_img.exists() {
            assert!(std::time::Instant::now() < deadline, "restage image was not written");
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let old_pid = base.worker_pid().unwrap();
        base.restage_with(
            || BuildKernel::start_bin_with_trust(&bin, Some(old_pid), None, false, None),
            &restage_img,
            snap,
            &[],
            &[],
        ).unwrap();

        // Lane hits the shared user cache for M1 synchronously and immediately drops its socket without `Quit`
        // (simulating `_exit` right after `stripe.publish`).
        lane.import_cached_section(
            m1.clone(),
            SectionAt { path: cache_m1.clone(), offset: 0, len: sec1.len() as u64, hash: h1 },
        ).unwrap();

        // Also check that if M2 was already begun in this build, synchronous `import_cached_section` refuses
        // cleanly without poisoning the lane session.
        lane.begin_module(m2.clone()).unwrap();
        lane.rollback_module().unwrap();
        let err = lane.import_cached_section(
            m2.clone(),
            SectionAt { path: cache_m2.clone(), offset: 0, len: sec2.len() as u64, hash: h2 },
        ).expect_err("cached import of an already-begun module must be refused");
        assert!(err.contains("already begun in this build"), "{err}");
        assert!(lane.alive(), "refused synchronous cached import must leave lane session alive");
        lane.begin_module(m2).unwrap();
        lane.check(&st, &env, &[&c_c]).unwrap();
        let _ = lane.commit_module(Provenance::Source).unwrap();
        drop(lane);

        // Immediately import M1 from the build store (outside user cache) into the restaged successor base worker:
        // succeeds only if `import_cached_section` completed and forwarded `(1, h1)` before returning to the lane.
        base.import_section(
            m1,
            SectionAt { path: build_m1, offset: 0, len: sec1.len() as u64, hash: h1 },
        ).unwrap();
        assert!(base.declared(&st, b_n));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_and_replay_bootstrap_two_wave_fork_aligns_replayed_count() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-live-two-wave-fork-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("BaseA");
        let p_n = st.names.of("PrefixP");
        let w1p_n = st.names.of("Wave1Proof");
        let w1_n = st.names.of("Wave1A");
        let w2_n = st.names.of("Wave2B");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_p = Const { name: p_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_w1p = Const { name: w1p_n, lparams: vec![], ty: st.cnst(p_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_w1 = Const { name: w1_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_w2 = Const { name: w2_n, lparams: vec![], ty: st.cnst(w1_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());

        let mut prod = BuildKernel::start_bin(&bin).unwrap();
        prod.register_modules(&[(0, "M0".into()), (1, "M1".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m0).unwrap();
        prod.check(&st, &env, &[&c_a]).unwrap();
        let (h0, sec0) = prod.commit_module(Provenance::Source).unwrap();
        let base_img = dir.join("base.image");
        prod.write_image(&base_img).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m1.clone()).unwrap();
        prod.check(&st, &env, &[&c_p]).unwrap();
        let (h1, sec1) = prod.commit_module(Provenance::Source).unwrap();
        drop(prod);

        let sec0_path = dir.join("m0.sec");
        let sec1_path = dir.join("m1.sec");
        std::fs::write(&sec0_path, &sec0).unwrap();
        std::fs::write(&sec1_path, &sec1).unwrap();
        let at1 = SectionAt { path: sec1_path, offset: 0, len: sec1.len() as u64, hash: h1 };
        let boot = BootstrapSections {
            partial_axioms: Vec::new(),
            unexposed_defs: Default::default(),
            sections: vec![
                (NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                 SectionAt { path: sec0_path, offset: 0, len: sec0.len() as u64, hash: h0 }),
                (NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                 at1.clone()),
            ],
        };

        let mut zygote = BuildKernel::start_bin(&bin).unwrap();
        zygote.load_and_replay_bootstrap_async(
            Some((base_img, vec![(0, h0)])),
            boot,
            vec![(0, h0), (1, h1)],
        ).unwrap();
        zygote.await_bootstrap_image().unwrap();

        // Exercise the exact production seeding helper used by `finish_live_ws_bootstrap`.
        let suffix_imported = vec![(m1, at1)];
        let mut kernel_replayed: Vec<(u32, SectionAt, bool)> = Vec::new();
        crate::build::driver::seed_live_replayed_suffix(&mut kernel_replayed, &suffix_imported);
        // `register_modules` freezes the worker's `replayed_count` (== 1 from the suffix).
        zygote.register_modules(&[(2, "M2".into()), (3, "M3".into())]).unwrap();

        // Wave 1: fork lane for M2 (imports M1 from frozen live prefix).
        let lane1_name = format!("leap-live-two-wave-1-{pid}");
        let (_s1, frozen1) = zygote.fork_async(&lane1_name, 1).unwrap();
        assert_eq!(frozen1, 1, "RegisterModules must freeze the 1 live-replayed suffix section");
        assert!(kernel_replayed[frozen1..].is_empty());
        let mut lane1 = BuildKernel::connect(&lane1_name).unwrap();
        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(1, h1)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        lane1.begin_module(m2.clone()).unwrap();
        lane1.check(&st, &env, &[&c_w1p, &c_w1]).unwrap();
        let (h2, sec2) = lane1.commit_module(Provenance::Source).unwrap();
        assert!(lane1.take_refusals().is_empty());
        drop(lane1);

        // Zygote imports wave-1 M2 without an intervening freeze, appending to `kernel_replayed`.
        let sec2_path = dir.join("m2.sec");
        std::fs::write(&sec2_path, &sec2).unwrap();
        let at2 = SectionAt { path: sec2_path, offset: 0, len: sec2.len() as u64, hash: h2 };
        zygote.import_section_async(m2.clone(), at2.clone()).unwrap();
        kernel_replayed.push((m2.index, at2, false));

        // Wave 2: fork lane for M3 (imports M2). Because `kernel_replayed` was seeded with M1,
        // `&kernel_replayed[frozen2..]` contains M2 instead of skipping it.
        let lane2_name = format!("leap-live-two-wave-2-{pid}");
        let (_s2, frozen2) = zygote.fork_async(&lane2_name, 1).unwrap();
        assert_eq!(frozen2, 1);
        let extra = &kernel_replayed[frozen2..];
        assert_eq!(extra.len(), 1);
        assert_eq!(extra[0].0, 2);

        let mut lane2 = BuildKernel::connect(&lane2_name).unwrap();
        for &(idx, ref at, _) in extra {
            assert_eq!(idx, m2.index);
            lane2.import_section_async(m2.clone(), at.clone()).unwrap();
        }
        lane2.flush_imports().unwrap();
        let m3 = NativeModule { index: 3, name: "M3".into(), imports: vec![(2, h2)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        lane2.begin_module(m3).unwrap();
        lane2.check(&st, &env, &[&c_w2]).unwrap();
        let (_h3, _sec3) = lane2.commit_module(Provenance::Source).unwrap();
        assert!(lane2.take_refusals().is_empty(), "wave-2 lane must see wave-1 M2 without refusals");
        assert!(lane2.declared(&st, w2_n));

        drop(lane2);
        drop(zygote);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_and_replay_bootstrap_with_concurrent_start_restage_and_check() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-live-bootstrap-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("A");
        let b_n = st.names.of("B");
        let c_n = st.names.of("C");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_b = Const { name: b_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_c = Const { name: c_n, lparams: vec![], ty: st.cnst(b_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());

        let mut prod = BuildKernel::start_bin(&bin).unwrap();
        prod.register_modules(&[(0, "M0".into()), (1, "M1".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m0.clone()).unwrap();
        prod.check(&st, &env, &[&c_a]).unwrap();
        let (h0, sec0) = prod.commit_module(Provenance::Source).unwrap();
        let base_img = dir.join("base.image");
        prod.write_image(&base_img).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m1.clone()).unwrap();
        prod.check(&st, &env, &[&c_b]).unwrap();
        let (h1, sec1) = prod.commit_module(Provenance::Source).unwrap();
        drop(prod);

        let sec0_path = dir.join("m0.sec");
        let sec1_path = dir.join("m1.sec");
        std::fs::write(&sec0_path, &sec0).unwrap();
        std::fs::write(&sec1_path, &sec1).unwrap();
        let at1 = SectionAt { path: sec1_path.clone(), offset: 0, len: sec1.len() as u64, hash: h1 };
        let boot = BootstrapSections {
            partial_axioms: Vec::new(),
            unexposed_defs: Default::default(), sections: vec![
                (NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                 SectionAt { path: sec0_path, offset: 0, len: sec0.len() as u64, hash: h0 }),
                (NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                 at1.clone()),
            ],
        };

        let mut w = BuildKernel::start_bin(&bin).unwrap();
        w.load_and_replay_bootstrap_async(
            Some((base_img.clone(), vec![(0, h0)])),
            boot.clone(),
            vec![(0, h0), (1, h1)],
        ).unwrap();
        w.await_bootstrap_image().unwrap();
        assert!(w.declared(&st, a_n));
        assert!(w.declared(&st, b_n));

        let restaged = dir.join("restaged.image");
        let snap = w.start_restage(&restaged).unwrap();
        assert_eq!(snap, vec![(0, h0), (1, h1)]);

        // Check M2 concurrently while restage runs in the background.
        w.register_modules(&[(2, "M2".into())]).unwrap();
        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(1, h1)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        w.begin_module(m2).unwrap();
        w.check(&st, &env, &[&c_c]).unwrap();
        let (_h2, _sec2) = w.commit_module(Provenance::Source).unwrap();
        assert!(w.take_refusals().is_empty(), "valid C : B must not record any kernel refusals");
        assert!(w.declared(&st, c_n));

        // Explicit completion reporting for the background image writer.
        w.await_restage(&restaged).unwrap();
        assert!(restaged.is_file(), "restaged image must exist once await_restage returns Ok");

        // LoadAndReplayBootstrap must be rejected once elaboration has started.
        w.load_and_replay_bootstrap_async(
            Some((base_img.clone(), vec![(0, h0)])),
            boot,
            vec![(0, h0), (1, h1)],
        ).unwrap();
        let post_err = w.await_bootstrap_image().expect_err("LoadAndReplayBootstrap must fail after BeginModule");
        assert!(post_err.contains("before elaboration starts"), "{post_err}");

        // After BeginModule has marked the trust log started, both an import-root kernel and a
        // restarted kernel built from sources must accept the replayed suffix M1 via TrustState.
        let trust_log = w.trust_log_path().map(std::path::Path::to_path_buf);
        let sources = KernelSources {
            image: Some((base_img.clone(), vec![(0, h0)])),
            image_slots: None,
            registered: vec![(1, "M1".into())],
            imported: vec![(m1.clone(), at1.clone(), false)],
            partial_axioms: Vec::new(),
            unexposed_defs: Default::default(),
            trust_log: trust_log.clone(),
        };
        let mut root_k = BuildKernel::open_root_with(
            || BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None),
            &sources,
            &[(m1.clone(), at1.clone(), false)],
            2,
            "RootM2",
            &[1],
            &[],
            true,
            &[],
            0,
        ).unwrap();
        assert!(root_k.declared(&st, b_n));
        drop(root_k);

        let mut restarted = BuildKernel::from_sources_with(
            || BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None),
            &sources,
            vec![(m1, at1, false)],
        ).unwrap();
        assert!(restarted.declared(&st, b_n));
        drop(restarted);

        // Verify the restaged image loads cleanly in a fresh worker.
        let mut check_w = BuildKernel::start_bin(&bin).unwrap();
        check_w.load_bootstrap_image(&restaged, vec![(0, h0), (1, h1)], vec![]).unwrap();
        assert!(check_w.declared(&st, a_n));
        assert!(check_w.declared(&st, b_n));
        drop(check_w);
        drop(w);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn load_and_replay_bootstrap_rejects_second_worker_after_start_and_recovers_corrupt_base() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-live-bootstrap-two-workers-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("A");
        let b_n = st.names.of("B");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_b = Const { name: b_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());

        let mut prod = BuildKernel::start_bin(&bin).unwrap();
        prod.register_modules(&[(0, "M0".into()), (1, "M1".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m0.clone()).unwrap();
        prod.check(&st, &env, &[&c_a]).unwrap();
        let (h0, sec0) = prod.commit_module(Provenance::Source).unwrap();
        let base_img = dir.join("base.image");
        prod.write_image(&base_img).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m1.clone()).unwrap();
        prod.check(&st, &env, &[&c_b]).unwrap();
        let (h1, sec1) = prod.commit_module(Provenance::Source).unwrap();
        drop(prod);

        let sec0_path = dir.join("m0.sec");
        let sec1_path = dir.join("m1.sec");
        std::fs::write(&sec0_path, &sec0).unwrap();
        std::fs::write(&sec1_path, &sec1).unwrap();
        let at1 = SectionAt { path: sec1_path.clone(), offset: 0, len: sec1.len() as u64, hash: h1 };
        let boot = BootstrapSections {
            partial_axioms: Vec::new(),
            unexposed_defs: Default::default(), sections: vec![
                (NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                 SectionAt { path: sec0_path, offset: 0, len: sec0.len() as u64, hash: h0 }),
                (NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                 at1.clone()),
            ],
        };

        // 1. Corrupt prefix image returns Err and leaves the worker usable for fallback load_bootstrap_image.
        let corrupt_img = dir.join("corrupt.image");
        std::fs::write(&corrupt_img, b"not a valid kernel snapshot").unwrap();
        let mut recover = BuildKernel::start_bin(&bin).unwrap();
        recover.load_and_replay_bootstrap_async(
            Some((corrupt_img, vec![(0, h0)])),
            boot.clone(),
            vec![(0, h0), (1, h1)],
        ).unwrap();
        assert!(recover.await_bootstrap_image().is_err(), "corrupt prefix image must fail LoadAndReplayBootstrap");
        assert!(recover.alive(), "failed prefix load must leave worker alive for fallback");
        recover.load_bootstrap_image(&base_img, vec![(0, h0)], vec![]).unwrap();
        assert!(recover.declared(&st, a_n));
        drop(recover);

        // 2. Two already-running workers sharing one trust journal: once A begins a module,
        //    B must see build_started via sync_from_log() and refuse LoadAndReplayBootstrap
        //    without appending M1 to the journal.
        let mut worker_a = BuildKernel::start_bin(&bin).unwrap();
        let trust_log = worker_a.trust_log_path().map(std::path::Path::to_path_buf);
        let mut worker_b = BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None).unwrap();
        worker_a.load_bootstrap_image(&base_img, vec![(0, h0)], vec![]).unwrap();
        worker_b.load_bootstrap_image(&base_img, vec![(0, h0)], vec![]).unwrap();

        worker_a.register_modules(&[(2, "M2".into())]).unwrap();
        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        worker_a.begin_module(m2).unwrap();

        worker_b.load_and_replay_bootstrap_async(
            Some((base_img.clone(), vec![(0, h0)])),
            boot,
            vec![(0, h0), (1, h1)],
        ).unwrap();
        let err = worker_b.await_bootstrap_image().expect_err("already-running worker B must reject replay after A began a module");
        assert!(err.contains("before elaboration starts"), "{err}");

        // Confirm M1 was NOT appended to the shared trust journal.
        let mut worker_c = BuildKernel::start_bin_with_trust(&bin, None, trust_log, false, None).unwrap();
        worker_c.load_bootstrap_image(&base_img, vec![(0, h0)], vec![]).unwrap();
        worker_c.register_modules(&[(1, "M1".into())]).unwrap();
        let imp_err = worker_c.import_section(m1.clone(), at1.clone()).expect_err("M1 must remain uncommitted in the shared trust journal");
        assert!(imp_err.contains("uncommitted"), "{imp_err}");

        drop(worker_c);
        drop(worker_b);
        drop(worker_a);

        // 3. Mid-replay publication race: synchronize deterministically AFTER the initial pre-replay
        //    check and replay_bootstrap_sections(), right before commit_bootstrap_sections(). A peer
        //    appends STARTED to the shared trust log, and LoadAndReplayBootstrap MUST fail specifically
        //    at publication time ("raced with elaboration start"), reset its kernel, and leave M1
        //    uncommitted in the shared journal.
        let race_log = dir.join("race-trust.log");
        std::fs::write(&race_log, b"").unwrap();
        let trust_race = std::sync::Mutex::new(TrustState::with_log(&race_log).unwrap());
        let race_log_hook = race_log.clone();
        LOAD_REPLAY_BEFORE_COMMIT_HOOK.with(|h| {
            *h.borrow_mut() = Some(Box::new(move || {
                let mut peer = TrustState::with_log(&race_log_hook).unwrap();
                peer.mark_started().unwrap();
            }));
        });
        let mut race_kernel = test_kernel();
        let mut race_ep = Endpoint::local();
        let mut race_frozen = None;
        let mut race_reqs = Vec::new();
        send(&mut race_reqs, &Request::LoadAndReplayBootstrap(
            Some((base_img.clone(), vec![(0, h0)])),
            BootstrapSections {
                partial_axioms: Vec::new(),
                unexposed_defs: Default::default(), sections: vec![
                    (NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                     SectionAt { path: dir.join("m0.sec"), offset: 0, len: sec0.len() as u64, hash: h0 }),
                    (NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                     at1.clone()),
                ],
            },
        )).unwrap();
        send(&mut race_reqs, &Request::Declared(name(&st, b_n))).unwrap();
        send(&mut race_reqs, &Request::Quit).unwrap();
        let mut race_out = Vec::new();
        requests(&mut race_kernel, &mut race_reqs.as_slice(), &mut race_out, &mut race_ep, &mut race_frozen, &trust_race).unwrap();
        let mut race_cur = race_out.as_slice();
        let RequestError::Refused(race_err) = receive::<Response>(&mut race_cur).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(race_err.contains("raced with elaboration start"), "must fail at publication check, got: {race_err}");
        assert_eq!(receive::<Response>(&mut race_cur).unwrap().result.unwrap(), [0u8], "raced replay must reset kernel");
        assert!(!trust_race.lock().unwrap().committed.contains(&(1, h1)), "raced replay must not trust M1 locally");

        let mut worker_e = BuildKernel::start_bin_with_trust(&bin, None, Some(race_log), false, None).unwrap();
        worker_e.load_bootstrap_image(&base_img, vec![(0, h0)], vec![]).unwrap();
        worker_e.register_modules(&[(1, "M1".into())]).unwrap();
        let race_imp_err = worker_e.import_section(m1.clone(), at1.clone()).expect_err("raced replay must not commit M1 to trust log");
        assert!(race_imp_err.contains("uncommitted"), "{race_imp_err}");
        drop(worker_e);

        // 3b. Partial suffix replay failure (valid M1, missing M2): LoadAndReplayBootstrap must leave
        //     the live kernel untouched (Declared(B) == false) and write nothing to the trust journal.
        let partial_log = dir.join("partial-trust.log");
        std::fs::write(&partial_log, b"").unwrap();
        let trust_partial = std::sync::Mutex::new(TrustState::with_log(&partial_log).unwrap());
        let mut partial_kernel = test_kernel();
        let mut partial_ep = Endpoint::local();
        let mut partial_frozen = None;
        let mut partial_reqs = Vec::new();
        let missing_at2 = SectionAt { path: dir.join("missing-m2.sec"), offset: 0, len: 16, hash: [0x22u8; 32] };
        send(&mut partial_reqs, &Request::LoadAndReplayBootstrap(
            Some((base_img.clone(), vec![(0, h0)])),
            BootstrapSections {
                partial_axioms: Vec::new(),
                unexposed_defs: Default::default(), sections: vec![
                    (NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                     SectionAt { path: dir.join("m0.sec"), offset: 0, len: sec0.len() as u64, hash: h0 }),
                    (NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                     at1.clone()),
                    (NativeModule { index: 2, name: "M2".into(), imports: vec![(0, h0), (1, h1)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                     missing_at2),
                ],
            },
        )).unwrap();
        send(&mut partial_reqs, &Request::Declared(name(&st, b_n))).unwrap();
        send(&mut partial_reqs, &Request::Quit).unwrap();
        let mut partial_out = Vec::new();
        requests(&mut partial_kernel, &mut partial_reqs.as_slice(), &mut partial_out, &mut partial_ep, &mut partial_frozen, &trust_partial).unwrap();
        let mut partial_cur = partial_out.as_slice();
        assert!(receive::<Response>(&mut partial_cur).unwrap().result.is_err(), "missing M2 section must fail replay");
        assert_eq!(receive::<Response>(&mut partial_cur).unwrap().result.unwrap(), [0u8], "failed partial replay must not expose M1 in live kernel");
        assert!(!trust_partial.lock().unwrap().committed.contains(&(1, h1)), "failed partial replay must not trust M1 locally");
        let reloaded_partial = TrustState::with_log(&partial_log).unwrap();
        assert!(!reloaded_partial.committed.contains(&(1, h1)), "failed partial replay must not journal M1");

        // 4. await_restage returns Err instead of panicking if the worker dies before replying.
        let mut doomed = BuildKernel::start_bin(&bin).unwrap();
        let pid_to_kill = doomed.worker_pid().unwrap();
        leap_sys::process::kill(pid_to_kill as i32, false).unwrap();
        let res = doomed.await_restage(&dir.join("missing.image"));
        assert!(res.is_err(), "dead worker await_restage must return Err, not panic");
        drop(doomed);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn trust_log_fails_closed_on_io_error_and_torn_record() {
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-trust-io-fail-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Build a real kernel section for M1 so we can exercise LoadAndReplayBootstrap + ImportSection end-to-end.
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("A");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());
        let mut prod = BuildKernel::start_bin(&bin).unwrap();
        prod.register_modules(&[(0, "M0".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m0.clone()).unwrap();
        prod.check(&st, &env, &[&c_a]).unwrap();
        let (h0, sec0) = prod.commit_module(Provenance::Source).unwrap();
        drop(prod);
        let sec0_path = dir.join("m0.sec");
        std::fs::write(&sec0_path, &sec0).unwrap();
        let at0 = SectionAt { path: sec0_path, offset: 0, len: sec0.len() as u64, hash: h0 };

        let log_path = dir.join("trust.log");
        std::fs::write(&log_path, b"").unwrap();

        // 1. Injected write failure (read-only fd): LoadAndReplayBootstrap fails in commit_bootstrap_sections,
        //    does NOT grant local trust in `committed`, resets kernel, and leaves the journal clean.
        let mut ts = TrustState::new();
        ts.log = Some(TrustLog { file: std::fs::File::open(&log_path).unwrap(), read_offset: 0 });
        assert!(ts.mark_started().is_err(), "failed STARTED write must return Err");
        assert!(!ts.build_started, "failed STARTED write must not set build_started locally");
        let trust = std::sync::Mutex::new(ts);

        let mut kernel = test_kernel();
        let mut ep = Endpoint::local();
        let mut frozen = None;
        let mut reqs1 = Vec::new();
        send(&mut reqs1, &Request::LoadAndReplayBootstrap(
            None,
            BootstrapSections {
                partial_axioms: Vec::new(),
                unexposed_defs: Default::default(), sections: vec![(
                    NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() },
                    at0.clone(),
                )],
            },
        )).unwrap();
        send(&mut reqs1, &Request::Quit).unwrap();
        let mut out1 = Vec::new();
        requests(&mut kernel, &mut reqs1.as_slice(), &mut out1, &mut ep, &mut frozen, &trust).unwrap();
        let mut cur1 = out1.as_slice();
        let RequestError::Refused(pub_err) = receive::<Response>(&mut cur1).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(pub_err.contains("write kernel trust log"), "unexpected error: {pub_err}");
        assert!(!trust.lock().unwrap().committed.contains(&(0, h0)), "failed journal write must not trust digest locally");

        // Peer appends STARTED afterwards; the same worker syncs it and refuses ImportSection for M0.
        let mut peer = TrustState::with_log(&log_path).unwrap();
        peer.mark_started().unwrap();
        let mut reqs2 = Vec::new();
        send(&mut reqs2, &Request::RegisterModule { index: 0, name: "M0".into() }).unwrap();
        send(&mut reqs2, &Request::ImportSection(m0.clone(), at0.clone())).unwrap();
        send(&mut reqs2, &Request::Quit).unwrap();
        let mut out2 = Vec::new();
        requests(&mut kernel, &mut reqs2.as_slice(), &mut out2, &mut ep, &mut frozen, &trust).unwrap();
        let mut cur2 = out2.as_slice();
        assert!(receive::<Response>(&mut cur2).unwrap().result.is_ok());
        let RequestError::Refused(imp_err) = receive::<Response>(&mut cur2).unwrap().result.unwrap_err() else { panic!("expected refusal") };
        assert!(imp_err.contains("uncommitted kernel section"), "same worker must refuse M0 after failed publication: {imp_err}");

        // 2. Real ENOSPC via /dev/full on try_append_atomic fails closed.
        if let Ok(full_file) = std::fs::OpenOptions::new().read(true).write(true).open("/dev/full") {
            let mut full_log = TrustLog { file: full_file, read_offset: 0 };
            assert!(full_log.try_append_atomic(&[TRUST_TAG_STARTED]).is_err());
        }

        // 3. A 36-byte torn COMMITTED record (missing 1 byte) must NOT swallow a peer's 1-byte
        //    STARTED marker into a valid-looking 37-byte record; mark_started must validate the
        //    tail under the exclusive lock and fail closed without appending.
        let torn36_path = dir.join("torn36.log");
        std::fs::write(&torn36_path, b"").unwrap();
        let mut running_peer = TrustState::with_log(&torn36_path).unwrap();
        let mut torn36 = vec![0x22u8; 36];
        torn36[0] = TRUST_TAG_COMMITTED;
        std::fs::write(&torn36_path, &torn36).unwrap();
        let err36 = running_peer.mark_started().expect_err("mark_started must reject a 36-byte torn COMMITTED tail");
        assert!(err36.contains("truncated COMMITTED"), "{err36}");
        assert!(!running_peer.build_started);
        assert_eq!(std::fs::metadata(&torn36_path).unwrap().len(), 36, "STARTED byte must not be appended to torn record");
        assert!(TrustState::with_log(&torn36_path).is_err(), "torn 36-byte trust log must fail closed on reload");

        // 3b. Post-install trust journal failures in ImportCachedSection and CommitModule must exit
        //     `requests()` (making the mutated kernel irreversible) rather than returning an ordinary
        //     recoverable RPC error that lets callers reuse a kernel containing the failed module.
        let ro_log_cached = dir.join("ro-cached.log");
        std::fs::write(&ro_log_cached, b"").unwrap();
        let mut ts_cached = TrustState::new();
        ts_cached.log = Some(TrustLog { file: std::fs::File::open(&ro_log_cached).unwrap(), read_offset: 0 });
        let trust_cached = std::sync::Mutex::new(ts_cached);
        let mut cached_reqs = Vec::new();
        send(&mut cached_reqs, &Request::RegisterModule { index: 0, name: "M0".into() }).unwrap();
        send(&mut cached_reqs, &Request::ImportCachedSection(m0.clone(), at0.clone())).unwrap();
        send(&mut cached_reqs, &Request::Quit).unwrap();
        let mut cached_out = Vec::new();
        let cached_res = requests(&mut test_kernel(), &mut cached_reqs.as_slice(), &mut cached_out, &mut Endpoint::local(), &mut None, &trust_cached);
        assert!(matches!(cached_res, Ok(Stop::Closed)), "post-import trust failure must close endpoint: {cached_res:?}");
        let mut cached_cur = cached_out.as_slice();
        assert!(receive::<Response>(&mut cached_cur).unwrap().result.is_ok());
        let RequestError::Irreversible(cached_err) = receive::<Response>(&mut cached_cur).unwrap().result.unwrap_err() else { panic!("expected irreversible error") };
        assert!(cached_err.contains("write kernel trust log"), "{cached_err}");
        assert!(cached_cur.is_empty(), "endpoint must close before serving queued requests");

        let ro_log_commit = dir.join("ro-commit.log");
        std::fs::write(&ro_log_commit, b"").unwrap();
        let mut ts_commit = TrustState::new();
        ts_commit.build_started = true;
        ts_commit.begun.insert(0);
        ts_commit.log = Some(TrustLog { file: std::fs::File::open(&ro_log_commit).unwrap(), read_offset: 0 });
        let trust_commit = std::sync::Mutex::new(ts_commit);
        let mut commit_reqs = Vec::new();
        send(&mut commit_reqs, &Request::RegisterModule { index: 0, name: "M0".into() }).unwrap();
        send(&mut commit_reqs, &Request::BeginModule(m0.clone())).unwrap();
        send(&mut commit_reqs, &Request::CommitModule(Provenance::Source)).unwrap();
        send(&mut commit_reqs, &Request::Quit).unwrap();
        let mut commit_out = Vec::new();
        let commit_res = requests(&mut test_kernel(), &mut commit_reqs.as_slice(), &mut commit_out, &mut Endpoint::local(), &mut None, &trust_commit);
        assert!(matches!(commit_res, Ok(Stop::Closed)), "post-commit trust failure must close endpoint: {commit_res:?}");
        let mut commit_cur = commit_out.as_slice();
        assert!(receive::<Response>(&mut commit_cur).unwrap().result.is_ok());
        assert!(receive::<Response>(&mut commit_cur).unwrap().result.is_ok());
        let RequestError::Irreversible(commit_err) = receive::<Response>(&mut commit_cur).unwrap().result.unwrap_err() else { panic!("expected irreversible error") };
        assert!(commit_err.contains("write kernel trust log"), "{commit_err}");
        assert!(commit_cur.is_empty(), "endpoint must close before serving queued requests");

        // 4. start_restage failure consumes its own reply and does not poison pending_imports / register_modules.
        let mut w = BuildKernel::start_bin(&bin).unwrap();
        w.register_modules(&[(0, "M0".into())]).unwrap();
        w.begin_module(m0).unwrap();
        let restage_err = w.start_restage(&dir.join("in-module.image")).expect_err("start_restage inside module must fail");
        assert!(restage_err.contains("inside a module"), "{restage_err}");
        w.rollback_module().unwrap();
        w.register_modules(&[(1, "M1".into())]).unwrap();
        drop(w);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn session_threads_retire_after_idle_timeout_and_reuse_dormant_slot() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let mut base = BuildKernel::start_bin_no_instr(&bin).unwrap();
        base.register_modules(&[(0, "M1".into()), (1, "M2".into()), (2, "M3".into())]).unwrap();
        let worker_pid = base.worker_pid().expect("background kernel worker pid");
        let threads_of = || -> usize {
            std::fs::read_to_string(format!("/proc/{worker_pid}/status"))
                .ok()
                .and_then(|s| s.lines().find_map(|l| l.strip_prefix("Threads:")?.trim().parse::<usize>().ok()))
                .unwrap_or(0)
        };
        let baseline_threads = threads_of();
        let mut st = Store::empty();
        let prop = st.prop();
        let env = crate::env::Env::new(Vec::new());

        // Fork two concurrent sessions so two session slots are active at once.
        let pid = std::process::id();
        let s1_name = format!("leap-idle-retire-1-{pid}");
        let s2_name = format!("leap-idle-retire-2-{pid}");
        let (ep1, _) = base.fork_async(&s1_name, 1).unwrap();
        let (ep2, _) = base.fork_async(&s2_name, 1).unwrap();
        let mut k1 = BuildKernel::connect(&s1_name).unwrap();
        let mut k2 = BuildKernel::connect(&s2_name).unwrap();
        let c1 = Const { name: st.names.of("A1"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c2 = Const { name: st.names.of("A2"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        k1.begin_module(NativeModule { index: 0, name: "M1".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: false, expose_private_of: Vec::new(), unexposed_defs: Default::default() }).unwrap();
        k1.check(&st, &env, &[&c1]).unwrap();
        k2.begin_module(NativeModule { index: 1, name: "M2".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: false, expose_private_of: Vec::new(), unexposed_defs: Default::default() }).unwrap();
        k2.check(&st, &env, &[&c2]).unwrap();
        let active_threads = threads_of();
        assert!(active_threads >= baseline_threads + 2, "expected at least two session threads (baseline={baseline_threads}, active={active_threads})");
        assert_eq!(ep1.slot, 1);
        assert_eq!(ep2.slot, 2);
        drop(k1);
        drop(k2);

        // After SESSION_IDLE_TIMEOUT, both idle session threads must exit and move their slots to dormant.
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(3);
        while threads_of() > active_threads - 2 && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        assert!(
            threads_of() <= active_threads - 2,
            "both idle session threads should exit after timeout (baseline={baseline_threads}, active={active_threads}, now={})",
            threads_of()
        );

        // Re-opening a session must reuse the lowest dormant slot (slot 1) and check declarations cleanly.
        let s3_name = format!("leap-idle-retire-3-{pid}");
        let (ep3, _) = base.fork_async(&s3_name, 1).unwrap();
        assert_eq!(ep3.slot, 1, "re-opened session should reuse dormant slot 1");
        let mut k3 = BuildKernel::connect(&s3_name).unwrap();
        let c3 = Const { name: st.names.of("A3"), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        k3.begin_module(NativeModule { index: 2, name: "M3".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: false, expose_private_of: Vec::new(), unexposed_defs: Default::default() }).unwrap();
        k3.check(&st, &env, &[&c3]).unwrap();
        drop(k3);
        drop(base);
    }

    #[test]
    fn from_sources_and_open_root_preserve_user_cache_provenance_after_build_started() {
        let exe = std::env::current_exe().unwrap();
        let bin = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
            .unwrap_or_else(|| panic!("no leap-elab binary above {}", exe.display()));
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-revive-cached-provenance-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let cache_artifacts = crate::elab::lean_meta::cache_dir().join("artifacts");
        std::fs::create_dir_all(&cache_artifacts).unwrap();
        let cache_m2 = cache_artifacts.join(format!(".test-revive-m2-{pid}.sec"));
        let cache_m4 = cache_artifacts.join(format!(".test-revive-m4-{pid}.sec"));
        struct Cleanup(Vec<std::path::PathBuf>, std::path::PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                for p in &self.0 { let _ = std::fs::remove_file(p); }
                let _ = std::fs::remove_dir_all(&self.1);
            }
        }
        let _cleanup = Cleanup(vec![cache_m2.clone(), cache_m4.clone()], dir.clone());

        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("A");
        let b_n = st.names.of("B");
        let c_n = st.names.of("C");
        let d_n = st.names.of("D");
        let e_n = st.names.of("E");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_b = Const { name: b_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_c = Const { name: c_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_d = Const { name: d_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_e = Const { name: e_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(Vec::new());

        let mut prod = BuildKernel::start_bin(&bin).unwrap();
        prod.register_modules(&[(0, "M0".into()), (1, "M1".into()), (2, "M2".into()), (3, "M3".into()), (4, "M4".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m0).unwrap();
        prod.check(&st, &env, &[&c_a]).unwrap();
        let (h0, _sec0) = prod.commit_module(Provenance::Source).unwrap();
        let boot_img = dir.join("boot.image");
        prod.write_image(&boot_img).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m1.clone()).unwrap();
        prod.check(&st, &env, &[&c_b]).unwrap();
        let (h1, sec1) = prod.commit_module(Provenance::Source).unwrap();

        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(0, h0), (1, h1)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m2.clone()).unwrap();
        prod.check(&st, &env, &[&c_c]).unwrap();
        let (h2, sec2) = prod.commit_module(Provenance::Source).unwrap();

        let m3 = NativeModule { index: 3, name: "M3".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m3.clone()).unwrap();
        prod.check(&st, &env, &[&c_d]).unwrap();
        let (h3, sec3) = prod.commit_module(Provenance::Source).unwrap();

        let m4 = NativeModule { index: 4, name: "M4".into(), imports: vec![(0, h0), (1, h1)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m4.clone()).unwrap();
        prod.check(&st, &env, &[&c_e]).unwrap();
        let (h4, sec4) = prod.commit_module(Provenance::Source).unwrap();
        drop(prod);

        let build_m1 = dir.join("m1.sec");
        let outside_m3 = dir.join("m3.sec");
        std::fs::write(&build_m1, &sec1).unwrap();
        std::fs::write(&cache_m2, &sec2).unwrap();
        std::fs::write(&outside_m3, &sec3).unwrap();
        std::fs::write(&cache_m4, &sec4).unwrap();

        let at1 = SectionAt { path: build_m1, offset: 0, len: sec1.len() as u64, hash: h1 };
        let at2 = SectionAt { path: cache_m2, offset: 0, len: sec2.len() as u64, hash: h2 };
        let at3 = SectionAt { path: outside_m3, offset: 0, len: sec3.len() as u64, hash: h3 };
        let at4 = SectionAt { path: cache_m4, offset: 0, len: sec4.len() as u64, hash: h4 };

        // Start a build worker with a trust log and commit M1 so `build_started = true` is persisted,
        // leaving M2 and M4 uncommitted in the trust log (matching a worker death before an async cached
        // import or deferred flush was acknowledged).
        let mut base = BuildKernel::start_bin(&bin).unwrap();
        base.load_bootstrap_image(&boot_img, vec![(0, h0)], vec![]).unwrap();
        base.register_modules(&[(1, "M1".into()), (2, "M2".into()), (3, "M3".into()), (4, "M4".into())]).unwrap();
        base.begin_module(m1.clone()).unwrap();
        base.check(&st, &env, &[&c_b]).unwrap();
        let (h1_live, _) = base.commit_module(Provenance::Source).unwrap();
        assert_eq!(h1_live, h1);
        let trust_log = base.trust_log_path().map(std::path::Path::to_path_buf);

        let sources = KernelSources {
            image: Some((boot_img.clone(), vec![(0, h0)])),
            image_slots: None,
            registered: vec![(1, "M1".into()), (2, "M2".into()), (3, "M3".into()), (4, "M4".into())],
            imported: vec![(m1.clone(), at1.clone(), false), (m2.clone(), at2.clone(), true), (m4.clone(), at4.clone(), true)],
            partial_axioms: Vec::new(),
            unexposed_defs: Default::default(),
            trust_log: trust_log.clone(),
        };

        // 1. Restarting from sources with `from_user_cache = true` on M2 must succeed via ImportCachedSection.
        let mut revived = BuildKernel::from_sources_with(
            || BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None),
            &sources,
            vec![(m1.clone(), at1.clone(), false), (m2.clone(), at2.clone(), true)],
        ).unwrap();
        assert!(revived.declared(&st, b_n));
        assert!(revived.declared(&st, c_n));
        drop(revived);

        // 2. Opening an import root over a still-uncommitted user-cache section (M4) must also succeed.
        let mut root_k = BuildKernel::open_root_with(
            || BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None),
            &sources,
            &[(m1.clone(), at1.clone(), false), (m4.clone(), at4.clone(), true)],
            5,
            "RootM5",
            &[4],
            &[],
            true,
            &[],
            0,
        ).unwrap();
        assert!(root_k.declared(&st, e_n));
        drop(root_k);

        // 3. Trust boundaries remain intact: an uncommitted section outside user cache is refused even when
        // marked `from_user_cache = true`, and an uncommitted section with `from_user_cache = false` is refused.
        let outside_err = match BuildKernel::from_sources_with(
            || BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None),
            &sources,
            vec![(m1.clone(), at1.clone(), false), (m3.clone(), at3.clone(), true)],
        ) {
            Ok(_) => panic!("section outside user cache must be refused"),
            Err(e) => e,
        };
        assert!(outside_err.contains("outside user cache"), "{outside_err}");

        let uncached_err = match BuildKernel::from_sources_with(
            || BuildKernel::start_bin_with_trust(&bin, None, trust_log.clone(), false, None),
            &sources,
            vec![(m1, at1, false), (m3, at3, false)],
        ) {
            Ok(_) => panic!("uncommitted non-cache section must be refused"),
            Err(e) => e,
        };
        assert!(uncached_err.contains("refusing to import uncommitted kernel section"), "{uncached_err}");

        // 4. `loss_reason` records the actual exit signal when the worker dies.
        let pid_to_kill = base.worker_pid().unwrap();
        assert!(base.alive());
        let _ = std::process::Command::new("kill").args(["-9", &pid_to_kill.to_string()]).status();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        let mut reason = None;
        while std::time::Instant::now() < deadline {
            if let Some(r) = base.loss_reason() {
                reason = Some(r);
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let reason = reason.expect("killed kernel worker must report a loss reason");
        assert!(reason.contains("exited ("), "expected child exit status in loss reason, got: {reason}");
        assert_eq!(base.loss_reason().as_deref(), Some(reason.as_str()), "loss reason must stay cached");
        assert!(!base.alive());
        drop(base);
    }

    #[test]
    fn begin_module_start_and_finish_preserve_refusal_and_commit() {
        use std::os::fd::AsRawFd;
        let (client, server) = std::os::unix::net::UnixStream::pair().unwrap();
        let reader = client.try_clone().unwrap();
        let fd = reader.as_raw_fd();
        let thread = std::thread::spawn(move || {
            let mut ep = Endpoint::local();
            let mut inp = BufReader::new(server.try_clone().unwrap());
            let mut out = BufWriter::new(server);
            send(&mut out, &ep.response(Ok(ep.id.bytes()), None, false)).unwrap();
            let trust = std::sync::Mutex::new(TrustState::new());
            requests(&mut test_kernel(), &mut inp, &mut out, &mut ep, &mut None, &trust).unwrap()
        });
        let mut kernel = Worker::ready(None, Box::new(client), Box::new(reader), fd).unwrap();
        kernel.register_module(0, "Module0").unwrap();

        // A refused BeginModule (unknown import index) returns RequestError::Refused and keeps the kernel alive.
        let mut bad = native(0);
        bad.imports.push((999, [0u8; 32]));
        kernel.begin_module_start(bad.clone()).unwrap();
        assert!(matches!(kernel.begin_module_finish(), Err(RequestError::Refused(_))));
        assert!(kernel.alive());

        // If an intermediate settling request consumes the BeginModule reply, begin_module_finish still reports Refused.
        kernel.begin_module_start(bad).unwrap();
        assert!(kernel.register_module(1, "Module1").is_err());
        assert!(matches!(kernel.begin_module_finish(), Err(RequestError::Refused(_))));
        assert!(kernel.alive());

        // Subsequent valid begin_module_start + begin_module_finish commits cleanly.
        kernel.begin_module_start(native(0)).unwrap();
        kernel.begin_module_finish().unwrap();
        kernel.commit_module(Provenance::Source).unwrap();
        drop(kernel);
        assert_eq!(thread.join().unwrap(), Stop::Quit);
    }
}
