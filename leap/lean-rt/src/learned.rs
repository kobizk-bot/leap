//! What a forked process learns about its functions, for the process it was forked from to take before it forks the
//! next: the declarations it added (by the host's resolution) and the functions it prepared code for. A build's zygote
//! forks a process per module; each one's first calls resolve declarations and prepare code that every later process
//! would repeat. The zygote takes what its processes learned ([`Rt::absorb`]) between forks, so that the processes it
//! forks after inherit it: declarations in a file the zygote mapped (an image or an artifact's region, which the
//! host's `inherited` test checks), prepared code for every function the zygote has the declaration of, and the decoded
//! signatures of the functions they called, whose lazy decoding would otherwise write the directory page they share,
//! and the values of the constants they computed, which every process would compute again into its entry table.
//! It also takes the slots of native code they resolved to imported functions ([`Rt::absorb_slots`]), which the
//! processes forked after would resolve again, writing the tables they share. A learning process saves neither its
//! prepared code nor its resolved slots for later runs: the zygote, which holds them all, saves them once.
use crate::interp::{Host, Kind, Rt};
use crate::native::encode_name;
use crate::obj::Ref;
use crate::views::{IrDecl, IrDeclView};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// What a process did since the fork, recorded as it happens: no step of learning visits every function.
#[derive(Default)]
pub(crate) struct Learning {
    /// The functions it prepared code for.
    coded: Vec<u32>,
    /// The constants whose values it computed.
    computed: Vec<u32>,
    /// The declarations it added, with their functions and object addresses.
    decls: Vec<(u32, usize)>,
    /// The slots resolved before the fork: those after are its own ([`Rt::learned_slots`]).
    pub(crate) slots_at_fork: usize,
    /// The native module tables initialized before the fork: those after are its own ([`Rt::learned_tables`]).
    pub(crate) tables_at_fork: usize,
    /// The native modules loaded before the fork: only descriptors in this prefix are inherited.
    pub(crate) modules_at_fork: usize,
}

/// Whether this process is learning ([`Rt::begin_learning`]): signatures decoded since are recorded in [`DECODED`].
static LEARNING: AtomicBool = AtomicBool::new(false);
/// The encoded names of declarations whose signatures a learning process decoded, on any thread.
static DECODED: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());

/// A signature decoded from declaration `decl` (`Head`'s first `Deref`): recorded while learning.
pub(crate) fn note_decoded<'a>(decl: impl FnOnce() -> Ref<'a, IrDecl>) {
    if LEARNING.load(Ordering::Relaxed) {
        let name = match decl().view() {
            IrDeclView::Fdecl(x) => x.f(),
            IrDeclView::Extern(x) => x.f(),
        };
        DECODED.lock().unwrap().push(encode_name(name));
    }
}

/// A function a process learned: its encoded name, the address of the declaration it added (0 for none), and whether
/// it computed the function's value (a constant).
pub type Learned = (Vec<u8>, usize, bool);

/// Union of lane reports for one runtime. Function ids stay fixed in its directory.
/// Keep encoded names only until the runtime can identify them, including declarations
/// that only a lane has seen. A name match must be exact before carrying over a computed bit.
#[derive(Default)]
pub struct LearnedSet {
    by_id: Vec<u8>,
    unresolved: hashbrown::HashMap<Vec<u8>, u8, rustc_hash::FxBuildHasher>,
}

impl LearnedSet {
    const SEEN: u8 = 1;
    const COMPUTED: u8 = 2;
    const DECL: u8 = 4;

    /// Leave each new fact in report order, with the cumulative computed flag used by `absorb`.
    pub fn retain_new<H: Host>(&mut self, rt: &Rt<H>, rows: &mut Vec<Learned>) {
        // Absorbing a report can register a declaration that no later lane reports.
        // Match only the newly assigned ids, leaving the imported directory untouched.
        let first = self.by_id.len();
        self.by_id.resize(rt.fns.len(), 0);
        for id in first..self.by_id.len() {
            if self.unresolved.is_empty() { break; }
            let name = encode_name(rt.fns.imported_name(id));
            if let Some(flags) = self.unresolved.remove(name.as_slice()) {
                self.by_id[id] = flags;
            }
        }
        rows.retain_mut(|(name, addr, computed)| {
            let flags = if let Some(id) = rt.find_encoded(name) {
                &mut self.by_id[id as usize]
            } else {
                self.unresolved.entry_ref(name.as_slice()).or_default()
            };
            let need = Self::SEEN | if *computed { Self::COMPUTED } else { 0 }
                | if *addr != 0 { Self::DECL } else { 0 };
            if *flags & need == need { return false; }
            *flags |= need;
            *computed = *flags & Self::COMPUTED != 0;
            true
        });
    }

    #[cfg(test)]
    pub(crate) fn unresolved_len(&self) -> usize { self.unresolved.len() }

    /// The process-independent rows, including names still unknown to the parent.
    pub fn persisted<H: Host>(&self, rt: &Rt<H>) -> Vec<(Vec<u8>, bool)> {
        let known = self.by_id.iter().enumerate().filter(|&(_, &flags)| flags != 0)
            .map(|(i, &flags)| (encode_name(rt.fns.imported_name(i)), flags & Self::COMPUTED != 0));
        known.chain(self.unresolved.iter().map(|(name, &flags)| (name.clone(), flags & Self::COMPUTED != 0))).collect()
    }
}

impl<H: Host> Rt<H> {
    /// Start recording what this process learns: call right after the fork.
    pub fn begin_learning(&mut self) {
        self.inherit_names();
        self.learning = Some(Box::new(Learning {
            slots_at_fork: self.resolved_count(),
            tables_at_fork: self.initialized_tables_count(),
            modules_at_fork: self.loaded_modules_count(),
            ..Learning::default()
        }));
        DECODED.lock().unwrap().clear();
        LEARNING.store(true, Ordering::Relaxed);
    }

    /// Whether this process is learning: it hands what it learns to its zygote rather than saving it.
    pub fn is_learning(&self) -> bool {
        self.learning.is_some()
    }

    /// A declaration added: kept while learning.
    pub(crate) fn learn_decl(&mut self, f: u32, addr: usize) {
        if let Some(l) = &mut self.learning { l.decls.push((f, addr)); }
    }

    /// Code prepared for function `f`: kept while learning.
    pub(crate) fn learn_code(&mut self, f: u32) {
        if let Some(l) = &mut self.learning { l.coded.push(f); }
    }

    /// The value of constant `f` computed: kept while learning.
    pub(crate) fn learn_constant(&mut self, f: u32) {
        if self.fns[f as usize].const_failed { return; }
        if let Some(l) = &mut self.learning { l.computed.push(f); }
    }

    /// What this process learned since [`Rt::begin_learning`]: the declarations it added, each with its address, and
    /// the functions it prepared code for that had none at the fork, those whose signatures it decoded and the constants
    /// it computed (address 0).
    pub fn learned(&self) -> Vec<Learned> {
        let Some(l) = &self.learning else { return Vec::new() };
        let computed: rustc_hash::FxHashSet<u32> = l.computed.iter().copied().collect();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut out = Vec::new();
        for &(f, d) in &l.decls {
            let name = encode_name(self.fns[f as usize].name());
            if seen.insert(name.clone()) { out.push((name, d, computed.contains(&f))); }
        }
        for &f in l.coded.iter().filter(|&&f| self.preparable(f)).chain(&l.computed) {
            let name = encode_name(self.fns[f as usize].name());
            if seen.insert(name.clone()) { out.push((name, 0, computed.contains(&f))); }
        }
        let decoded = std::mem::take(&mut *DECODED.lock().unwrap());
        for name in decoded {
            if seen.insert(name.clone()) { out.push((name, 0, false)); }
        }
        out
    }

    /// A function whose code [`Rt::absorb`] prepares: one run from its IR declaration.
    fn preparable(&self, f: u32) -> bool {
        let fun = &self.fns[f as usize];
        matches!(fun.kind, Kind::Ir) && !fun.host && fun.native.is_none() && !self.has_image_native(f) && fun.head.is_some()
    }

    /// Take what forked processes learned: add each declaration at the address a process kept (in an image or build
    /// region it inherited from this one at its fork, so the same object here: this process never unmaps either) whose
    /// name is the one learned, decode each function's
    /// signature, prepare the code of each function with a declaration and no code yet, and compute each constant
    /// without an initializer that a process computed without an effect: one that fails is left to the processes. A
    /// process that already has the value of a constant with an effect (one that writes a reference or prints a message)
    /// learns the constants made from it all the same, so one that needs a constant no process learned is left to the
    /// processes too: computed here, the effect would be missing from each of their modules. A constant
    /// no process computed stays uncomputed, as Lean's interpreter computes a constant at its first use: a closed term
    /// of a function never called may not terminate. Returns the declarations added and the functions prepared.
    pub fn absorb(&mut self, learned: &[Learned]) -> (usize, usize) {
        let (mut added, mut prepared) = (0, 0);
        let mut computed_ids = Vec::new();
        for (name, addr, computed) in learned {
            let f = if *addr != 0
                // SAFETY: `save_learned` keeps only addresses in images or build regions inherited from this process at fork.
                && let Ok(decl) = unsafe { Ref::from_word(*addr as u64) }.downcast::<IrDecl>()
                && let decl_name = match decl.view() { IrDeclView::Fdecl(x) => x.f(), IrDeclView::Extern(x) => x.f() }
                && crate::native::encoded_is(name, decl_name)
            {
                let f = self.fun_id_of(decl_name);
                if self.fns[f as usize].head.is_none() {
                    self.add_ir_decl(decl);
                    added += 1;
                }
                f
            } else {
                let Some(f) = self.find_encoded(name) else { continue };
                f
            };
            // Decode the signature (`Head`'s `Deref`) here, before the fork, rather than in each process.
            if let Some(h) = &self.fns[f as usize].head { let _: &crate::ir::DeclHead = h; }
            if self.fns[f as usize].code.is_none() && self.preparable(f) {
                self.code_of(f);
                prepared += 1;
            }
            if *computed {
                self.pure_constants.insert(f);
                computed_ids.push(f);
            }
        }
        // Each constant once all of this report's are known: a report lists them in no order of need.
        self.absorbing = true;
        for f in computed_ids {
            if !self.fns[f as usize].const_failed && self.computable(f) {
                // A constant's value is persistent, or shared with a reference for each use.
                match self.constant(f) {
                    Ok(v) => self.release_constant_use(f, v),
                    Err(_) => {
                        self.fns[f as usize].const_failed = true;
                        // The refusal is handled: its frames are not the next trap's.
                        self.trapped_frames.clear();
                    }
                }
            }
        }
        self.absorbing = false;
        self.refuse_signature_errors();
        (added, prepared)
    }
}
