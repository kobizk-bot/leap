//! Borrows lent to code the borrower calls back:
//! - [`LentSlot`]: a `&mut` value held for the duration of a call into code that reaches it again from the same thread.
//! - [`MutualSlot`]: mutual re-entrant lending between a thread-local layer `L` and a peer `L::Peer` across callbacks
//!   and cooperative fibers, where each side reaches the other only through a pointer published from its innermost live
//!   exclusive reference.

use std::any::TypeId;
use std::cell::{Cell, RefCell};
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::ptr::NonNull;
use std::thread::LocalKey;

/// A family of borrowed values, by lifetime: `Value<'a>` is what a lender lends for `'a` (a trait object
/// `dyn Trait + 'a`, typically).
pub trait Family: 'static {
    type Value<'a>: ?Sized + 'a;
}

/// The values lent by the lenders in progress on this slot, innermost last; each `None` while its borrower uses it.
pub struct LentSlot<F: Family> {
    lent: RefCell<Vec<Option<NonNull<F::Value<'static>>>>>,
    family: PhantomData<F>,
}

impl<F: Family> Default for LentSlot<F> {
    fn default() -> Self {
        LentSlot { lent: RefCell::new(Vec::new()), family: PhantomData }
    }
}

/// Takes the lender's entry off the slot when the lend ends, also when it unwinds.
struct Lend<'s, F: Family> {
    slot: &'s LentSlot<F>,
    depth: usize,
}

impl<F: Family> Drop for Lend<'_, F> {
    fn drop(&mut self) {
        self.slot.lent.borrow_mut().truncate(self.depth);
    }
}

impl<F: Family> LentSlot<F> {
    /// Run `f` with `value` lent on this slot: [`LentSlot::with`] reaches it from within `f`.
    pub fn lend<'a, R>(&self, value: &'a mut F::Value<'a>, f: impl FnOnce() -> R) -> R {
        let ptr: NonNull<F::Value<'a>> = NonNull::from(value);
        // SAFETY: the same pointer, its lifetime erased: `Value<'a>` and `Value<'static>` differ only in lifetime, so
        // the pointer has the same layout (a thin or fat pointer alike). The erased pointer is used only by `with`
        // while this entry is on the slot, which `Lend` removes before `lend` returns, so within `'a`.
        let ptr: NonNull<F::Value<'static>> = unsafe { std::mem::transmute_copy(&ptr) };
        let depth = {
            let mut lent = self.lent.borrow_mut();
            lent.push(Some(ptr));
            lent.len() - 1
        };
        let _lend = Lend { slot: self, depth };
        f()
    }

    /// Run `f` on the innermost value lent on this slot, which is taken from the slot meanwhile (a call back into
    /// the same lender from `f` finds none): `None` when nothing is lent, or the innermost value is in use.
    pub fn with<R>(&self, f: impl for<'b> FnOnce(&'b mut F::Value<'b>) -> R) -> Option<R> {
        let (depth, ptr) = {
            let mut lent = self.lent.borrow_mut();
            let depth = lent.len().checked_sub(1)?;
            (depth, lent[depth].take()?)
        };
        /// Puts the value back when `f` ends, also when it unwinds.
        struct Restore<'s, F: Family> {
            slot: &'s LentSlot<F>,
            depth: usize,
            ptr: NonNull<F::Value<'static>>,
        }
        impl<F: Family> Drop for Restore<'_, F> {
            fn drop(&mut self) {
                if let Some(entry) = self.slot.lent.borrow_mut().get_mut(self.depth) {
                    *entry = Some(self.ptr);
                }
            }
        }
        let restore = Restore { slot: self, depth, ptr };
        // SAFETY: the value a `lend` in progress on this thread lends (its entry is on the slot, so its `'a` has not
        // ended), and no other reference to it is live: its lender passed it in as `&mut` and does not use it until
        // `lend` returns, and the entry is taken while this borrow lives, so no other `with` hands it out.
        Some(f(unsafe { reborrow::<F>(restore.ptr) }))
    }
}

/// The value behind `ptr`, borrowed for `'b`, within the lend that put it on the slot.
///
/// # Safety
/// `ptr` is a lent value's, its lend still in progress and `'b` within it, and no other reference to it is live for
/// `'b`.
unsafe fn reborrow<'b, F: Family>(ptr: NonNull<F::Value<'static>>) -> &'b mut F::Value<'b> {
    // SAFETY: the pointer at the lifetime it was lent at or shorter (the caller's), same layout as `lend` argues.
    let ptr: NonNull<F::Value<'b>> = unsafe { std::mem::transmute_copy(&ptr) };
    // SAFETY: the caller's: a live value, not otherwise referenced for `'b`.
    unsafe { &mut *ptr.as_ptr() }
}

// Mutual re-entrant lending between a thread-local layer and its peer across callbacks and fibers.

/// Sentinel stored in [`MutualSlot`] while a holder actively holds `&mut L`.
const HELD: *mut () = std::ptr::dangling_mut::<()>();

/// A layer type `L` that mutually lends itself with a peer `Self::Peer` through a [`MutualSlot`].
pub trait MutualLayer: 'static {
    type Peer: 'static;
    fn peer_slot(&mut self) -> &mut PeerSlot<Self::Peer>;
    fn peer_slot_ref(&self) -> &PeerSlot<Self::Peer>;
}

/// The peer published to a [`MutualLayer`], with the identity of the forked peer scope (0 outside forks).
pub struct PeerSlot<E> {
    ptr: *mut E,
    fork: u64,
}

impl<E> Clone for PeerSlot<E> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<E> Copy for PeerSlot<E> {}

impl<E> PeerSlot<E> {
    pub const fn empty() -> Self {
        Self { ptr: std::ptr::null_mut(), fork: 0 }
    }

    pub fn is_present(&self) -> bool {
        !self.ptr.is_null()
    }

    /// Borrow the peer through a shared borrow of its layer: nothing can mutate the peer or enter the layer meanwhile.
    pub fn get_ref(&self) -> &E {
        assert!(!self.ptr.is_null(), "the meta layer's runtime works for no elaborator");
        // SAFETY: `self.ptr` was published from an exclusive `&mut E` held live by an enclosing `enter` or `with_peer`,
        // and `&self` precludes any mutable re-entry while this shared borrow is alive.
        unsafe { &*self.ptr }
    }
}

/// Thread-local holder of a [`MutualLayer`] and its active fork scopes.
pub struct MutualSlot {
    layer: Cell<*mut ()>,
    ty: Cell<Option<TypeId>>,
    off: Cell<bool>,
    forks: RefCell<Vec<u64>>,
    last_fork: Cell<u64>,
}

impl MutualSlot {
    pub const fn new() -> Self {
        Self {
            layer: Cell::new(std::ptr::null_mut()),
            ty: Cell::new(None),
            off: Cell::new(false),
            forks: RefCell::new(Vec::new()),
            last_fork: Cell::new(0),
        }
    }

    /// Whether a layer is installed or loaded on this thread.
    pub fn loaded(&self) -> bool {
        !self.layer.get().is_null()
    }

    fn check_type<L: 'static>(&self) {
        let tid = TypeId::of::<L>();
        match self.ty.get() {
            Some(existing) => assert_eq!(existing, tid, "mutual slot accessed with mismatched layer type"),
            None => self.ty.set(Some(tid)),
        }
    }

    /// Install a pre-built layer owned for the lifetime of the returned guard.
    pub fn install<L: MutualLayer>(key: &'static LocalKey<MutualSlot>, mut layer: Box<L>) -> Installed<L> {
        let ptr = (&mut *layer as *mut L).cast::<()>();
        key.with(|s| {
            assert!(s.layer.get().is_null() && !s.off.get(), "a proof worker installs one meta layer");
            s.ty.set(Some(TypeId::of::<L>()));
            s.layer.set(ptr);
        });
        Installed { key, layer }
    }

    fn holder<L: MutualLayer>(&self, load: impl FnOnce() -> Option<Box<L>>) -> Option<*mut L> {
        if self.off.get() {
            return None;
        }
        let p = self.layer.get();
        assert!(p != HELD, "the meta layer is entered while its runtime is in use");
        if !p.is_null() {
            self.check_type::<L>();
            return Some(p.cast::<L>());
        }
        match load() {
            Some(m) => {
                let p = Box::into_raw(m);
                self.ty.set(Some(TypeId::of::<L>()));
                self.layer.set(p.cast::<()>());
                Some(p)
            }
            None => {
                self.off.set(true);
                None
            }
        }
    }

    /// Enter the thread's layer (loading it on first use), publishing `peer` (if any) for callbacks until the returned
    /// guard drops.
    pub fn enter<'a, L: MutualLayer>(
        key: &'static LocalKey<MutualSlot>,
        peer: Option<&'a mut L::Peer>,
        load: impl FnOnce() -> Option<Box<L>>,
    ) -> Option<Entered<'a, L>> {
        let p = key.with(|s| {
            let p = s.holder(load)?;
            s.layer.set(HELD);
            Some(p)
        })?;
        // SAFETY: `p` came from `holder` (live `Box<L>` or active `lend`) and `HELD` prevents any second active
        // `&mut L` until `Entered::drop` restores `p` (or leaks permanently as `HELD`).
        let layer = unsafe { &mut *p };
        let peer_ptr = match peer {
            Some(e) => e as *mut L::Peer,
            None => std::ptr::null_mut(),
        };
        let outer = *layer.peer_slot_ref();
        // Native code that a forked peer lends enters for that forked peer.
        let fork = if std::ptr::eq(outer.ptr, peer_ptr) { outer.fork } else { 0 };
        let outer_peer = std::mem::replace(layer.peer_slot(), PeerSlot { ptr: peer_ptr, fork });
        Some(Entered { key, layer, saved: p.cast::<()>(), outer_peer, _peer: PhantomData })
    }

    /// Lend `layer` to callbacks run next, until the caller uses `layer` again.
    pub fn lend<L: MutualLayer>(&self, layer: &mut L) {
        self.check_type::<L>();
        self.layer.set((layer as *mut L).cast::<()>());
    }

    /// Borrow the layer's peer while lending `layer` to any re-entrant `enter` call made while using the peer.
    pub fn lend_peer<'a, L: MutualLayer>(&self, layer: &'a mut L) -> &'a mut L::Peer {
        let e = layer.peer_slot_ref().ptr;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        self.lend(layer);
        // SAFETY: `e` was published by an enclosing `enter` or `with_peer` that stays blocked on `layer` for `'a`,
        // and `&'a mut L` guarantees no other reference to `e` is live.
        unsafe { &mut *e }
    }

    /// Borrow the peer while keeping the layer marked `HELD` so callbacks cannot re-enter the layer.
    pub fn peer_held<'a, E>(&self, peer: &'a mut PeerSlot<E>) -> &'a mut E {
        let e = peer.ptr;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        if !self.layer.get().is_null() {
            self.layer.set(HELD);
        }
        // SAFETY: `e` was published by an enclosing `enter` or `with_peer`, and `&'a mut PeerSlot<E>` plus `HELD`
        // preclude any concurrent access or re-entry for `'a`.
        unsafe { &mut *e }
    }

    /// Run `f` with `layer` temporarily bound to a forked peer `peer`, tracking the fork id so suspended fibers cannot
    /// resume after `f` ends (including on unwind).
    pub fn with_forked_peer<L: MutualLayer, R>(&self, layer: &mut L, peer: &mut L::Peer, f: impl FnOnce(&mut L) -> R) -> R {
        let fork = self.last_fork.get() + 1;
        self.last_fork.set(fork);
        self.forks.borrow_mut().push(fork);
        let outer = std::mem::replace(layer.peer_slot(), PeerSlot { ptr: peer as *mut L::Peer, fork });
        let restore = RestorePeer { layer, outer, fork: Some((self, fork)) };
        f(restore.layer)
    }

    /// Capture what the running fiber holds of this slot and `peer`, for a fiber it starts.
    pub fn hold<E>(&self, peer: &PeerSlot<E>) -> Hold<E> {
        Hold { layer: self.layer.get(), peer: *peer }
    }

    /// Exchange what the running fiber holds with `held`, asserting any forked peer scope in `held` is still live.
    pub fn exchange_hold<E>(&self, held: &mut Hold<E>, peer: &mut PeerSlot<E>) {
        let fork = held.peer.fork;
        assert!(
            fork == 0 || self.forks.borrow().contains(&fork),
            "a Lean task runs after the realization it works for ended"
        );
        held.layer = self.layer.replace(held.layer);
        std::mem::swap(&mut held.peer, peer);
    }
}

impl Default for MutualSlot {
    fn default() -> Self {
        Self::new()
    }
}

struct RestorePeer<'a, L: MutualLayer> {
    layer: &'a mut L,
    outer: PeerSlot<L::Peer>,
    fork: Option<(&'a MutualSlot, u64)>,
}

impl<L: MutualLayer> Drop for RestorePeer<'_, L> {
    fn drop(&mut self) {
        if let Some((slot, fork)) = self.fork {
            let ended = slot.forks.borrow_mut().pop();
            assert_eq!(ended, Some(fork), "a realization's elaborator ends while it works for another");
        }
        *self.layer.peer_slot() = self.outer;
    }
}

/// Run `f` with `layer`'s peer slot bound to `peer`, restoring the previous peer on return or unwind.
pub fn with_peer<L: MutualLayer, R>(layer: &mut L, peer: &mut L::Peer, f: impl FnOnce(&mut L) -> R) -> R {
    let outer = std::mem::replace(layer.peer_slot(), PeerSlot { ptr: peer as *mut L::Peer, fork: 0 });
    let restore = RestorePeer { layer, outer, fork: None };
    f(restore.layer)
}

/// Owns a pre-installed layer on a worker thread until dropped.
pub struct Installed<L: MutualLayer> {
    key: &'static LocalKey<MutualSlot>,
    layer: Box<L>,
}

impl<L: MutualLayer> Drop for Installed<L> {
    fn drop(&mut self) {
        let expected = (&mut *self.layer as *mut L).cast::<()>();
        self.key.with(|s| {
            let p = s.layer.replace(std::ptr::null_mut());
            s.ty.set(None);
            assert_eq!(p, expected, "a proof worker ends while its meta layer is held");
        });
    }
}

/// What a suspended fiber holds of a [`MutualSlot`] and its peer slot.
pub struct Hold<E> {
    layer: *mut (),
    peer: PeerSlot<E>,
}

/// Active entry into a [`MutualSlot`], restoring the outer peer and slot pointer on drop.
pub struct Entered<'a, L: MutualLayer> {
    key: &'static LocalKey<MutualSlot>,
    layer: &'a mut L,
    saved: *mut (),
    outer_peer: PeerSlot<L::Peer>,
    _peer: PhantomData<&'a mut L::Peer>,
}

impl<L: MutualLayer> Entered<'_, L> {
    /// Whether the layer worked for this entry's peer immediately before entering.
    pub fn reentered(&self) -> bool {
        std::ptr::eq(self.outer_peer.ptr, self.layer.peer_slot_ref().ptr)
    }
}

impl<L: MutualLayer> Deref for Entered<'_, L> {
    type Target = L;
    fn deref(&self) -> &L {
        self.layer
    }
}

impl<L: MutualLayer> DerefMut for Entered<'_, L> {
    fn deref_mut(&mut self) -> &mut L {
        self.layer
    }
}

impl<L: MutualLayer> Drop for Entered<'_, L> {
    fn drop(&mut self) {
        *self.layer.peer_slot() = self.outer_peer;
        self.key.with(|s| s.layer.set(self.saved));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    trait Count {
        fn bump(&mut self) -> usize;
    }
    struct Counter<'a>(&'a mut usize);
    impl Count for Counter<'_> {
        fn bump(&mut self) -> usize {
            *self.0 += 1;
            *self.0
        }
    }
    struct Counts;
    impl Family for Counts {
        type Value<'a> = dyn Count + 'a;
    }

    #[test]
    fn a_lent_value_is_reached_once_at_a_time_and_innermost_first() {
        let slot = LentSlot::<Counts>::default();
        assert!(slot.with(|c| c.bump()).is_none());
        let (mut outer, mut inner) = (0, 10);
        slot.lend(&mut Counter(&mut outer), || {
            assert_eq!(slot.with(|c| c.bump()), Some(1));
            // A callback that reaches the slot again while the value is in use finds none.
            assert_eq!(slot.with(|c| { c.bump(); slot.with(|c| c.bump()) }), Some(None));
            slot.lend(&mut Counter(&mut inner), || assert_eq!(slot.with(|c| c.bump()), Some(11)));
            assert_eq!(slot.with(|c| c.bump()), Some(3));
        });
        assert!(slot.with(|c| c.bump()).is_none());
        assert_eq!((outer, inner), (3, 11));
    }
}
