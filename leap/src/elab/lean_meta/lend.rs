//! Who holds the meta layer and the native elaborator, which call each other: native code runs Lean code on the
//! layer's runtime, and the runtime's primitives call the native elaborator back. Built on [`leap_sys::lent::MutualSlot`],
//! so that no two live mutable references to either exist and every access is derived from the reference whose holder
//! is waiting on it.
use super::{Meta, MetaHost};
use crate::core::Core;
use crate::elab::Elab;
use bytemuck::TransparentWrapper;
use lean_rt::interp::Rt;
use leap_sys::lent::{self, MutualLayer, MutualSlot};

thread_local! {
    /// The thread's meta layer and active realization fork scopes.
    static SLOT: MutualSlot = const { MutualSlot::new() };
}

impl<C: Core> MutualLayer for Meta<C> {
    type Peer = Elab<C>;
    fn peer_slot(&mut self) -> &mut lent::PeerSlot<Elab<C>> {
        &mut self.rt.host.elab.0
    }
    fn peer_slot_ref(&self) -> &lent::PeerSlot<Elab<C>> {
        &self.rt.host.elab.0
    }
}

/// Owns a worker thread's preinitialized meta layer until its elaborator has been dropped.
pub(in crate::elab) struct WorkerRuntimeLifetime {
    _installed: lent::Installed<Meta<crate::meta::Meta>>,
}

pub(super) fn install_worker_runtime(layer: Box<Meta<crate::meta::Meta>>) -> WorkerRuntimeLifetime {
    WorkerRuntimeLifetime { _installed: MutualSlot::install(&SLOT, layer) }
}

/// The native elaborator the runtime's primitives call back, published by the entry that runs them (`Meta::enter`).
pub(super) struct ElabSlot<C: Core>(lent::PeerSlot<Elab<C>>);

impl<C: Core> Clone for ElabSlot<C> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<C: Core> Copy for ElabSlot<C> {}

impl<C: Core> ElabSlot<C> {
    pub(super) fn empty() -> Self {
        ElabSlot(lent::PeerSlot::empty())
    }
}

/// What a fiber holds of the layer and the elaborator, exchanged at each switch ([`Hold::exchange`]).
pub(super) struct Hold<C: Core>(lent::Hold<Elab<C>>);

impl<C: Core> Hold<C> {
    /// What the running fiber holds, for a fiber it starts.
    pub(super) fn running(host: &MetaHost<C>) -> Self {
        Hold(SLOT.with(|s| s.hold(&host.elab.0)))
    }

    /// Give the running fiber what this holds, the next fiber's, and keep what the running fiber held.
    pub(super) fn exchange(&mut self, host: &mut MetaHost<C>) {
        SLOT.with(|s| s.exchange_hold(&mut self.0, &mut host.elab.0));
    }
}

/// The meta layer, entered by native code (`Meta::enter`): the runtime, with the elaborator it borrows published to
/// the runtime's primitives. Dropping it gives both back to their outer holders.
pub(super) struct Entered<'a, C: Core>(lent::Entered<'a, Meta<C>>);

impl<C: Core> Meta<C> {
    /// The thread's meta layer, loaded on first use, working for `e` until the entry is dropped; None when the layer
    /// is off.
    pub(super) fn enter(e: &mut Elab<C>) -> Option<Entered<'_, C>> {
        MutualSlot::enter(&SLOT, Some(e), Self::load).map(Entered)
    }

    /// The thread's meta layer, loaded on first use, working for no elaborator: its primitives cannot call one back.
    pub(super) fn enter_alone<'a>() -> Option<Entered<'a, C>> {
        MutualSlot::enter(&SLOT, None, Self::load).map(Entered)
    }

    /// Whether the meta layer is loaded (`enter` loads it).
    pub(super) fn loaded() -> bool {
        SLOT.with(MutualSlot::loaded)
    }

    /// The layer whose runtime `rt` is (a primitive's runtime is the layer's).
    pub(super) fn of(rt: &mut Rt<MetaHost<C>>) -> &mut Meta<C> {
        Meta::wrap_mut(rt)
    }
}

impl<C: Core> Entered<'_, C> {
    /// Whether the runtime worked for this entry's elaborator before it: native code a Lean callback of the
    /// elaborator runs entered the layer.
    pub(super) fn reentered(&self) -> bool {
        self.0.reentered()
    }
}

impl<C: Core> std::ops::Deref for Entered<'_, C> {
    type Target = Meta<C>;
    fn deref(&self) -> &Meta<C> {
        &self.0
    }
}

impl<C: Core> std::ops::DerefMut for Entered<'_, C> {
    fn deref_mut(&mut self) -> &mut Meta<C> {
        &mut self.0
    }
}

/// The runtime's way to the native elaborator and to native code that may enter the layer.
pub(super) trait Lend<C: Core> {
    /// Lend the runtime to the native code the caller runs next, until it uses the runtime again: native code that
    /// enters the layer meanwhile gets this runtime.
    fn lend(&mut self);
    /// The elaborator the runtime works for, with the runtime lent to the native code it runs (`lend`).
    fn elab(&mut self) -> &mut Elab<C>;
    /// Run `f` with the runtime temporarily working for a forked realization elaborator `e`, restoring the outer
    /// elaborator on return or unwind.
    fn with_replaced_elab<R>(&mut self, e: &mut Elab<C>, f: impl FnOnce(&mut Self) -> R) -> R;
    /// Run `f` with the runtime of a test-loaded layer working for `e`, restoring the previous elaborator on return or
    /// unwind.
    #[cfg(test)]
    fn with_test_elab<R>(&mut self, e: &mut Elab<C>, f: impl FnOnce(&mut Self) -> R) -> R;
}

impl<C: Core> Lend<C> for Rt<MetaHost<C>> {
    fn lend(&mut self) {
        SLOT.with(|s| s.lend(Meta::wrap_mut(self)));
    }

    fn elab(&mut self) -> &mut Elab<C> {
        SLOT.with(|s| s.lend_peer(Meta::wrap_mut(self)))
    }

    fn with_replaced_elab<R>(&mut self, e: &mut Elab<C>, f: impl FnOnce(&mut Self) -> R) -> R {
        SLOT.with(|s| s.with_forked_peer(Meta::wrap_mut(self), e, |m| f(&mut m.rt)))
    }

    #[cfg(test)]
    fn with_test_elab<R>(&mut self, e: &mut Elab<C>, f: impl FnOnce(&mut Self) -> R) -> R {
        lent::with_peer(Meta::wrap_mut(self), e, |m| f(&mut m.rt))
    }
}

impl<C: Core> MetaHost<C> {
    /// The elaborator the runtime works for, reached from the host alone: the runtime stays held, so native code it
    /// runs cannot enter the layer.
    pub fn elab_held(&mut self) -> &mut Elab<C> {
        SLOT.with(|s| s.peer_held(&mut self.elab.0))
    }

    /// The elaborator the runtime works for, read through a shared borrow of the host: nothing can run Lean code or
    /// enter the layer meanwhile.
    pub(super) fn elab_ref(&self) -> &Elab<C> {
        self.elab.0.get_ref()
    }

    /// `elab_ref` with the synchronized contexts, which the elaborator does not hold.
    pub(super) fn elab_and_sync(&mut self) -> (&Elab<C>, &mut super::state::Sync<C>) {
        (self.elab.0.get_ref(), &mut self.sync)
    }

    /// Whether the runtime works for an elaborator (not during the runtime's initializers).
    pub(super) fn has_elab(&self) -> bool {
        self.elab.0.is_present()
    }
}
