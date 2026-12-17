//! libuv handles as Lean objects, and the runtime that the event loop's callbacks reach: the part of the libuv bridge
//! that is about Lean objects (libuv itself is [`leap_sys::uv`]).
// The audited layer: the rest of `uv` denies unsafe code.
#![allow(unsafe_code)]
use crate::containers::{External, ExternalKind};
use crate::interp::{Host, R, Rt, Trap};
use crate::obj::{Obj, Ref};
use leap_sys::uv::{UvHandle, uv_buf_t, uv_handle_t};
use std::cell::{Cell, RefCell};
use std::ffi::{c_int, c_void};

thread_local! {
    /// The runtime running the loop, while it runs, for the callbacks.
    static CURRENT: Cell<*mut c_void> = const { Cell::new(std::ptr::null_mut()) };
    /// The first failure of a callback in the loop's current run.
    static FAILURE: RefCell<Option<Trap>> = const { RefCell::new(None) };
}

/// Whether a callback of the thread's loop runs.
pub(crate) fn inside_run() -> bool {
    CURRENT.with(|c| !c.get().is_null())
}

/// Run the thread's loop once in `mode` (`UV_RUN_ONCE` or `UV_RUN_NOWAIT`) with `rt` as its callbacks' runtime: the first
/// failure of a callback.
pub(crate) fn run<H: Host>(rt: &mut Rt<H>, mode: c_int) -> Result<(), Trap> {
    let previous = CURRENT.with(|c| c.replace(rt as *mut Rt<H> as *mut c_void));
    // Its callbacks reach `rt` through `CURRENT` only while it runs.
    leap_sys::uv::run_loop(mode);
    CURRENT.with(|c| c.set(previous));
    FAILURE.with(|f| f.borrow_mut().take()).map_or(Ok(()), Err)
}

/// Run `f` with the runtime running the loop, from a callback; its failure ends the run.
pub(crate) fn in_callback<H: Host>(f: impl FnOnce(&mut Rt<H>) -> R<()>) {
    let rt = CURRENT.with(|c| c.get()) as *mut Rt<H>;
    assert!(!rt.is_null(), "a libuv callback outside the loop's run");
    // SAFETY: `run` set it to the runtime running the loop, which nothing else uses while the callback runs.
    if let Err(t) = f(unsafe { &mut *rt }) {
        FAILURE.with(|f| { f.borrow_mut().get_or_insert(t); });
    }
}

/// A libuv handle's state, owned by its Lean object (an external object of kind `KIND`), which closes its handle
/// when released. Its fields change through `Cell`s: Lean code and callbacks reach it through shared references.
pub(crate) trait UvState: Sized + 'static {
    const KIND: usize;
    /// The libuv handle, closed when the state is released.
    fn handle(&self) -> UvHandle;
    /// Whether the handle was already explicitly closed.
    fn is_closed(&self) -> bool { false }
}

/// A handle's state as its Lean object owns it: dropping it closes the libuv handle.
pub(crate) struct Uv<T: UvState>(T);
impl<T: UvState> Drop for Uv<T> {
    fn drop(&mut self) {
        if !self.0.is_closed() {
            self.0.handle().close();
        }
    }
}
impl<T: UvState> ExternalKind for Uv<T> {
    const KIND: usize = T::KIND;
}

/// A Lean object owning a `T` ([`UvState`]).
pub(crate) type Handle<T> = External<Uv<T>>;

/// A new handle object owning `state`, which its libuv handle names as its data.
pub(crate) fn new_handle<T: UvState>(state: T) -> Obj<Handle<T>> {
    let uv = state.handle();
    let obj = Obj::<Handle<T>>::new(Uv(state));
    // The handle's data slot names its object, which owns the handle.
    uv.set_data(obj.borrow().addr() as *mut c_void);
    obj
}

impl<'a, T: UvState> Ref<'a, Handle<T>> {
    /// The handle's state.
    pub(crate) fn state(self) -> &'a T {
        &self.get().0
    }
}

/// The Lean object of handle `h`, which libuv passes a callback of a `T`'s handle, borrowed while the loop keeps it
/// alive.
pub(crate) fn handle_ref<'a, T: UvState>(h: *mut uv_handle_t) -> Ref<'a, Handle<T>> {
    // SAFETY: `new_handle` set the handle's data to its object.
    unsafe { Ref::from_word(UvHandle::of_callback(h).data() as u64).cast() }
}

/// The buffers of an `Array ByteArray`, valid while it lives.
pub(crate) fn buffers(data: Ref<'_, crate::view::Array<crate::containers::ByteArray>>) -> Vec<uv_buf_t> {
    data.iter().map(|b| {
        let s = b.as_slice();
        uv_buf_t { base: s.as_ptr() as *mut _, len: s.len() }
    }).collect()
}

