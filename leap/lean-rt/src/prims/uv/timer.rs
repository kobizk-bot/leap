//! `Std.Internal.UV.Timer`: Lean's `runtime/uv/timer.cpp`. A timer fires once, or every period when repeating; `next`
//! gives the promise its next firing resolves.
#![forbid(unsafe_code)]
use leap_sys::uv::uv_handle_t;
use super::{Handle, UvHandle, UvState, handle_ref, in_callback, new_handle, ok_value, uv_fail};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::prims::io::unit;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use std::cell::Cell;

pub const K_TIMER: usize = 201;

#[derive(Clone, Copy, PartialEq)]
enum State {
    Initial,
    Running,
    Finished,
}

pub(crate) struct Timer {
    uv: UvHandle,
    timeout: u64,
    repeating: bool,
    state: Cell<State>,
    /// The promise of the next firing, if any.
    promise: Cell<Option<Obj<Promise>>>,
    /// The timer's own object while it runs: the loop keeps it alive.
    running: Cell<Option<Obj<Handle<Timer>>>>,
}

impl UvState for Timer {
    const KIND: usize = K_TIMER;
    fn handle(&self) -> UvHandle { self.uv }
}

impl Timer {
    /// The pending promise, borrowed for `f`.
    fn with_promise<T>(&self, f: impl FnOnce(Option<Ref<'_, Promise>>) -> T) -> T {
        let p = self.promise.take();
        let r = f(p.as_ref().map(Obj::borrow));
        self.promise.set(p);
        r
    }
    /// The pending promise, another reference to it.
    fn promise(&self) -> Option<Obj<Promise>> {
        self.with_promise(|p| p.map(Ref::to_owned))
    }
}

extern "C" fn on_timer<H: Host>(h: *mut uv_handle_t) {
    let obj = handle_ref::<Timer>(h);
    in_callback::<H>(|rt| {
        let t = obj.state();
        if t.repeating {
            if let Some(p) = t.promise.take() {
                let _running = t.running.take();
                if !p.borrow().is_resolved() {
                    resolve(rt, p.borrow(), Obj::scalar(0))?;
                }
            }
        } else {
            t.uv.timer_stop();
            t.state.set(State::Finished);
            let promise = t.promise();
            // The loop no longer keeps the timer alive.
            let _running = t.running.take();
            if let Some(p) = &promise && !p.borrow().is_resolved() {
                resolve(rt, p.borrow(), Obj::scalar(0))?;
            }
        }
        Ok(())
    });
}

crate::prim! {
    /// `Timer.mk (timeout : UInt64) (repeating : Bool)`.
    pub(crate) fn timer_mk(rt, timeout: u64, repeating: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let uv = match UvHandle::timer() {
            Ok(uv) => uv,
            Err(r) => return uv_fail(r),
        };
        let repeating = repeating != 0;
        // libuv treats a repeat period of 0 as a one-shot timer.
        let timeout = if repeating && timeout == 0 { 1 } else { timeout };
        let t = Timer { uv, timeout, repeating, state: Cell::new(State::Initial), promise: Cell::new(None), running: Cell::new(None) };
        ok_value(new_handle(t))
    }
}

/// Start timer `obj`, with a new promise for its first firing.
fn start<H: Host>(rt: &mut Rt<H>, obj: Ref<'_, Handle<Timer>>) -> R<Obj> {
    let t = obj.state();
    let promise = new_promise(rt);
    t.promise.set(Some(promise.clone()));
    t.state.set(State::Running);
    // The loop keeps the timer alive while it runs.
    t.running.set(Some(obj.to_owned()));
    let (timeout, repeat) = if t.repeating { (0, t.timeout) } else { (t.timeout, 0) };
    let r = t.uv.timer_start(on_timer::<H>, timeout, repeat);
    if r != 0 {
        t.state.set(State::Initial);
        drop(t.promise.take());
        drop(t.running.take());
        return uv_fail(r);
    }
    ok_value(promise)
}

crate::prim! {
    /// `Timer.next (timer : @&)`: the promise of the timer's next firing, starting it the first time.
    pub(crate) fn timer_next(rt, obj: Ref<Handle<Timer>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let t = obj.state();
        let promise = match (t.repeating, t.state.get()) {
            (_, State::Initial) => return start(rt, obj),
            (true, State::Running) => {
                if t.with_promise(|p| p.is_none_or(|p| p.is_resolved())) {
                    if t.promise.take().is_none() {
                        t.running.set(Some(obj.to_owned()));
                    }
                    t.promise.set(Some(new_promise(rt)));
                }
                t.promise().expect("a running timer's promise")
            }
            _ => match t.promise() {
                Some(p) => p,
                None => new_promise(rt),
            },
        };
        ok_value(promise)
    }
}
crate::prim! {
    /// `Timer.reset (timer : @&)`: a running timer starts its period over.
    pub(crate) fn timer_reset(rt, obj: Ref<Handle<Timer>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let t = obj.state();
        if t.state.get() != State::Running {
            return unit();
        }
        t.uv.timer_stop();
        let r = t.uv.timer_start(on_timer::<H>, t.timeout, if t.repeating { t.timeout } else { 0 });
        if r != 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    /// `Timer.stop (timer : @&)`: the timer stops, its promise dropped.
    pub(crate) fn timer_stop(rt, obj: Ref<Handle<Timer>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let t = obj.state();
        if t.state.get() == State::Running {
            t.uv.timer_stop();
            let promise = t.promise.take();
            t.state.set(State::Finished);
            let running = t.running.take();
            drop((promise, running));
            crate::tasks::flush_dropped_promises(rt)?;
        }
        unit()
    }
}
crate::prim! {
    /// `Timer.cancel (timer : @&)`: the pending promise is dropped; a one-shot timer stops and can start again.
    pub(crate) fn timer_cancel(rt, obj: Ref<Handle<Timer>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let t = obj.state();
        if t.state.get() == State::Running && t.with_promise(|p| p.is_some()) {
            let promise = t.promise.take();
            let running = t.running.take();
            if !t.repeating {
                t.uv.timer_stop();
                t.state.set(State::Initial);
            }
            drop((promise, running));
            crate::tasks::flush_dropped_promises(rt)?;
        }
        unit()
    }
}
