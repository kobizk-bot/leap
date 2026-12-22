//! `Std.Internal.UV.Signal`: Lean's `runtime/uv/signal.cpp`. A signal handler resolves the promise `next` gives with
//! the signal's number, once or on every delivery when repeating.
#![forbid(unsafe_code)]
use leap_sys::uv::uv_handle_t;
use super::{Handle, UvHandle, UvState, handle_ref, in_callback, new_handle, ok_value, uv_fail};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::prims::io::unit;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use std::cell::Cell;

pub const K_SIGNAL: usize = 202;

#[derive(Clone, Copy, PartialEq)]
enum State {
    Initial,
    Running,
    Finished,
}

pub(crate) struct Signal {
    uv: UvHandle,
    signum: i32,
    lean_signum: i32,
    repeating: bool,
    /// Repeating signal delivered while no promise was pending.
    received: Cell<bool>,
    state: Cell<State>,
    /// The promise of the next delivery, if any.
    promise: Cell<Option<Obj<Promise>>>,
    /// The handler's own object while a promise is pending: the loop keeps it alive.
    running: Cell<Option<Obj<Handle<Signal>>>>,
}

impl UvState for Signal {
    const KIND: usize = K_SIGNAL;
    fn handle(&self) -> UvHandle { self.uv }
}

impl Signal {
    /// The pending promise, another reference to it.
    fn promise(&self) -> Option<Obj<Promise>> {
        let p = self.promise.take();
        let r = p.clone();
        self.promise.set(p);
        r
    }
    /// Whether the pending promise is resolved, or there is none.
    fn finished(&self) -> bool {
        self.promise().is_none_or(|p| p.borrow().is_resolved())
    }
}

extern "C" fn on_signal<H: Host>(h: *mut uv_handle_t, _signum: i32) {
    let obj = handle_ref::<Signal>(h);
    in_callback::<H>(|rt| {
        let s = obj.state();
        let signum = s.lean_signum;
        if s.repeating {
            if s.finished() {
                s.received.set(true);
            } else if let Some(p) = s.promise() {
                resolve(rt, p.borrow(), Obj::scalar(signum as usize))?;
            }
        } else {
            s.uv.signal_stop();
            s.state.set(State::Finished);
            let promise = match s.promise() {
                Some(p) => {
                    drop(s.running.take());
                    p
                }
                None => {
                    // Signal arrived after `cancel`: keep a resolved promise for the next `next`.
                    let p = new_promise(rt);
                    s.promise.set(Some(p.clone()));
                    p
                }
            };
            if !promise.borrow().is_resolved() {
                resolve(rt, promise.borrow(), Obj::scalar(signum as usize))?;
            }
        }
        Ok(())
    });
}

/// The platform's signal for Lean's `Signal` number `n` (Linux's numbering), `0` for one Lean does not name.
fn platform_signal(n: i32) -> i32 {
    match n {
        1 => libc::SIGHUP,
        2 => libc::SIGINT,
        3 => libc::SIGQUIT,
        5 => libc::SIGTRAP,
        6 => libc::SIGABRT,
        10 => libc::SIGUSR1,
        12 => libc::SIGUSR2,
        14 => libc::SIGALRM,
        15 => libc::SIGTERM,
        17 => libc::SIGCHLD,
        18 => libc::SIGCONT,
        20 => libc::SIGTSTP,
        21 => libc::SIGTTIN,
        22 => libc::SIGTTOU,
        23 => libc::SIGURG,
        24 => libc::SIGXCPU,
        25 => libc::SIGXFSZ,
        26 => libc::SIGVTALRM,
        27 => libc::SIGPROF,
        28 => libc::SIGWINCH,
        29 => libc::SIGIO,
        31 => libc::SIGSYS,
        _ => 0,
    }
}

crate::prim! {
    /// `Signal.mk (signum : Int32) (repeating : Bool)`.
    pub(crate) fn signal_mk(rt, signum: u32, repeating: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let uv = match UvHandle::signal() {
            Ok(uv) => uv,
            Err(r) => return uv_fail(r),
        };
        let lean_signum = signum as i32;
        let s = Signal { uv, signum: platform_signal(lean_signum), lean_signum, repeating: repeating != 0,
            received: Cell::new(false), state: Cell::new(State::Initial), promise: Cell::new(None), running: Cell::new(None) };
        ok_value(new_handle(s))
    }
}

/// Start handler `obj`, with a new promise for its first delivery.
fn start<H: Host>(rt: &mut Rt<H>, obj: Ref<'_, Handle<Signal>>) -> R<Obj> {
    let s = obj.state();
    let promise = new_promise(rt);
    s.promise.set(Some(promise.clone()));
    s.state.set(State::Running);
    s.running.set(Some(obj.to_owned()));
    let r = s.uv.signal_start(on_signal::<H>, s.signum, !s.repeating);
    if r != 0 {
        s.state.set(State::Initial);
        drop(s.promise.take());
        drop(s.running.take());
        return uv_fail(r);
    }
    ok_value(promise)
}

crate::prim! {
    /// `Signal.next (signal : @&)`: the promise of the next delivery, starting the handler the first time.
    pub(crate) fn signal_next(rt, obj: Ref<Handle<Signal>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = obj.state();
        let promise = match (s.repeating, s.state.get()) {
            (_, State::Initial) => return start(rt, obj),
            (true, State::Running) => {
                if s.finished() {
                    if s.promise.take().is_none() {
                        s.running.set(Some(obj.to_owned()));
                    }
                    let p = new_promise(rt);
                    if s.received.replace(false) {
                        resolve(rt, p.borrow(), Obj::scalar(s.lean_signum as usize))?;
                    }
                    s.promise.set(Some(p));
                }
                s.promise().expect("a running handler's promise")
            }
            (false, State::Running) if s.promise().is_none() => {
                // Still listening after `cancel`, which released the loop's reference.
                s.running.set(Some(obj.to_owned()));
                let p = new_promise(rt);
                s.promise.set(Some(p.clone()));
                p
            }
            _ => match s.promise() {
                Some(p) => p,
                None => new_promise(rt),
            },
        };
        ok_value(promise)
    }
}
crate::prim! {
    /// `Signal.stop (signal : @&)`.
    pub(crate) fn signal_stop(rt, obj: Ref<Handle<Signal>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = obj.state();
        if s.state.get() != State::Running {
            return unit();
        }
        let r = s.uv.signal_stop();
        let promise = s.promise.take();
        s.state.set(State::Finished);
        let running = s.running.take();
        drop((promise, running));
        crate::tasks::flush_dropped_promises(rt)?;
        if r != 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    /// `Signal.cancel (signal : @&)`: drops the pending promise while keeping the signal handler listening.
    pub(crate) fn signal_cancel(rt, obj: Ref<Handle<Signal>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = obj.state();
        if s.state.get() == State::Running && s.promise().is_some() {
            let promise = s.promise.take();
            let running = s.running.take();
            drop((promise, running));
            crate::tasks::flush_dropped_promises(rt)?;
        }
        unit()
    }
}
