//! `Std.BaseMutex`, `Std.BaseRecursiveMutex`, `Std.BaseSharedMutex` and `Std.Condvar` (`runtime/io.cpp`, over
//! `std::mutex` and friends in stock). Each is a reference cell whose value is its state: a mutex its holder, a
//! recursive one its holder and depth, a shared one its writer or its number of readers. A task that cannot take one
//! waits ([`super::block`]); a release wakes the tasks waiting on it.
#![forbid(unsafe_code)]
use super::{block, running, wake};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::prims::sys::cell;
use crate::typed::Erased;
use std::collections::VecDeque;

/// The fibers waiting on each mutex or condition variable, by its address.
#[derive(Default)]
pub(crate) struct Waits(rustc_hash::FxHashMap<usize, VecDeque<usize>>);

impl Waits {
    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }
}

fn state(m: Ref) -> usize {
    m.read_scalar_cell()
}
fn set_state(m: Ref, v: usize) {
    m.write_scalar_cell(v);
}
/// The running fiber as a holder: never 0, the state of a free mutex.
fn me<H: Host>(rt: &mut Rt<H>) -> usize {
    running(rt) + 1
}
/// Wait until something wakes the running task, as one of `m`'s waiters.
fn wait_on<H: Host>(rt: &mut Rt<H>, m: Ref) -> R<()> {
    let f = running(rt);
    let address = m.addr();
    rt.tasks.sync.0.entry(address).or_default().push_back(f);
    let result = block(rt);
    if let Some(waiters) = rt.tasks.sync.0.get_mut(&address) {
        waiters.retain(|&waiting| waiting != f);
        if waiters.is_empty() {
            rt.tasks.sync.0.remove(&address);
        }
    }
    result
}
/// Wake the first task waiting on `m`, or all of them.
fn wake_waiting<H: Host>(rt: &mut Rt<H>, m: Ref, all: bool) {
    let key = m.addr();
    let woken: Vec<usize> = match rt.tasks.sync.0.get_mut(&key) {
        Some(q) if all => q.drain(..).collect(),
        Some(q) => q.pop_front().into_iter().collect(),
        None => Vec::new(),
    };
    if rt.tasks.sync.0.get(&key).is_some_and(|q| q.is_empty()) {
        rt.tasks.sync.0.remove(&key);
    }
    for f in woken {
        wake(rt, f);
    }
}

crate::prim! {
    /// `Std.BaseMutex.new`, `Std.BaseRecursiveMutex.new`, `Std.BaseSharedMutex.new` and `Std.Condvar.new`: free.
    pub(crate) fn mutex_new(rt, _w: Erased) -> Obj {
        Ok(cell(rt, REF, Obj::scalar(0), Obj::scalar(0)))
    }
}
pub(crate) use mutex_new as condvar_new;

/// Take mutex `m`, waiting while another task holds it.
fn lock<H: Host>(rt: &mut Rt<H>, m: Ref) -> R<()> {
    loop {
        if state(m) == 0 {
            let me = me(rt);
            set_state(m, me);
            return Ok(());
        }
        wait_on(rt, m)?;
    }
}
fn unlock<H: Host>(rt: &mut Rt<H>, m: Ref) {
    set_state(m, 0);
    wake_waiting(rt, m, false);
}
crate::prim! {
    pub(crate) fn mutex_lock(rt, m: Ref, _w: Erased) -> Obj {
        lock(rt, m)?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn mutex_try_lock(rt, m: Ref, _w: Erased) -> bool {
        if state(m) != 0 {
            return Ok(false);
        }
        let me = me(rt);
        set_state(m, me);
        Ok(true)
    }
}
crate::prim! {
    pub(crate) fn mutex_unlock(rt, m: Ref, _w: Erased) -> Obj {
        unlock(rt, m);
        Ok(Obj::scalar(0))
    }
}

// A recursive mutex's state: its holder above bit 32, its depth below.
fn rec_holder(v: usize) -> usize {
    v >> 32
}
crate::prim! {
    pub(crate) fn recmutex_lock(rt, m: Ref, _w: Erased) -> Obj {
        let me = me(rt);
        loop {
            let v = state(m);
            if v == 0 || rec_holder(v) == me {
                set_state(m, (me << 32) | ((v & 0xffff_ffff) + 1));
                return Ok(Obj::scalar(0));
            }
            wait_on(rt, m)?;
        }
    }
}
crate::prim! {
    pub(crate) fn recmutex_try_lock(rt, m: Ref, _w: Erased) -> bool {
        let me = me(rt);
        let v = state(m);
        if v == 0 || rec_holder(v) == me {
            set_state(m, (me << 32) | ((v & 0xffff_ffff) + 1));
            return Ok(true);
        }
        Ok(false)
    }
}
crate::prim! {
    pub(crate) fn recmutex_unlock(rt, m: Ref, _w: Erased) -> Obj {
        let v = state(m);
        let depth = (v & 0xffff_ffff).saturating_sub(1);
        if depth == 0 {
            unlock(rt, m);
        } else {
            set_state(m, (v & !0xffff_ffff) | depth);
        }
        Ok(Obj::scalar(0))
    }
}

// A shared mutex's state: `WRITER` and its writer's fiber, or its number of readers.
const WRITER: usize = 1 << 40;
crate::prim! {
    pub(crate) fn shared_write(rt, m: Ref, _w: Erased) -> Obj {
        loop {
            if state(m) == 0 {
                let me = me(rt);
                set_state(m, WRITER | me);
                return Ok(Obj::scalar(0));
            }
            wait_on(rt, m)?;
        }
    }
}
crate::prim! {
    pub(crate) fn shared_try_write(rt, m: Ref, _w: Erased) -> bool {
        if state(m) != 0 {
            return Ok(false);
        }
        let me = me(rt);
        set_state(m, WRITER | me);
        Ok(true)
    }
}
crate::prim! {
    pub(crate) fn shared_unlock_write(rt, m: Ref, _w: Erased) -> Obj {
        set_state(m, 0);
        wake_waiting(rt, m, true);
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn shared_read(rt, m: Ref, _w: Erased) -> Obj {
        loop {
            let v = state(m);
            if v & WRITER == 0 {
                set_state(m, v + 1);
                return Ok(Obj::scalar(0));
            }
            wait_on(rt, m)?;
        }
    }
}
crate::prim! {
    pub(crate) fn shared_try_read(rt, m: Ref, _w: Erased) -> bool {
        let v = state(m);
        if v & WRITER != 0 {
            return Ok(false);
        }
        set_state(m, v + 1);
        Ok(true)
    }
}
crate::prim! {
    pub(crate) fn shared_unlock_read(rt, m: Ref, _w: Erased) -> Obj {
        let v = state(m).saturating_sub(1);
        set_state(m, v);
        if v == 0 {
            wake_waiting(rt, m, true);
        }
        Ok(Obj::scalar(0))
    }
}

crate::prim! {
    /// `Std.Condvar.wait (c m : @&)`: release `m`, wait for a notification of `c`, take `m` again.
    pub(crate) fn condvar_wait(rt, c: Ref, m: Ref, _w: Erased) -> Obj {
        unlock(rt, m);
        wait_on(rt, c)?;
        lock(rt, m)?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn condvar_notify_one(rt, c: Ref, _w: Erased) -> Obj {
        wake_waiting(rt, c, false);
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn condvar_notify_all(rt, c: Ref, _w: Erased) -> Obj {
        wake_waiting(rt, c, true);
        Ok(Obj::scalar(0))
    }
}
