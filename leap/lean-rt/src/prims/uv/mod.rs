//! Lean's `runtime/uv`: the timers, signals, name resolution, TCP and UDP sockets and system queries of
//! `Std.Internal.UV` and `Std.Net`, over libuv 1.48 as stock links it.
//!
//! Each runtime thread has an event loop of its own, and one task runs at a time on a thread, so the loop needs no lock
//! and no thread of its own: it runs while a task waits on a promise ([`run_once`]), and its callbacks resolve the
//! promises of the operations they complete. A handle's Lean
//! object is an external object owning the handle's state; the loop keeps it alive (a reference) while the handle is
//! active, as stock's does.
#![deny(unsafe_code)]
pub mod addr;
pub mod dns;
mod handles;
use leap_sys::uv as ffi;
pub mod signal;
pub mod system;
pub mod tcp;
pub mod timer;
pub mod udp;

use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::tasks::Promise;
pub(crate) use handles::{Handle, UvState, handle_ref, in_callback, inside_run, new_handle};
pub(crate) use leap_sys::uv::UvHandle;
pub use leap_sys::uv::{used, uv_loop};

/// Dispatch pending completions, or run the event loop once if it can make progress.
pub fn run_once<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    if inside_run() {
        // libuv's loop does not run inside its own callbacks.
        return crate::interp::trap("a task blocked inside an event callback");
    }
    if crate::tasks::run_event_completions(rt)? {
        return Ok(true);
    }
    if !ffi::loop_alive() {
        return Ok(false);
    }
    handles::run(rt, ffi::UV_RUN_ONCE)?;
    crate::tasks::run_event_completions(rt)?;
    Ok(true)
}

/// Dispatch ready I/O callbacks without sleeping while another runtime may complete a task.
pub(crate) fn poll_nowait<H: Host>(rt: &mut Rt<H>) -> R<()> {
    if inside_run() {
        return crate::interp::trap("a task blocked inside an event callback");
    }
    crate::tasks::run_event_completions(rt)?;
    if ffi::loop_alive() {
        handles::run(rt, ffi::UV_RUN_NOWAIT)?;
        crate::tasks::run_event_completions(rt)?;
    }
    Ok(())
}

/// `EST.Out.ok v`.
pub(crate) fn ok_value<T>(v: Obj<T>) -> R<Obj> {
    Ok(Obj::<crate::view::IoResult<T>>::ok(v).erase_any())
}
/// `Except.ok v`.
pub(crate) fn except_ok(v: Obj) -> Obj {
    Obj::ctor(1, [v], 0)
}
/// `Except.error e`.
pub(crate) fn except_error(e: Obj) -> Obj {
    Obj::ctor(0, [e], 0)
}
/// `IO.Error` of libuv error `code`.
pub(crate) fn uv_error(code: i32) -> Obj {
    super::io::uv_error(code, -code, None)
}
/// `EST.Out.error` of libuv error `code`.
pub(crate) fn uv_fail(code: i32) -> R<crate::obj::Obj> {
    super::io::fail(uv_error(code))
}
/// `0` as success (`Unit`), otherwise the error of libuv error `code`.
pub(crate) fn uv_status(code: i32) -> R<crate::obj::Obj> {
    if code == 0 { super::io::unit() } else { uv_fail(code) }
}
/// `lean_promise_resolve_with_code`: resolve `promise` with `Except.ok ()` for status `0`, else with the error.
pub(crate) fn resolve_with_code<H: Host>(rt: &mut Rt<H>, promise: Ref<'_, Promise>, status: i32) -> R<()> {
    let v = if status == 0 { except_ok(Obj::scalar(0)) } else { except_error(uv_error(status)) };
    crate::tasks::resolve(rt, promise, v)
}

/// `Some(err)` when `size` is zero or 4 GiB or larger: libuv's `uv_buf_t.len` takes a `u32` on Windows and Lean 4.37
/// rejects `0` and `>= 2^32` uniformly with `invalidArgument`.
pub(crate) fn recv_size_error(size: u64) -> Option<R<crate::obj::Obj>> {
    if size == 0 {
        Some(super::io::invalid_argument("receive buffer size must be positive"))
    } else if size > u32::MAX as u64 {
        Some(super::io::invalid_argument("receive buffer size must be less than 4 GiB"))
    } else {
        None
    }
}

/// `Some(err)` when any send buffer is 4 GiB or larger.
pub(crate) fn send_buf_size_error(data: crate::obj::Ref<'_, crate::view::Array<crate::containers::ByteArray>>) -> Option<R<crate::obj::Obj>> {
    data.iter().any(|b| b.as_slice().len() > u32::MAX as usize)
        .then(|| super::io::invalid_argument("send buffer size must be less than 4 GiB"))
}

crate::prim! {
    /// `Std.Internal.UV.Loop.configure (options : @&) : IO Unit`: { accumulateIdleTime, blockSigProfSignal : Bool }.
    pub(crate) fn loop_configure(rt, options: crate::obj::Ref, _w: crate::typed::Erased) -> crate::obj::Obj {
        rt.check_reader_side_effect()?;
        uv_status(ffi::loop_configure(options.scalar_field::<u8>(0, 0) != 0, options.scalar_field::<u8>(0, 1) != 0))
    }
}
crate::prim! {
    /// `Std.Internal.UV.Loop.alive`.
    pub(crate) fn loop_alive(rt, _w: crate::typed::Erased) -> bool {
        if !inside_run() {
            poll_nowait(rt)?;
        }
        Ok(ffi::loop_alive())
    }
}

#[cfg(all(test, not(miri)))]
mod tests {
    use super::*;
    use crate::interp::{Host, R, Rt};
    use crate::obj::{Obj, Ref};
    use crate::typed::{Plain, Typed};

    struct NoHost;
    impl Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    fn call(rt: &mut Rt<NoHost>, p: Typed<NoHost>, args: &[u64]) -> Obj {
        let w = (p.imp)(rt, args).unwrap_or_else(|e| panic!("prim trapped: {e:?}"));
        <Obj as Plain>::decode(w).expect("object result")
    }

    fn ref_word(o: &Obj) -> u64 { o.borrow().addr() as u64 }
    fn is_ok(o: Ref<'_>) -> bool { !o.is_scalar() && o.tag() == 0 }
    fn is_err(o: Ref<'_>) -> bool { !o.is_scalar() && o.tag() == 1 }

    #[test]
    fn uv_436_contracts() {
        let mut rt = Rt::new(NoHost);

        // `Loop.configure` returns `IO Unit` (`EST.Out.ok ()`: tag 0 heap ctor, not scalar 0).
        let opts = Obj::ctor(0, [], 2);
        let res = call(&mut rt, loop_configure(), &[ref_word(&opts), 1]);
        assert!(is_ok(res.borrow()), "Loop.configure must return EST.Out.ok");
        assert_eq!(res.borrow().field(0).unbox(), 0);

        // `System.osSetPriority` out-of-range i64 returns `EST.Out.error` (tag 1).
        let res = call(&mut rt, system::os_setpriority(), &[0, (i32::MAX as i64 + 1) as u64, 1]);
        assert!(is_err(res.borrow()), "out-of-range priority must error");

        // `System.random` > 0x7FFF_FFFF returns `EST.Out.error` (UV_E2BIG) without allocating.
        let res = call(&mut rt, system::random(), &[0x8000_0000, 1]);
        assert!(is_err(res.borrow()), "oversized random request must error");

        // `TCP.Socket.recv?` with size 0 returns `EST.Out.error` (invalidArgument), and `waitAcceptable` before
        // `listen` returns `EST.Out.error` (invalidArgument).
        let sock_res = call(&mut rt, tcp::tcp_new(), &[1]);
        assert!(is_ok(sock_res.borrow()));
        let sock = sock_res.borrow().field(0).to_owned();
        let recv0 = call(&mut rt, tcp::tcp_recv(), &[ref_word(&sock), 0, 1]);
        assert!(is_err(recv0.borrow()), "tcp_recv(0) must error");
        let wait_acc = call(&mut rt, tcp::tcp_wait_acceptable(), &[ref_word(&sock), 1]);
        assert!(is_err(wait_acc.borrow()), "waitAcceptable on non-listening socket must error");

        // `UDP.Socket.recv` with size 0 returns `EST.Out.error` (invalidArgument).
        let udp_res = call(&mut rt, udp::udp_new(), &[1]);
        assert!(is_ok(udp_res.borrow()));
        let usock = udp_res.borrow().field(0).to_owned();
        let urecv0 = call(&mut rt, udp::udp_recv(), &[ref_word(&usock), 0, 1]);
        assert!(is_err(urecv0.borrow()), "udp_recv(0) must error");

        // `Timer.mk` with timeout 0 & repeating=true starts, cancels, and stops cleanly without leaking.
        let t_res = call(&mut rt, timer::timer_mk(), &[0, 1, 1]);
        assert!(is_ok(t_res.borrow()));
        let t = t_res.borrow().field(0).to_owned();
        let p_res = call(&mut rt, timer::timer_next(), &[ref_word(&t), 1]);
        assert!(is_ok(p_res.borrow()));
        let _ = call(&mut rt, timer::timer_cancel(), &[ref_word(&t), 1]);
        let _ = call(&mut rt, timer::timer_stop(), &[ref_word(&t), 1]);
        drop((p_res, t, t_res, urecv0, usock, udp_res, wait_acc, recv0, sock, sock_res, opts, res));
        while run_once(&mut rt).unwrap() {}
    }
}
