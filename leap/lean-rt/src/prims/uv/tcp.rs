//! `Std.Internal.UV.TCP.Socket`: Lean's `runtime/uv/tcp.cpp`. Each operation in progress (a connection, a send, a
//! receive, an accept, a shutdown) holds a reference to the socket and resolves the promise it returned.
#![forbid(unsafe_code)]
use super::addr::{of_sockaddr, to_sockaddr};
use super::handles::buffers;
use leap_sys::uv::{Req, SockAddr, UV_CONNECT, UV_EAGAIN, UV_ECANCELED, UV_ENOBUFS, UV_EOF, UV_SHUTDOWN, UV_WRITE, Writes, set_buf, uv_buf_t, uv_handle_t,
    uv_req_t, uv_stream_t};
use super::{Handle, UvHandle, UvState, except_error, except_ok, handle_ref, in_callback, new_handle, ok_value, recv_size_error, resolve_with_code, send_buf_size_error, uv_error, uv_fail,
    uv_status};
use crate::containers::ByteArray;
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::{fail, invalid_argument, unit};
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use crate::view::{Array, Opt};
use std::cell::Cell;

pub const K_TCP: usize = 203;

/// A socket object.
pub(crate) type SocketObj = Obj<Handle<Socket>>;

pub(crate) struct Socket {
    uv: UvHandle,
    /// The promises of the accept, receive and shutdown in progress, if any.
    accept: Cell<Option<Obj<Promise>>>,
    read: Cell<Option<Obj<Promise>>>,
    shutdown: Cell<Option<Obj<Promise>>>,
    /// The buffer of the receive in progress, if any.
    bytes: Cell<Option<Vec<u8>>>,
    /// The socket an accept in progress accepts into, if any.
    client: Cell<Option<SocketObj>>,
    /// The socket itself while a receive or an accept is in progress: the loop keeps it alive.
    reading: Cell<Option<SocketObj>>,
    accepting: Cell<Option<SocketObj>>,
    shutdown_requested: Cell<bool>,
    listening: Cell<bool>,
    closed: Cell<bool>,
    pending_connections: Cell<usize>,
}

impl UvState for Socket {
    const KIND: usize = K_TCP;
    fn handle(&self) -> UvHandle { self.uv }
    fn is_closed(&self) -> bool { self.closed.get() }
}

/// Whether `cell` holds a value.
fn is_set<T>(cell: &Cell<Option<T>>) -> bool {
    let v = cell.take();
    let set = v.is_some();
    cell.set(v);
    set
}

/// A new socket object, or the libuv error.
fn new_socket() -> Result<SocketObj, i32> {
    let uv = UvHandle::tcp()?;
    Ok(new_handle(Socket { uv, accept: Cell::new(None), read: Cell::new(None), shutdown: Cell::new(None), bytes: Cell::new(None),
        client: Cell::new(None), reading: Cell::new(None), accepting: Cell::new(None), shutdown_requested: Cell::new(false),
        listening: Cell::new(false), closed: Cell::new(false), pending_connections: Cell::new(0) }))
}

fn closed_err() -> R<Obj> {
    uv_fail(-libc::EBADF)
}

/// `IO.Error.otherError code details`.
fn other_error(code: i32, details: &str) -> Obj {
    let mut e = Obj::ctor(1, [Obj::string(details)], 4);
    e.set_scalar_field(1, 0, code as u32);
    e
}

crate::prim! {
    /// `Socket.new`.
    pub(crate) fn tcp_new(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match new_socket() {
            Ok(o) => ok_value(o),
            Err(r) => uv_fail(r),
        }
    }
}

/// A request's promise and the socket it holds.
struct Pending {
    promise: Obj<Promise>,
    _socket: SocketObj,
}
extern "C" fn on_connect<H: Host>(req: *mut uv_req_t, status: i32) {
    let p = Req::<Pending>::finish(req);
    in_callback::<H>(|rt| resolve_with_code(rt, p.promise.borrow(), status));
}
crate::prim! {
    /// `Socket.connect (socket addr : @&)`: the promise of the connection.
    pub(crate) fn tcp_connect(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        let sa = to_sockaddr(addr);
        let promise = new_promise(rt);
        let req = Req::new(UV_CONNECT, Pending { promise: promise.clone(), _socket: sock.to_owned() });
        let r = req.tcp_connect(s.uv, &sa, on_connect::<H>);
        if r < 0 {
            return uv_fail(r);
        }
        ok_value(promise)
    }
}

/// A send's promise, data, socket and buffers.
struct Send {
    promise: Obj<Promise>,
    _data: Obj<Array<ByteArray>>,
    _socket: SocketObj,
    bufs: Vec<uv_buf_t>,
}
impl Writes for Send {
    fn bufs(&self) -> &[uv_buf_t] { &self.bufs }
}
extern "C" fn on_send<H: Host>(req: *mut uv_req_t, status: i32) {
    let d = Req::<Send>::finish(req);
    in_callback::<H>(|rt| resolve_with_code(rt, d.promise.borrow(), status));
}
crate::prim! {
    /// `Socket.send (socket : @&) (data : Array ByteArray)`: the promise of the write.
    pub(crate) fn tcp_send(rt, sock: Ref<Handle<Socket>>, data: Obj<Array<Any>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let data = data.downcast_elements::<ByteArray>().map_err(crate::interp::Trap)?;
        if let Some(err) = send_buf_size_error(data.borrow()) {
            return err;
        }
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        let promise = new_promise(rt);
        if data.borrow().is_empty() {
            resolve_with_code(rt, promise.borrow(), 0)?;
            return ok_value(promise);
        }
        let bufs = buffers(data.borrow());
        let req = Req::new(UV_WRITE, Send { promise: promise.clone(), _data: data, _socket: sock.to_owned(), bufs });
        let r = req.write(s.uv, on_send::<H>);
        if r < 0 {
            return uv_fail(r);
        }
        ok_value(promise)
    }
}

extern "C" fn alloc_recv(h: *mut uv_handle_t, _suggested: usize, buf: *mut uv_buf_t) {
    let s = handle_ref::<Socket>(h).state();
    let mut bytes = s.bytes.take().expect("a receive's buffer");
    // The vector's memory stays where it is while the socket holds it.
    set_buf(buf, &mut bytes);
    s.bytes.set(Some(bytes));
}
extern "C" fn on_recv<H: Host>(stream: *mut uv_stream_t, nread: isize, _buf: *const uv_buf_t) {
    if nread == 0 {
        return;
    }
    UvHandle::of_callback(stream).read_stop();
    let s = handle_ref::<Socket>(stream).state();
    let (promise, bytes, keep) = (s.read.take(), s.bytes.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let v = if nread >= 0 {
            let mut bytes = bytes.expect("a receive's buffer");
            // libuv filled the first `nread` bytes of the buffer it was given.
            bytes.truncate(nread as usize);
            except_ok(Obj::<Opt<ByteArray>>::some(Obj::of_slice(&bytes)).erase())
        } else if nread as i32 == UV_EOF {
            except_ok(Obj::<Opt<ByteArray>>::none().erase())
        } else {
            except_error(uv_error(nread as i32))
        };
        resolve(rt, promise.expect("a receive's promise").borrow(), v)
    });
    drop(keep);
}
/// The error of a receive while another is in progress.
fn already() -> R<Obj> {
    uv_fail(-libc::EALREADY)
}
crate::prim! {
    /// `Socket.recv? (socket : @&) (size : UInt64)`: the promise of at most `size` bytes, `none` at the end.
    pub(crate) fn tcp_recv(rt, sock: Ref<Handle<Socket>>, size: u64, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        if is_set(&s.read) {
            return already();
        }
        if let Some(err) = recv_size_error(size) {
            return err;
        }
        let promise = new_promise(rt);
        s.bytes.set(Some(vec![0; size as usize]));
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        // The callbacks find their buffer and promise in the socket.
        let r = s.uv.read_start(alloc_recv, on_recv::<H>);
        if r < 0 {
            drop((s.bytes.take(), s.read.take(), s.reading.take()));
            return uv_fail(r);
        }
        ok_value(promise)
    }
}

extern "C" fn alloc_none(_h: *mut uv_handle_t, _suggested: usize, buf: *mut uv_buf_t) {
    set_buf(buf, &mut []);
}
extern "C" fn on_readable<H: Host>(stream: *mut uv_stream_t, nread: isize, _buf: *const uv_buf_t) {
    if nread == 0 {
        return;
    }
    UvHandle::of_callback(stream).read_stop();
    let s = handle_ref::<Socket>(stream).state();
    let (promise, keep) = (s.read.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let n = nread as i32;
        let v = if n == UV_EOF {
            except_ok(Obj::scalar(0))
        } else if n < 0 && n != UV_ENOBUFS {
            except_error(uv_error(n))
        } else {
            except_ok(Obj::scalar(1))
        };
        resolve(rt, promise.expect("a wait's promise").borrow(), v)
    });
    drop(keep);
}
crate::prim! {
    /// `Socket.waitReadable (socket : @&)`: the promise of whether data can be read (`false` at the end).
    pub(crate) fn tcp_wait_readable(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        if is_set(&s.read) {
            return already();
        }
        let promise = new_promise(rt);
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        let r = s.uv.read_start(alloc_none, on_readable::<H>);
        if r < 0 {
            drop((s.read.take(), s.reading.take()));
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.cancelRecv (socket : @&)`: the receive in progress stops, its promise dropped.
    pub(crate) fn tcp_cancel_recv(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() || !is_set(&s.read) {
            return unit();
        }
        s.uv.read_stop();
        drop((s.read.take(), s.bytes.take(), s.reading.take()));
        crate::tasks::flush_dropped_promises(rt)?;
        unit()
    }
}
crate::prim! {
    pub(crate) fn tcp_bind(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        uv_status(s.uv.tcp_bind(&to_sockaddr(addr)))
    }
}

extern "C" fn on_connection<H: Host>(stream: *mut uv_stream_t, status: i32) {
    let s = handle_ref::<Socket>(stream).state();
    let client = s.client.take();
    // libuv reports a connection once and keeps it queued until `uv_accept` takes it.
    if status >= 0 && client.is_none() {
        s.pending_connections.set(s.pending_connections.get() + 1);
    }
    let Some(promise) = s.accept.take() else { return };
    let keep = s.accepting.take();
    in_callback::<H>(|rt| {
        if status < 0 {
            return resolve_with_code(rt, promise.borrow(), status);
        }
        if let Some(client) = client {
            let r = s.uv.accept(client.borrow().state().uv);
            if r < 0 {
                return resolve_with_code(rt, promise.borrow(), r);
            }
            resolve(rt, promise.borrow(), except_ok(client.erase()))
        } else {
            resolve(rt, promise.borrow(), except_ok(Obj::scalar(0)))
        }
    });
    drop(keep);
}
fn not_listening() -> R<Obj> {
    invalid_argument("socket is not listening")
}
fn parallel_accept_error() -> R<Obj> {
    fail(other_error(libc::EALREADY, "parallel accept is not allowed! consider binding multiple sockets to the same address and accepting on them instead"))
}
crate::prim! {
    /// `Socket.listen (socket : @&) (backlog : Int32)`.
    pub(crate) fn tcp_listen(rt, sock: Ref<Handle<Socket>>, backlog: u32, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        let r = s.uv.listen(backlog as i32, on_connection::<H>);
        if r == 0 {
            s.listening.set(true);
        }
        uv_status(r)
    }
}
/// A new socket with a connection accepted from `s`: `Ok(Some)`, `Ok(None)` when none waits, or the libuv error.
fn accept_now(s: &Socket) -> Result<Option<SocketObj>, i32> {
    let client = new_socket()?;
    let r = s.uv.accept(client.borrow().state().uv);
    if r != UV_EAGAIN && s.pending_connections.get() > 0 {
        s.pending_connections.set(s.pending_connections.get() - 1);
    }
    if r >= 0 {
        return Ok(Some(client));
    }
    if r == UV_EAGAIN { Ok(None) } else { Err(r) }
}
crate::prim! {
    /// `Socket.accept (socket : @&)`: the promise of the next connection.
    pub(crate) fn tcp_accept(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        if is_set(&s.accept) {
            return parallel_accept_error();
        }
        if !s.listening.get() {
            return not_listening();
        }
        let client = match new_socket() {
            Ok(c) => c,
            Err(r) => return uv_fail(r),
        };
        let promise = new_promise(rt);
        let r = s.uv.accept(client.borrow().state().uv);
        if r != UV_EAGAIN && s.pending_connections.get() > 0 {
            s.pending_connections.set(s.pending_connections.get() - 1);
        }
        if r >= 0 {
            resolve(rt, promise.borrow(), except_ok(client.erase()))?;
        } else if r != UV_EAGAIN {
            resolve_with_code(rt, promise.borrow(), r)?;
        } else {
            s.accepting.set(Some(sock.to_owned()));
            s.accept.set(Some(promise.clone()));
            s.client.set(Some(client));
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.tryAccept (socket : @&)`: a connection waiting, if any.
    pub(crate) fn tcp_try_accept(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        if is_set(&s.accept) {
            return parallel_accept_error();
        }
        if !s.listening.get() {
            return not_listening();
        }
        match accept_now(s) {
            Ok(c) => ok_value(except_ok(match c {
                Some(c) => Obj::<Opt<Handle<Socket>>>::some(c).erase(),
                None => Obj::<Opt<Handle<Socket>>>::none().erase(),
            })),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    /// `Socket.waitAcceptable (socket : @&)`: resolves once a connection is queued for `tryAccept`.
    pub(crate) fn tcp_wait_acceptable(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        if is_set(&s.accept) {
            return already();
        }
        if !s.listening.get() {
            return not_listening();
        }
        let promise = new_promise(rt);
        if s.pending_connections.get() > 0 {
            resolve(rt, promise.borrow(), except_ok(Obj::scalar(0)))?;
        } else {
            s.accepting.set(Some(sock.to_owned()));
            s.accept.set(Some(promise.clone()));
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.cancelAccept (socket : @&)`: the accept in progress stops, its promise dropped.
    pub(crate) fn tcp_cancel_accept(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if !is_set(&s.accept) {
            return unit();
        }
        drop((s.accept.take(), s.client.take(), s.accepting.take()));
        crate::tasks::flush_dropped_promises(rt)?;
        unit()
    }
}

extern "C" fn on_shutdown<H: Host>(req: *mut uv_req_t, status: i32) {
    let sock = Req::<SocketObj>::finish(req);
    let promise = sock.borrow().state().shutdown.take().expect("a shutdown's promise");
    in_callback::<H>(|rt| resolve_with_code(rt, promise.borrow(), status));
}
crate::prim! {
    /// `Socket.shutdown (socket : @&)`: the promise of the write side's end.
    pub(crate) fn tcp_shutdown(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        if s.shutdown_requested.get() {
            return fail(other_error(libc::EALREADY, "shutdown already requested"));
        }
        let promise = new_promise(rt);
        s.shutdown.set(Some(promise.clone()));
        let r = Req::new(UV_SHUTDOWN, sock.to_owned()).shutdown(s.uv, on_shutdown::<H>);
        if r < 0 {
            drop(s.shutdown.take());
            return uv_fail(r);
        }
        s.shutdown_requested.set(true);
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.close (socket : @&) : IO Unit`.
    pub(crate) fn tcp_close(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.replace(true) {
            return unit();
        }
        let read = s.read.take();
        let bytes = s.bytes.take();
        let reading = s.reading.take();
        let accept = s.accept.take();
        let client = s.client.take();
        let accepting = s.accepting.take();
        s.uv.close();
        if let Some(p) = read {
            resolve_with_code(rt, p.borrow(), UV_ECANCELED)?;
        }
        if let Some(p) = accept {
            resolve_with_code(rt, p.borrow(), UV_ECANCELED)?;
        }
        drop((bytes, client, reading, accepting));
        unit()
    }
}
/// The `SocketAddress` of a name query's answer, or its error.
pub(crate) fn name_of(name: Result<SockAddr, i32>) -> R<Obj> {
    match name {
        Ok(a) => ok_value(of_sockaddr(&a)),
        Err(r) => uv_fail(r),
    }
}
crate::prim! {
    pub(crate) fn tcp_getpeername(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        name_of(s.uv.tcp_peername())
    }
}
crate::prim! {
    pub(crate) fn tcp_getsockname(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        name_of(s.uv.tcp_sockname())
    }
}
crate::prim! {
    pub(crate) fn tcp_nodelay(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        uv_status(s.uv.tcp_nodelay(true))
    }
}
crate::prim! {
    /// `Socket.keepAlive (socket : @&) (enable : Int8) (delay : UInt32)`.
    pub(crate) fn tcp_keepalive(rt, sock: Ref<Handle<Socket>>, enable: u8, delay: u32, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.closed.get() { return closed_err(); }
        uv_status(s.uv.tcp_keepalive(enable as i8 as i32, delay))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Rt;

    #[test]
    fn tcp_close_traps_in_command_reader_without_closing_socket() {
        struct NoHost;
        impl Host for NoHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        }
        let mut rt = Rt::new(NoHost);
        let sock = new_socket().expect("new tcp socket");
        let args = [sock.borrow().addr() as u64, 1];

        let state = crate::interp::SharedRefState::new(rustc_hash::FxHashSet::default(), 0);
        rt.set_shared_refs(state, crate::interp::SharedRefRole::Reader);
        let err = (tcp_close().imp)(&mut rt, &args)
            .err()
            .expect("reader tcp_close must trap");
        assert!(err.0.contains("command reader performed external IO"), "unexpected trap: {}", err.0);
        assert!(!sock.borrow().state().closed.get(), "trapped reader call must not close socket");

        rt.clear_shared_refs();
        let word = (tcp_close().imp)(&mut rt, &args).unwrap();
        let ok = <Obj as crate::typed::Plain>::decode(word).expect("EST.Out result");
        assert_eq!(ok.borrow().tag(), 0);
        assert!(sock.borrow().state().closed.get());
    }
}
