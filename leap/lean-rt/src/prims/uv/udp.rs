//! `Std.Internal.UV.UDP.Socket`: Lean's `runtime/uv/udp.cpp`.
#![forbid(unsafe_code)]
use super::addr::{ip_addr_ntop, of_sockaddr, to_sockaddr};
use super::handles::buffers;
use leap_sys::uv::{Req, SockAddr, UV_ENOBUFS, UV_UDP_PARTIAL, UV_UDP_SEND, Writes, set_buf, uv_buf_t, uv_handle_t, uv_req_t};
use super::tcp::name_of;
use super::{Handle, UvHandle, UvState, except_error, except_ok, handle_ref, in_callback, new_handle, ok_value, recv_size_error, resolve_with_code, uv_error, uv_fail,
    uv_status};
use crate::containers::ByteArray;
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::unit;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use crate::view::{Array, Opt};
use libc::sockaddr;
use std::cell::Cell;

pub const K_UDP: usize = 204;
/// `UV_UDP_REUSEADDR`.
const REUSEADDR: u32 = 4;

/// A socket object.
type SocketObj = Obj<Handle<Socket>>;

pub(crate) struct Socket {
    uv: UvHandle,
    /// The promise and buffer of the receive in progress, if any.
    read: Cell<Option<Obj<Promise>>>,
    bytes: Cell<Option<Vec<u8>>>,
    /// The socket itself while a receive is in progress: the loop keeps it alive.
    reading: Cell<Option<SocketObj>>,
}

impl UvState for Socket {
    const KIND: usize = K_UDP;
    fn handle(&self) -> UvHandle { self.uv }
}

impl Socket {
    fn receiving(&self) -> bool {
        let p = self.read.take();
        let r = p.is_some();
        self.read.set(p);
        r
    }
}

crate::prim! {
    /// `Socket.new`.
    pub(crate) fn udp_new(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let uv = match UvHandle::udp() {
            Ok(uv) => uv,
            Err(r) => return uv_fail(r),
        };
        ok_value(new_handle(Socket { uv, read: Cell::new(None), bytes: Cell::new(None), reading: Cell::new(None) }))
    }
}
crate::prim! {
    pub(crate) fn udp_bind(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        uv_status(sock.state().uv.udp_bind(&to_sockaddr(addr), REUSEADDR))
    }
}
crate::prim! {
    pub(crate) fn udp_connect(rt, sock: Ref<Handle<Socket>>, addr: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        uv_status(sock.state().uv.udp_connect(&to_sockaddr(addr)))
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
    /// `Socket.send (socket : @&) (data : Array ByteArray) (addr : @& Option SocketAddress)`: the promise of the send.
    pub(crate) fn udp_send(rt, sock: Ref<Handle<Socket>>, data: Obj<Array<Any>>, addr: Ref<Opt<Any>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let data = data.downcast_elements::<ByteArray>().map_err(crate::interp::Trap)?;
        if let Some(err) = super::send_buf_size_error(data.borrow()) {
            return err;
        }
        let s = sock.state();
        let promise = new_promise(rt);
        if data.borrow().is_empty() {
            resolve_with_code(rt, promise.borrow(), 0)?;
            return ok_value(promise);
        }
        let bufs = buffers(data.borrow());
        let sa = addr.get().map(to_sockaddr);
        let req = Req::new(UV_UDP_SEND, Send { promise: promise.clone(), _data: data, _socket: sock.to_owned(), bufs });
        let r = req.udp_send(s.uv, sa.as_ref(), on_send::<H>);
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
extern "C" fn on_recv<H: Host>(h: *mut uv_handle_t, nread: isize, _buf: *const uv_buf_t, addr: *const sockaddr, flags: u32) {
    if nread == 0 && addr.is_null() {
        return;
    }
    UvHandle::of_callback(h).udp_recv_stop();
    let s = handle_ref::<Socket>(h).state();
    let (promise, bytes, keep) = (s.read.take(), s.bytes.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let v = if nread >= 0 && (flags & UV_UDP_PARTIAL) != 0 {
            except_error(uv_error(-libc::EMSGSIZE))
        } else if nread >= 0 {
            let mut bytes = bytes.expect("a receive's buffer");
            // libuv filled the first `nread` bytes of the buffer it was given.
            bytes.truncate(nread as usize);
            let from = match SockAddr::of_callback(addr) {
                Some(a) => Obj::some(of_sockaddr(&a)),
                None => Obj::<Opt<Any>>::none(),
            };
            except_ok(Obj::ctor(0, [Obj::<ByteArray>::of_slice(&bytes).erase(), from.erase()], 0))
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
    /// `Socket.recv (socket : @&) (size : UInt64)`: the promise of a datagram of at most `size` bytes and its sender.
    pub(crate) fn udp_recv(rt, sock: Ref<Handle<Socket>>, size: u64, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.receiving() {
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
        let r = s.uv.udp_recv_start(alloc_recv, on_recv::<H>);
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
extern "C" fn on_readable<H: Host>(h: *mut uv_handle_t, nread: isize, _buf: *const uv_buf_t, addr: *const sockaddr, _flags: u32) {
    if nread == 0 && addr.is_null() {
        return;
    }
    UvHandle::of_callback(h).udp_recv_stop();
    let s = handle_ref::<Socket>(h).state();
    let (promise, keep) = (s.read.take(), s.reading.take());
    in_callback::<H>(|rt| {
        let promise = promise.expect("a wait's promise");
        let n = nread as i32;
        if n < 0 && n != UV_ENOBUFS {
            resolve(rt, promise.borrow(), except_error(uv_error(n)))
        } else {
            resolve(rt, promise.borrow(), except_ok(Obj::scalar(0)))
        }
    });
    drop(keep);
}
crate::prim! {
    /// `Socket.waitReadable (socket : @&)`: the promise that a datagram waits.
    pub(crate) fn udp_wait_readable(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if s.receiving() {
            return already();
        }
        let promise = new_promise(rt);
        s.read.set(Some(promise.clone()));
        s.reading.set(Some(sock.to_owned()));
        let r = s.uv.udp_recv_start(alloc_none, on_readable::<H>);
        if r < 0 {
            drop((s.read.take(), s.reading.take()));
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `Socket.cancelRecv (socket : @&)`: the receive in progress stops, its promise dropped.
    pub(crate) fn udp_cancel_recv(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let s = sock.state();
        if !s.receiving() {
            return unit();
        }
        s.uv.udp_recv_stop();
        drop((s.read.take(), s.bytes.take(), s.reading.take()));
        crate::tasks::flush_dropped_promises(rt)?;
        unit()
    }
}
crate::prim! {
    pub(crate) fn udp_getpeername(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        name_of(sock.state().uv.udp_peername())
    }
}
crate::prim! {
    pub(crate) fn udp_getsockname(rt, sock: Ref<Handle<Socket>>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        name_of(sock.state().uv.udp_sockname())
    }
}
crate::prim! {
    pub(crate) fn udp_set_broadcast(rt, sock: Ref<Handle<Socket>>, on: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        uv_status(sock.state().uv.udp_set_broadcast(on != 0))
    }
}
crate::prim! {
    pub(crate) fn udp_set_multicast_loop(rt, sock: Ref<Handle<Socket>>, on: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        uv_status(sock.state().uv.udp_set_multicast_loop(on != 0))
    }
}
crate::prim! {
    pub(crate) fn udp_set_multicast_ttl(rt, sock: Ref<Handle<Socket>>, ttl: u32, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        uv_status(sock.state().uv.udp_set_multicast_ttl(ttl as i32))
    }
}
crate::prim! {
    pub(crate) fn udp_set_ttl(rt, sock: Ref<Handle<Socket>>, ttl: u32, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        uv_status(sock.state().uv.udp_set_ttl(ttl as i32))
    }
}
crate::prim! {
    /// `Socket.setMembership (socket multicastAddr : @&) (interfaceAddr : @& Option IPAddr) (membership : UInt8)`.
    pub(crate) fn udp_set_membership(rt, sock: Ref<Handle<Socket>>, multicast: Ref, interface: Ref<Opt<Any>>, membership: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let m = ip_addr_ntop(multicast);
        let i = interface.get().map(ip_addr_ntop);
        uv_status(sock.state().uv.udp_set_membership(&m, i.as_deref(), membership as i32))
    }
}
crate::prim! {
    /// `Socket.setMulticastInterface (socket interfaceAddr : @&)`.
    pub(crate) fn udp_set_multicast_interface(rt, sock: Ref<Handle<Socket>>, interface: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let i = ip_addr_ntop(interface);
        uv_status(sock.state().uv.udp_set_multicast_interface(&i))
    }
}
