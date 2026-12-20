//! `Std.Internal.UV.DNS`: Lean's `runtime/uv/dns.cpp`, name resolution on libuv's thread pool, each answer resolving
//! the promise its query returned.
#![forbid(unsafe_code)]
use super::addr::{ip_addr, to_sockaddr};
use leap_sys::uv::{Req, UV_GETADDRINFO, UV_GETNAMEINFO, callback_text, take_addrinfo, uv_req_t};
use super::{except_ok, in_callback, ok_value, resolve_with_code, uv_fail};
use crate::interp::Host;
use crate::obj::*;
use crate::prims::io::invalid_argument;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use crate::view::{Array, Str};
use libc::{addrinfo, c_char};
use std::ffi::CString;

/// Whether `s` has only the characters a host or service name may.
fn safe_ascii(s: &[u8]) -> bool {
    s.iter().all(|&c| c.is_ascii_alphanumeric() || b"-_.:/+~@=,%".contains(&c))
}

extern "C" fn on_addrinfo<H: Host>(req: *mut uv_req_t, status: i32, res: *mut addrinfo) {
    let promise = Req::<Obj<Promise>>::finish(req);
    let addresses = take_addrinfo(res);
    in_callback::<H>(|rt| {
        if status != 0 {
            return resolve_with_code(rt, promise.borrow(), status);
        }
        let out = addresses.iter().map(ip_addr);
        resolve(rt, promise.borrow(), except_ok(Obj::<Array<Any>>::array_of(out).erase()))
    });
}

crate::prim! {
    /// `DNS.getAddrInfo (host service : @&) (family : UInt8)`: the promise of the host's addresses (family 0 any, 1
    /// IPv4, 2 IPv6).
    pub(crate) fn get_addr_info(rt, host: Ref<Str>, service: Ref<Str>, family: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (h, s) = (host.bytes(), service.bytes());
        if !safe_ascii(h) {
            return invalid_argument("name is not ASCII");
        }
        if !safe_ascii(s) {
            return invalid_argument("service is not ASCII");
        }
        let (h, s) = (CString::new(h).unwrap(), CString::new(s).unwrap());
        let promise = new_promise(rt);
        let family = match family {
            1 => libc::PF_INET,
            2 => libc::PF_INET6,
            _ => libc::PF_UNSPEC,
        };
        let r = Req::new(UV_GETADDRINFO, promise.clone()).getaddrinfo(&h, &s, family, on_addrinfo::<H>);
        if r != 0 {
            return uv_fail(r);
        }
        ok_value(promise)
    }
}

extern "C" fn on_nameinfo<H: Host>(req: *mut uv_req_t, status: i32, host: *const c_char, service: *const c_char) {
    let promise = Req::<Obj<Promise>>::finish(req);
    in_callback::<H>(|rt| {
        if status != 0 {
            return resolve_with_code(rt, promise.borrow(), status);
        }
        let pair = Obj::ctor(0, [Obj::string(&callback_text(host)), Obj::string(&callback_text(service))], 0);
        resolve(rt, promise.borrow(), except_ok(pair))
    });
}

crate::prim! {
    /// `DNS.getNameInfo (addr : @& SocketAddress)`: the promise of its host and service names.
    pub(crate) fn get_name_info(rt, addr: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let promise = new_promise(rt);
        let r = Req::new(UV_GETNAMEINFO, promise.clone()).getnameinfo(&to_sockaddr(addr), on_nameinfo::<H>);
        if r != 0 {
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
