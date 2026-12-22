//! `Std.Net` addresses: Lean's `runtime/uv/net_addr.cpp`. An `IPv4Addr` is its four octets (an array of `UInt8`), an
//! `IPv6Addr` its eight segments (`UInt16`); an `IPAddr` and a `SocketAddress` tag 0 for IPv4 and 1 for IPv6, a socket
//! address's fields its address and its port (a `UInt16`).
#![forbid(unsafe_code)]
use leap_sys::uv::{self as ffi, IpAddr, SockAddr};
use super::ok_value;
use crate::obj::*;
use crate::prims::io::invalid_argument;
use crate::typed::Erased;
use crate::view::{Array, Opt, Str};
use libc::{in6_addr, in_addr};
use std::ffi::CString;

pub(crate) fn ipv4_to_in_addr(a: Ref<'_>) -> in_addr {
    let mut s = 0u32;
    for i in 0..4 {
        s |= (a.array_get(i).unbox() as u8 as u32) << ((3 - i) * 8);
    }
    in_addr { s_addr: s.to_be() }
}
pub(crate) fn ipv6_to_in6_addr(a: Ref<'_>) -> in6_addr {
    let mut out = in6_addr { s6_addr: [0; 16] };
    for i in 0..8 {
        let seg = (a.array_get(i).unbox() as u16).to_be_bytes();
        out.s6_addr[2 * i] = seg[0];
        out.s6_addr[2 * i + 1] = seg[1];
    }
    out
}
pub(crate) fn in_addr_to_ipv4(a: &in_addr) -> Obj {
    let h = u32::from_be(a.s_addr);
    Obj::<Array<Any>>::array_of((0..4).map(|i| Obj::scalar((h >> ((3 - i) * 8)) as u8 as usize))).erase()
}
pub(crate) fn in6_addr_to_ipv6(a: &in6_addr) -> Obj {
    Obj::<Array<Any>>::array_of((0..8).map(|i| Obj::scalar(u16::from_be_bytes([a.s6_addr[2 * i], a.s6_addr[2 * i + 1]]) as usize))).erase()
}
/// The `IPAddr` of an IPv4 or IPv6 address.
pub(crate) fn ip_addr(a: &IpAddr) -> Obj {
    match a {
        IpAddr::V4(x) => Obj::ctor(0, [in_addr_to_ipv4(x)], 0),
        IpAddr::V6(x) => Obj::ctor(1, [in6_addr_to_ipv6(x)], 0),
    }
}
/// The address of `IPAddr` `a`.
fn of_ip_addr(a: Ref<'_>) -> IpAddr {
    let ip = a.field(0);
    if a.obj_tag() == 0 { IpAddr::V4(ipv4_to_in_addr(ip)) } else { IpAddr::V6(ipv6_to_in6_addr(ip)) }
}
/// `IPAddr` `a` in its text form.
pub(crate) fn ip_addr_ntop(a: Ref<'_>) -> CString {
    ffi::ntop(of_ip_addr(a))
}
fn socket_address(ip: Obj, port: u16) -> Obj {
    let mut s = Obj::ctor(0, [ip], 2);
    s.set_scalar_field(1, 0, port);
    s
}
/// The socket address of `SocketAddress` `a`.
pub(crate) fn to_sockaddr(a: Ref<'_>) -> SockAddr {
    let sa = a.field(0);
    let (ip, port) = (sa.field(0), sa.scalar_field::<u16>(1, 0));
    if a.obj_tag() == 0 { SockAddr::v4(ipv4_to_in_addr(ip), port) } else { SockAddr::v6(ipv6_to_in6_addr(ip), port) }
}
/// The `SocketAddress` of an IPv4 or IPv6 socket address.
pub(crate) fn of_sockaddr(s: &SockAddr) -> Obj {
    match s.parts() {
        (IpAddr::V4(a), port) => Obj::ctor(0, [socket_address(in_addr_to_ipv4(&a), port)], 0),
        (IpAddr::V6(a), port) => Obj::ctor(1, [socket_address(in6_addr_to_ipv6(&a), port)], 0),
    }
}

/// `s` as a C string, unless it has a NUL byte.
fn c_text(s: Ref<'_, Str>) -> Option<CString> {
    CString::new(s.bytes()).ok()
}

crate::prim! {
    /// `IPv4Addr.ofString (s : @&)`.
    pub(crate) fn pton_v4(rt, s: Ref<Str>) -> Obj<Opt<Any>> {
        Ok(match c_text(s).and_then(|c| ffi::pton_v4(&c)) {
            Some(a) => Obj::some(in_addr_to_ipv4(&a)),
            None => Obj::none(),
        })
    }
}
crate::prim! {
    /// `IPv6Addr.ofString (s : @&)`.
    pub(crate) fn pton_v6(rt, s: Ref<Str>) -> Obj<Opt<Any>> {
        Ok(match c_text(s).and_then(|c| ffi::pton_v6(&c)) {
            Some(a) => Obj::some(in6_addr_to_ipv6(&a)),
            None => Obj::none(),
        })
    }
}
fn ntop(a: IpAddr) -> Obj<Str> {
    Obj::string_of(&ffi::ntop(a).to_string_lossy())
}
crate::prim! {
    /// `IPv4Addr.toString (a : @&)`.
    pub(crate) fn ntop_v4(rt, a: Ref) -> Obj<Str> {
        Ok(ntop(IpAddr::V4(ipv4_to_in_addr(a))))
    }
}
crate::prim! {
    /// `IPv6Addr.toString (a : @&)`.
    pub(crate) fn ntop_v6(rt, a: Ref) -> Obj<Str> {
        Ok(ntop(IpAddr::V6(ipv6_to_in6_addr(a))))
    }
}
crate::prim! {
    /// `Std.Net.interfaceAddresses`: `InterfaceAddress` { name, physicalAddress, address, netmask; isInternal } of
    /// every IPv4 and IPv6 address.
    pub(crate) fn interface_addresses(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let Ok(addresses) = ffi::interface_addresses() else {
            return invalid_argument("failed to get interface addresses");
        };
        let out = addresses.into_iter().map(|it| {
            let mac = Obj::<Array<Any>>::array_of(it.phys_addr.iter().map(|b| Obj::scalar(*b as usize))).erase();
            let name = Obj::string(&String::from_utf8_lossy(&it.name));
            let mut iface = Obj::ctor(0, [name, mac, ip_addr(&it.address), ip_addr(&it.netmask)], 1);
            iface.set_scalar_field(4, 0, it.is_internal as u8);
            iface
        });
        ok_value(Obj::<Array<Any>>::array_of(out.into_iter()))
    }
}
