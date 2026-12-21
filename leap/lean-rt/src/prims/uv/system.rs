//! `Std.Internal.UV.System`: Lean's `runtime/uv/system.cpp`, the process's and the machine's facts through libuv.
#![forbid(unsafe_code)]
use leap_sys::uv::{self as ffi, Fills, Req, uv_req_t, uv_timeval_t};
use super::{except_error, except_ok, in_callback, ok_value, uv_error, uv_fail, uv_status};
use crate::containers::ByteArray;
use crate::interp::{Host, R};
use crate::obj::*;
use crate::prims::io::unit;
use crate::prims::string::string_from_bytes;
use crate::tasks::{Promise, new_promise, resolve};
use crate::typed::Erased;
use crate::view::{Array, Opt};
use std::ffi::CString;

/// A `UInt64` boxed.
fn box_u64(x: u64) -> Obj {
    let mut o = Obj::ctor(0, [], 8);
    o.set_scalar_field(0, 0, x);
    o
}
/// A string of a text's bytes.
fn string(bytes: &[u8]) -> Obj {
    string_from_bytes(bytes).erase()
}
/// `some v`.
fn some(v: Obj) -> Obj {
    Obj::<Opt<Any>>::some(v).erase()
}
/// `none`.
fn none() -> Obj {
    Obj::<Opt<Any>>::none().erase()
}
/// An array of `items`.
fn array(items: impl ExactSizeIterator<Item = Obj>) -> Obj {
    Obj::<Array<Any>>::array_of(items).erase()
}
/// A text libuv gives, or its error.
fn text(t: Result<Vec<u8>, i32>) -> R<Obj> {
    match t {
        Ok(t) => ok_value(string(&t)),
        Err(r) => uv_fail(r),
    }
}
/// `s` as a C string, or the error a string with a NUL byte gives.
fn c_str(s: Ref) -> Result<CString, R<Obj>> {
    CString::new(s.str()).map_err(|_| crate::prims::io::fail(crate::prims::io::embedded_nul_error(s)))
}
macro_rules! c_str {
    ($s:expr) => {
        match c_str($s) {
            Ok(c) => c,
            Err(e) => return e,
        }
    };
}

crate::prim! {
    pub(crate) fn get_process_title(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        text(ffi::process_title())
    }
}
crate::prim! {
    pub(crate) fn set_process_title(rt, title: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let t = c_str!(title);
        let r = ffi::set_process_title(&t);
        if r < 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    /// `System.uptime`: whole seconds.
    pub(crate) fn uptime(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match ffi::uptime() {
            Ok(t) => ok_value(box_u64(t as u64)),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    pub(crate) fn os_getpid(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::getpid() as u64))
    }
}
crate::prim! {
    pub(crate) fn os_getppid(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::getppid() as u64))
    }
}
crate::prim! {
    /// `System.cpuInfo`: `CPUInfo` { model, times : CPUTimes { user nice sys idle irq : UInt64 }; speed : UInt64 }.
    pub(crate) fn cpu_info(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let infos = match ffi::cpu_info() {
            Ok(i) => i,
            Err(r) => return uv_fail(r),
        };
        ok_value(array(infos.into_iter().map(|c| {
            let mut times = Obj::ctor(0, [], 40);
            for (k, v) in c.times.into_iter().enumerate() {
                times.set_scalar_field(0, 8 * k, v);
            }
            let mut info = Obj::ctor(0, [string(&c.model), times], 8);
            info.set_scalar_field(2, 0, c.speed as u64);
            info
        }).collect::<Vec<_>>().into_iter()))
    }
}
crate::prim! {
    pub(crate) fn cwd(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        text(ffi::cwd())
    }
}
crate::prim! {
    pub(crate) fn chdir(rt, path: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let p = c_str!(path);
        let r = ffi::chdir(&p);
        if r < 0 { crate::prims::io::fail(crate::prims::io::uv_error(r, -r, Some(path))) } else { unit() }
    }
}
crate::prim! {
    pub(crate) fn os_homedir(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        text(ffi::homedir())
    }
}
crate::prim! {
    pub(crate) fn os_tmpdir(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        text(ffi::tmpdir())
    }
}
crate::prim! {
    pub(crate) fn os_gethostname(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        text(ffi::hostname())
    }
}
crate::prim! {
    pub(crate) fn exepath(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        text(ffi::exepath())
    }
}
crate::prim! {
    /// `System.osGetPasswd`: `PasswdInfo` { username; uid, gid : Option UInt64; shell, homedir : Option String }.
    pub(crate) fn os_get_passwd(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let p = match ffi::passwd() {
            Ok(p) => p,
            Err(r) => return uv_fail(r),
        };
        let (uid, gid) = match p.ids {
            Some((uid, gid)) => (some(box_u64(uid)), some(box_u64(gid))),
            None => (none(), none()),
        };
        let opt = |t: Option<Vec<u8>>| t.map_or_else(none, |t| some(string(&t)));
        ok_value(Obj::ctor(0, [string(&p.username), uid, gid, opt(p.shell), opt(p.homedir)], 0))
    }
}
crate::prim! {
    /// `System.osGetGroup (gid : @& Nat)`: `GroupInfo` { groupname, members; gid : UInt64 }, if the group exists.
    pub(crate) fn os_get_group(rt, gid: Ref<crate::view::Nat>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let Some(gid) = gid.to_machine::<libc::gid_t>() else {
            return uv_fail(-libc::EINVAL);
        };
        match ffi::group(gid as u64) {
            Ok(Some(g)) => {
                let members = array(g.members.iter().map(|m| string(m)).collect::<Vec<_>>().into_iter());
                let mut info = Obj::ctor(0, [string(&g.name), members], 8);
                info.set_scalar_field(2, 0, g.gid);
                ok_value(some(info))
            }
            Ok(None) => ok_value(none()),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    /// `System.osEnviron`: the environment's (name, value) pairs.
    pub(crate) fn os_environ(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match ffi::environ() {
            Ok(env) => ok_value(array(env.iter().map(|(n, v)| Obj::ctor(0, [string(n), string(v)], 0)).collect::<Vec<_>>().into_iter())),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    /// `System.osGetenv (name : @&)`: the variable's value, if set.
    pub(crate) fn os_getenv(rt, name: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let Ok(n) = CString::new(name.str()) else { return ok_value(none()) };
        match ffi::getenv(&n) {
            Ok(v) => ok_value(v.map_or_else(none, |v| some(string(&v)))),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    pub(crate) fn os_setenv(rt, name: Ref, value: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let (n, v) = (c_str!(name), c_str!(value));
        let r = ffi::setenv(&n, &v);
        if r < 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    pub(crate) fn os_unsetenv(rt, name: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let n = c_str!(name);
        let r = ffi::unsetenv(&n);
        if r < 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    pub(crate) fn os_getpriority(rt, pid: u64, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match ffi::getpriority(pid as libc::pid_t) {
            Ok(p) => ok_value(box_u64(p as i64 as u64)),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    pub(crate) fn os_setpriority(rt, pid: u64, priority: u64, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let Ok(priority) = i32::try_from(priority as i64) else {
            return uv_fail(-libc::EINVAL);
        };
        uv_status(ffi::setpriority(pid as libc::pid_t, priority))
    }
}
crate::prim! {
    /// `System.osUname`: `UnameInfo` { sysname, release, version, machine }.
    pub(crate) fn os_uname(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match ffi::uname() {
            Ok([sysname, release, version, machine]) => ok_value(Obj::ctor(0, [string(&sysname), string(&release), string(&version), string(&machine)], 0)),
            Err(r) => uv_fail(r),
        }
    }
}
crate::prim! {
    pub(crate) fn hrtime(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::hrtime()))
    }
}

/// A random-bytes request's promise and the buffer libuv fills.
struct RandomReq {
    promise: Obj<Promise>,
    bytes: Vec<u8>,
}
impl Fills for RandomReq {
    fn buf(&mut self) -> &mut [u8] { &mut self.bytes }
}
extern "C" fn on_random<H: Host>(req: *mut uv_req_t, status: i32, _buf: *mut libc::c_void, len: usize) {
    let r = Req::<RandomReq>::finish(req);
    in_callback::<H>(|rt| {
        let v = if status < 0 {
            except_error(uv_error(status))
        } else {
            except_ok(Obj::<ByteArray>::of_slice(&r.bytes[..len]).erase())
        };
        resolve(rt, r.promise.borrow(), v)
    });
}
crate::prim! {
    /// `System.random (size)`: the promise of `size` random bytes.
    pub(crate) fn random(rt, size: u64, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        // libuv rejects larger requests with `UV_E2BIG`; checking first avoids allocating the buffer.
        if size > 0x7FFF_FFFF {
            return uv_fail(-libc::E2BIG);
        }
        let promise = new_promise(rt);
        // `UV_RANDOM`.
        let req = Req::new(10, RandomReq { promise: promise.clone(), bytes: vec![0u8; size as usize] });
        let r = req.random(on_random::<H>);
        if r < 0 {
            return uv_fail(r);
        }
        ok_value(promise)
    }
}
crate::prim! {
    /// `System.getrusage`: `RUsage`, sixteen `UInt64`s, the two times in milliseconds.
    pub(crate) fn getrusage(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let u = match ffi::getrusage() {
            Ok(u) => u,
            Err(r) => return uv_fail(r),
        };
        let ms = |t: &uv_timeval_t| t.tv_sec as u64 * 1000 + t.tv_usec as u64 / 1000;
        let fields = [ms(&u.ru_utime), ms(&u.ru_stime), u.ru_maxrss, u.ru_ixrss, u.ru_idrss, u.ru_isrss, u.ru_minflt, u.ru_majflt, u.ru_nswap, u.ru_inblock, u.ru_oublock, u.ru_msgsnd, u.ru_msgrcv, u.ru_nsignals, u.ru_nvcsw, u.ru_nivcsw];
        let mut o = Obj::ctor(0, [], 128);
        for (i, f) in fields.into_iter().enumerate() {
            o.set_scalar_field(0, 8 * i, f);
        }
        ok_value(o)
    }
}
crate::prim! {
    pub(crate) fn free_memory(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::free_memory()))
    }
}
crate::prim! {
    pub(crate) fn total_memory(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::total_memory()))
    }
}
crate::prim! {
    pub(crate) fn constrained_memory(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::constrained_memory()))
    }
}
crate::prim! {
    pub(crate) fn available_memory(rt, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        ok_value(box_u64(ffi::available_memory()))
    }
}
