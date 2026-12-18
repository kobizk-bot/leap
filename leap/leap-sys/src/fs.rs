//! Temporary files and directories as libuv makes them (`mkostemp`, `mkdtemp`), and inotify directory watches.
use crate::stdio::errno;
use std::ffi::CString;
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

/// A new file from `template` (ending in `XXXXXX`), open for reading and writing, close-on-exec: its descriptor and
/// path, or `errno`.
pub fn temp_file(template: CString) -> Result<(i32, CString), i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkostemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination.
    let fd = unsafe { libc::mkostemp(buf.as_mut_ptr().cast(), libc::O_CLOEXEC) };
    if fd < 0 { return Err(errno()); }
    let path = CString::from_vec_with_nul(buf).expect("mkostemp preserves NUL termination");
    Ok((fd, path))
}

/// A new directory from `template` (ending in `XXXXXX`): its path, or `errno`.
pub fn temp_dir(template: CString) -> Result<CString, i32> {
    let mut buf = template.into_bytes_with_nul();
    // SAFETY: `mkdtemp` rewrites the template's trailing `X`s in place, preserving length and NUL termination.
    let r = unsafe { libc::mkdtemp(buf.as_mut_ptr().cast()) };
    if r.is_null() { return Err(errno()); }
    Ok(CString::from_vec_with_nul(buf).expect("mkdtemp preserves NUL termination"))
}

/// Open a non-blocking, close-on-exec inotify watch on `dir` for created and moved-in entries.
pub fn watch_dir_created(dir: &Path) -> io::Result<File> {
    let path = CString::new(dir.as_os_str().as_bytes())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    // SAFETY: `inotify_init1` returns a fresh owned fd when >= 0; `inotify_add_watch` borrows `path`.
    unsafe {
        let fd = libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC);
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let file = File::from_raw_fd(fd);
        let wd = libc::inotify_add_watch(file.as_raw_fd(), path.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO);
        if wd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(file)
    }
}

/// Atomically rename `from` to `to` only if `to` does not already exist (`renameat2` with `RENAME_NOREPLACE`).
pub fn rename_if_new(from: &Path, to: &Path) -> Result<(), i32> {
    rustix::fs::renameat_with(rustix::fs::CWD, from, rustix::fs::CWD, to, rustix::fs::RenameFlags::NOREPLACE)
        .map_err(|e| e.raw_os_error())
}
