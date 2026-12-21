//! Mimalloc tuning, post-fork heap isolation, and page collection.

// SAFETY: These functions take no pointers and are defined by `allocator.c`, `libmimalloc-sys` and `profile.c`.
unsafe extern "C" {
    safe fn leap_configure_build_allocator();
    safe fn leap_configure_lane_allocator();
    safe fn leap_allocator_after_fork();
    safe fn mi_collect(force: bool);
    safe fn leap_profile_after_fork();
    safe fn leap_profile_flush();
}

/// In a build instrumented for profile-guided optimisation, start a forked child's own profile counts; nothing
/// otherwise (`profile.c`).
pub fn profile_after_fork() {
    leap_profile_after_fork();
}

/// In a build instrumented for profile-guided optimisation, write this process's profile counts now (before an exit
/// that runs no exit handlers); nothing otherwise (`profile.c`).
pub fn profile_flush() {
    leap_profile_flush();
}

/// Tune page reclamation for the build CLI, build workers, kernel and language server.
pub fn configure_build_allocator() {
    leap_configure_build_allocator();
}

/// Tune page reclamation for the zygote and the module lanes it forks.
pub fn configure_lane_allocator() {
    leap_configure_lane_allocator();
}

/// Switch a forked child's default mimalloc heap to a fresh heap so post-fork allocations do not CoW-dirty
/// inherited slabs.
pub fn after_fork() {
    leap_allocator_after_fork();
}

/// Return freed allocator pages to the OS (`mi_collect`).
pub fn collect(force: bool) {
    mi_collect(force);
}
