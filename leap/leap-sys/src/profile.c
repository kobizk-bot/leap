// LLVM's profile runtime in a build instrumented for profile-guided optimisation (rustc's -Cprofile-generate),
// reached through weak references: in every other build the runtime is not linked and the hooks do nothing.
// A forked build worker starts its own counts (the parent's stay with the parent), and a process that ends at once
// (_exit, which runs no exit handlers) writes its counts first.

extern int __llvm_profile_write_file(void) __attribute__((weak));
extern void __llvm_profile_reset_counters(void) __attribute__((weak));

void leap_profile_after_fork(void) {
    if (__llvm_profile_reset_counters) __llvm_profile_reset_counters();
}

void leap_profile_flush(void) {
    if (__llvm_profile_write_file) __llvm_profile_write_file();
}
