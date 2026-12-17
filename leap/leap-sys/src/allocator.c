#include <mimalloc.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

extern void _mi_theap_default_set(mi_theap_t* theap);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
#ifdef __linux__
    // Sparse writes across the forked lanes' arenas and the kernel's per-thread
    // heaps would fault in entire huge pages. The first arena already exists
    // when the worker starts, so cover it as well as future mappings.
    (void)prctl(PR_SET_THP_DISABLE, 1L, 0L, 0L, 0L);
#endif
}

void leap_allocator_after_fork(void) {
    // A fresh heap owns its pages independently of the parent. Let mimalloc
    // acquire arenas as it grows: a heap bound to an exclusive arena cannot
    // satisfy a request outside that arena even when the OS has free memory.
    mi_heap_t* h = mi_heap_new();
    if (h != NULL) {
        mi_theap_t* t = mi_heap_theap(h);
        if (t != NULL) {
            _mi_theap_default_set(t);
        }
    }
}
