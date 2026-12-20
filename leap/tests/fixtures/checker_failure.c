// Fail one checker launch from a kernel endpoint. A retry would succeed.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start)(void *), void *arg) {
    char name[16];
    const char *marker = getenv("CHECKER_FAILURE_MARKER");
    // The endpoint also starts listeners with default stacks. Only checkers use parse::STACK_BYTES.
    size_t stack;
    if (marker && attr && !pthread_attr_getstacksize(attr, &stack) && stack == (1UL << 30)
            && !pthread_getname_np(pthread_self(), name, sizeof name)
            && !strncmp(name, "kernel-", 7) && name[7] >= '0' && name[7] <= '9') {
        int fd = open(marker, O_CREAT | O_EXCL | O_WRONLY, 0600);
        if (fd >= 0) {
            close(fd);
            return EAGAIN;
        }
    }
    typeof(pthread_create) *create = dlsym(RTLD_NEXT, "pthread_create");
    return create(thread, attr, start, arg);
}
