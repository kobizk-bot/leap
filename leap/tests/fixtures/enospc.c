// Loaded only by a disposable fixture build. Fail writes to the selected output and count the attempted
// kernel images, including ones whose .err file cannot be written.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static int full(const char *path) {
    const char *target = getenv("FULL_PATH");
    if (!target) return 0;
    if (strcmp(target, "cache-incomplete") == 0) {
        // A nested build records the failure for the watchdog instead of printing it.
        if (getenv("LEAP_BUILD_ERROR_SOCKET") && strstr(path, "/lsp-server/") && strstr(path, "/build")) {
            int fd = open(getenv("LEAP_CACHE_EVICT"), O_CREAT | O_WRONLY | O_APPEND, 0600);
            const char msg[] = "{\"artifact\":\"0000000000000000000000000000000000000000000000000000000000000000\","
                "\"module\":\"LeapServer\",\"cause\":\"offline\",\"message\":\"error: the leap cache: LeapServer is offline\"}\n";
            if (fd < 0 || syscall(SYS_write, fd, msg, sizeof msg - 1) != sizeof msg - 1) _exit(1);
            _exit(76);
        }
        return 0;
    }
    if (strcmp(target, "program-set") == 0) {
        if (!strstr(path, "/lsp-server/") || !strstr(path, "/set.tmp.") || !strstr(path, "/modules.txt")) return 0;
        errno = ENOSPC;
        return 1;
    }
    if (strcmp(target, "lose-worker") == 0) {
        if (strstr(path, ".tmp/kernel.image")) {
            int fd = open(getenv("IMAGE_ATTEMPTS"), O_CREAT | O_EXCL | O_WRONLY, 0600);
            if (fd >= 0) _exit(42);
        }
        return 0;
    }
    if (strncmp(target, "kernel", 6) != 0) {
        if (!strstr(path, target)) return 0;
    } else if (strstr(path, "/lanes/kernel-") && strstr(path, ".image.") && strstr(path, ".tmp")) {
        int fd = open(getenv("IMAGE_ATTEMPTS"), O_CREAT | O_WRONLY | O_APPEND, 0600);
        syscall(SYS_write, fd, path, strlen(path) + 1);
        close(fd);
    } else if (strcmp(target, "kernel-then-claim") == 0) {
        if (!strstr(path, "/claim-") || access(getenv("IMAGE_ATTEMPTS"), F_OK) != 0) return 0;
    } else if (strcmp(target, "kernel-without-marker") != 0 || !strstr(path, "/lanes/kernel-")) {
        return 0;
    }
    errno = ENOSPC;
    return 1;
}

// Exercise the cross-filesystem copy on a single filesystem. Fail after creating the destination.
static int bundle_artifact(const char *path) {
    const char *target = getenv("FULL_PATH");
    return target && !strcmp(target, "bundle-copy") && strstr(path, "/lsp-server/")
        && strstr(path, "/set.tmp.") && strstr(path, "/artifacts/") && strstr(path, ".oleap");
}

int link(const char *from, const char *to) {
    if (bundle_artifact(to)) {
        errno = EXDEV;
        return -1;
    }
    return syscall(SYS_link, from, to);
}

// Rust's std::fs::hard_link calls linkat.
int linkat(int from_dir, const char *from, int to_dir, const char *to, int flags) {
    if (bundle_artifact(to)) {
        errno = EXDEV;
        return -1;
    }
    return syscall(SYS_linkat, from_dir, from, to_dir, to, flags);
}

static int full_fd(int fd) {
    char link[64], path[4096];
    snprintf(link, sizeof link, "/proc/self/fd/%d", fd);
    ssize_t n = readlink(link, path, sizeof path - 1);
    if (n <= 0) return 0;
    path[n] = 0;
    if (bundle_artifact(path)) {
        errno = ENOSPC;
        return 1;
    }
    return full(path);
}

ssize_t copy_file_range(int src, off64_t *from, int dst, off64_t *to, size_t count, unsigned flags) {
    if (full_fd(dst)) return -1;
    return syscall(SYS_copy_file_range, src, from, dst, to, count, flags);
}

ssize_t write(int fd, const void *buf, size_t count) {
    if (full_fd(fd)) return -1;
    return syscall(SYS_write, fd, buf, count);
}

int mkdir(const char *path, mode_t mode) {
    if (full(path)) return -1;
    return syscall(SYS_mkdir, path, mode);
}
