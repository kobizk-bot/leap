#!/usr/bin/env python3
"""startup-lists.py snapshot DIR | use BEFORE AFTER: which learned startup list a build used (leap/src/build/startup_files.rs:
the leap cache's startup-files/, a list per executable, build inputs and toolchain). `snapshot` prints DIR's lists as JSON
(name: [inode, mtime in ns]); `use` reads two snapshots taken around one build and prints `learned` when the build read
an existing list (its prefetch marks the list used, in place), `recorded` when it wrote one (its startup ran cold with
none: first use), and `none` otherwise (no list, and a startup that recorded none)."""
import json, os, sys


def snapshot(d):
    lists = {}
    for e in os.scandir(d) if os.path.isdir(d) else ():
        if e.is_file() and '.tmp' not in e.name:
            st = e.stat()
            lists[e.name] = [st.st_ino, st.st_mtime_ns]
    return lists


def use(before, after):
    if any(n not in before or before[n][0] != v[0] for n, v in after.items()):
        return 'recorded'
    if any(before[n][1] != v[1] for n, v in after.items()):
        return 'learned'
    return 'none'


if __name__ == '__main__':
    if sys.argv[1] == 'snapshot':
        print(json.dumps(snapshot(sys.argv[2])))
    elif sys.argv[1] == 'use':
        print(use(*(json.load(open(p)) for p in sys.argv[2:4])))
