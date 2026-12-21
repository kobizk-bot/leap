#!/usr/bin/env python3
"""shell-syntax.py REV: `bash -n` over REV's tracked shell scripts (files named *.sh, and files whose shebang runs
bash: its interpreter, or env's command, is bash), each read from REV's tree. A script that does not parse fails only
when something runs it, often a nightly hours after the change landed. Prints each script that does not parse with
bash's message; exits 1 when one does not."""
import os, shlex, subprocess, sys, tempfile

HEAD = 4096


def runs_bash(first_line):
    """Whether a file's first line is a shebang whose interpreter, or env's command (after env's options and
    assignments, and those of `-S`'s string, which env splits as a shell would), is bash."""
    if not first_line.startswith(b'#!'):
        return False
    words = first_line[2:].split()
    if not words:
        return False
    if os.path.basename(words[0]) == b'env':
        words = words[1:]
        while words and (words[0].startswith(b'-') or b'=' in words[0]):
            option = words.pop(0)
            if option in (b'-u', b'--unset', b'-C', b'--chdir'):
                words = words[1:]
            elif option.startswith(b'-S') or option.startswith(b'--split-string'):
                # The kernel passes the shebang's rest as one argument: -S's string is it from -S's own text on.
                rest = option[2:] if option.startswith(b'-S') else option.partition(b'=')[2]
                try:
                    words = [os.fsencode(w) for w in shlex.split(os.fsdecode(b' '.join([rest] + words)))]
                except ValueError:
                    return False
    return bool(words) and os.path.basename(words[0]) == b'bash'


def read(batch, n, path):
    """N bytes of git cat-file's output, all of them: a stream that ends early is a failure."""
    data = batch.stdout.read(n)
    if len(data) != n:
        sys.exit(f'shell-syntax.py: git cat-file\'s output ended within {os.fsdecode(path)} (exit {batch.wait()})')
    return data


def main():
    rev = sys.argv[1]
    tree = subprocess.run(['git', 'ls-tree', '-r', '-z', '--full-tree', rev], check=True, capture_output=True).stdout
    blobs = []
    for entry in tree.split(b'\0'):
        if not entry:
            continue
        meta, path = entry.split(b'\t', 1)
        mode, kind, oid = meta.split()
        if kind == b'blob' and mode in (b'100644', b'100755'):
            blobs.append((path, oid))
    failed = 0
    # The blobs streamed through one `git cat-file --batch`, the object IDs from a file: a script's read whole, any
    # other's first bytes only, the rest skipped.
    with tempfile.TemporaryFile() as ids:
        ids.write(b''.join(oid + b'\n' for _, oid in blobs))
        ids.seek(0)
        batch = subprocess.Popen(['git', 'cat-file', '--batch'], stdin=ids, stdout=subprocess.PIPE)
        for path, oid in blobs:
            header = batch.stdout.readline().split()
            if len(header) != 3 or header[0] != oid or header[1] != b'blob':
                sys.exit(f'shell-syntax.py: git cat-file gave {header!r} for {os.fsdecode(path)}')
            size = int(header[2])
            # A first line past HEAD bytes is no shebang's.
            body = read(batch, size if path.endswith(b'.sh') else min(size, HEAD), path)
            script = path.endswith(b'.sh') or runs_bash(body.split(b'\n', 1)[0])
            left = size - len(body)
            while left:
                chunk = read(batch, min(left, 1 << 20), path)
                if script:
                    body += chunk
                left -= len(chunk)
            if read(batch, 1, path) != b'\n':
                sys.exit(f'shell-syntax.py: git cat-file\'s output lost its framing after {os.fsdecode(path)}')
            if not script:
                continue
            # A seekable file as bash reads a script file (a pipe can hide what a file shows, a NUL byte among others).
            with tempfile.TemporaryFile() as f:
                f.write(body)
                f.seek(0)
                r = subprocess.run(['bash', '-n', '/dev/stdin'], stdin=f, capture_output=True)
            if r.returncode != 0:
                failed += 1
                name = os.fsdecode(path)
                print(f'{name} does not parse:', file=sys.stderr)
                sys.stderr.write(r.stderr.decode(errors='replace').replace('/dev/stdin', name))
        if batch.wait() != 0:
            sys.exit('shell-syntax.py: git cat-file failed')
    sys.exit(1 if failed else 0)


main()
