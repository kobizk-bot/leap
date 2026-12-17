#!/usr/bin/env bash
# vm-setup.sh: make a Boat VM run the host's scripts unchanged. Runs on the VM as its user `user` (with sudo), and
# again on every resume (idempotent): /home/agent owned by `user`, Lean's toolchains through elan in
# /home/agent/.elan, Rust 1.100.0 with llvm-tools in /home/agent/.cargo and .rustup, perf counters readable
# (perf_event_paranoid 1), and the job environment /home/agent/.remote-env, which puts no-op stand-ins for
# systemd-run and heavy-run first on PATH: a job has the whole VM, so leap.slice and the heavy slot do not apply.
# LEAN_TOOLCHAIN and LEAN_ELAN name the Lean toolchain it installs as elan's default (lib.sh's, main's version);
# LEAN_TOOLCHAINS the toolchains it installs besides (lib.sh's: the version branches').
# SHARED_ROOTS names the shared data's top-level entries under ~/code/leap-scratch, CACHED_PACKAGES the Lake packages
# whose builds it leaves out (lib.sh's vm_setup).
set -euo pipefail
H=/home/agent
# A full disk fails every step below, the disk trim's included: below 5 GB free, leap-elab's per-binary caches (whole
# directories each, made again on use: startup caches, programs' toolchain sets, term indexes) go first, while no
# other job and no leap-elab runs.
if [ "$(df -BG --output=avail $H | tail -1 | tr -dc 0-9)" -lt 5 ] && [ "${BUSY:-0}" != 1 ] && ! pgrep -x leap-elab > /dev/null; then
  rm -rf $H/.cache/leap/startup $H/.cache/leap/term-elab $H/.cache/leap/resolver $H/.cache/leap/sets $H/.cache/leap/term-index
fi
sudo sysctl -q kernel.perf_event_paranoid=1
# sshd's default MaxStartups (10:30:100) drops new connections at random once ten are being set up, which parallel
# syncs and job streams reach.
if [ ! -f /etc/ssh/sshd_config.d/90-leap.conf ]; then
  echo 'MaxStartups 100:30:200' | sudo tee /etc/ssh/sshd_config.d/90-leap.conf > /dev/null
  sudo systemctl reload ssh 2> /dev/null || sudo systemctl reload sshd
fi
echo kernel.perf_event_paranoid=1 | sudo tee /etc/sysctl.d/90-perf.conf > /dev/null
# Memory: all of this user's processes (every job of every slot, what they spawn, and the ssh sessions) share one cap
# 3 GiB below the VM's memory, the VM's swap file beyond it, so that a job that overruns them is killed inside them (the
# kernel takes the cgroup's largest process) and the VM keeps answering. The 3 GiB outside are the kernel's and the system's: Boat's
# agent alone holds about 1.5 GB (anonymous and kernel memory) and more while it takes a snapshot; with less room, jobs
# at their cap and a snapshot together exhaust the VM's memory, and it stops answering even ssh. No pressure-based
# killer acts: a Lake build of many Lean processes runs at high memory pressure while it progresses, and systemd-oomd
# took such builds for thrashing ones and killed them. Where oomd is installed it is off, and its pressure duration is a
# day, so that it does not act either where something starts it. sshd and Boat's agent are kept out of reclaim
# (MemoryMin) and last for the kernel's OOM killer.
if [ -e /usr/lib/systemd/system/systemd-oomd.service ]; then
  sudo mkdir -p /etc/systemd/oomd.conf.d
  printf '[OOM]\nDefaultMemoryPressureDurationSec=24h\n' | sudo tee /etc/systemd/oomd.conf.d/90-leap.conf > /dev/null
  sudo systemctl disable -q --now systemd-oomd.socket systemd-oomd.service
fi
sudo systemctl set-property --runtime "user-$(id -u).slice" \
  MemoryMax="$(( $(awk '$1 == "MemTotal:" {print $2}' /proc/meminfo) - 3 * 1024 * 1024 ))K" MemorySwapMax=infinity
# A process the OOM killer takes ends alone: systemd does not stop the unit it ran in (a remote-run job's scope, lib.sh's
# job_scope), whose other processes go on and see it fail.
if [ ! -f /etc/systemd/system.conf.d/90-leap.conf ]; then
  sudo mkdir -p /etc/systemd/system.conf.d
  printf '[Manager]\nDefaultOOMPolicy=continue\n' | sudo tee /etc/systemd/system.conf.d/90-leap.conf > /dev/null
  sudo systemctl daemon-reload
fi
sudo systemctl set-property --runtime ssh.service MemoryMin=256M
sudo systemctl set-property --runtime ascii-agent.service MemoryMin=1536M
echo -1000 | sudo tee "/proc/$(systemctl show -p MainPID --value ssh)/oom_score_adj" > /dev/null
echo -900 | sudo tee "/proc/$(systemctl show -p MainPID --value ascii-agent)/oom_score_adj" > /dev/null
[ -d $H ] || sudo mkdir $H
[ "$(stat -c %U $H)" = user ] || sudo chown user:user $H
export HOME=$H ELAN_HOME=$H/.elan CARGO_HOME=$H/.cargo RUSTUP_HOME=$H/.rustup
# libc++, which the Lake projects' C++ FFI builds with (veil's lean-cvc5: clang -stdlib=libc++), stock's builds alike;
# the VM image has none (and may have no package lists: fetched first then).
[ "$(dpkg-query -W -f='${Status}\n' libc++-18-dev libc++abi-18-dev 2> /dev/null | grep -c '^install ok installed$')" = 2 ] ||
  { { [ -n "$(ls /var/lib/apt/lists 2> /dev/null)" ] || sudo apt-get update -qq > /dev/null; } &&
    sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq libc++-18-dev libc++abi-18-dev > /dev/null; }
if [ ! -x $H/.elan/bin/elan ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none --no-modify-path
fi
[ -d $H/.elan/toolchains/$LEAN_ELAN ] || $H/.elan/bin/elan toolchain install $LEAN_TOOLCHAIN
for t in $LEAN_TOOLCHAINS; do
  [ -d $H/.elan/toolchains/leanprover--lean4---v${t#leanprover/lean4:v} ] || $H/.elan/bin/elan toolchain install $t
done
# The default for a Lean process run outside a directory with a lean-toolchain file (one Lake spawns, say). A full disk
# can leave elan's settings empty, which elan then refuses to read; it writes them anew when they are missing.
[ -s $H/.elan/settings.toml ] || rm -f $H/.elan/settings.toml
$H/.elan/bin/elan default $LEAN_TOOLCHAIN > /dev/null 2>&1
# elan's proxies (lake, lean, ...) are hard links to elan, which a Boat disk restore can lose; elan runs as any of them
# through a symlink too.
for p in lake lean leanc leanchecker leanmake leanpkg; do [ -e $H/.elan/bin/$p ] || ln -s elan $H/.elan/bin/$p; done
if [ ! -x $H/.cargo/bin/rustup ]; then
  curl -sSf https://sh.rustup.rs | sh -s -- -y -q --default-toolchain 1.100.0 --component llvm-tools --no-modify-path
fi
# Boat's own services (the fanotify watchers that feed its incremental snapshots, ariana-fswatch*, and its other
# ascii-* helpers but the agent that carries commands) keep running, which stop and resume need, on CPUs 8-15 of a
# 16-CPU VM: the measured builds run on CPUs 0-7, where the watchers took about 3% of the CPU time of a cold Veil build.
# A runtime property, applied without a restart, so that no watcher loses track of a change; every setup sets it again.
if [ "$(nproc)" -ge 16 ]; then
  for u in $(systemctl list-units --all --no-pager --plain --type=service | grep -oE '^(ariana|ascii)[^ ]*\.service' | grep -vx 'ascii-agent\.service'); do
    sudo systemctl set-property --runtime "$u" AllowedCPUs=8-15 || true
  done
fi
# The clone remote-run, probes and sessions push revisions into: one made shallow (the saved snapshot's) takes a push
# that moves its shallow boundary.
[ ! -d $H/code/leap/.git ] || git -C $H/code/leap config receive.shallowUpdate true
mkdir -p $H/.local/remote-bin $H/code/leap-scratch
# Lake's artifact cache of the kernel's proof builds (LAKE_CACHE_DIR=$H/.cache/rk-lake on the host): a snapshot drops
# ~/.cache, so it lives in $H/rk-lake.
mkdir -p $H/.cache $H/rk-lake
ln -sfn $H/rk-lake $H/.cache/rk-lake
# leap-elab's own cache (~/.cache/leap: native objects, the interpreter's prepared code, the startup caches, the
# projects' dependency snapshots and kernel images) is the VM's and is made again when missing. It stays in ~/.cache,
# which the VM's snapshots leave out, so that their capture, which reads the files written since the last one, never
# reads what one build wrote while another is measured: the pages it read would be charged to it, not to the build.
# Nothing of it lives outside ~/.cache: the link to $H/leap-cache that held it, with the projects' caches of the
# binaries that kept them in ~/code/leap-scratch/build-cache, goes while no other job runs and no leap-elab does (one
# may be reading them; a worker's own VM runs its jobs outside the slots); until then it stays.
if [ -L $H/.cache/leap ]; then
  [ "$(readlink $H/.cache/leap)" = $H/leap-cache ] || { echo "vm-setup: $H/.cache/leap links to $(readlink $H/.cache/leap), not $H/leap-cache" >&2; exit 1; }
  if [ "${BUSY:-0}" != 1 ] && ! pgrep -x leap-elab > /dev/null; then
    rm -f $H/.cache/leap
    rm -rf $H/leap-cache $H/code/leap-scratch/build-cache
  fi
fi
mkdir -p $H/.cache/leap
# The measured builds' cargo targets (validation's and the bisection probes' trees link leap/target to
# ~/.cache/cargo-target/{validate,probe}, lib.sh's vm_tree) stay in ~/.cache for the same reason: a capture would
# read a new binary or native library while a build is measured. Their directories in ~/code/leap-scratch go likewise.
mkdir -p $H/.cache/cargo-target
if [ "${BUSY:-0}" != 1 ] && ! pgrep -x leap-elab > /dev/null; then
  rm -rf $H/code/leap-scratch/validate-target $H/code/leap-scratch/probe-target
fi
cat > $H/.local/remote-bin/systemd-run <<'SH'
#!/usr/bin/env bash
# The host's leap.slice wrapper (systemd-run [OPTIONS] CMD...): on a VM, run CMD directly.
while [ $# -gt 0 ]; do
  case $1 in
    -p|-E|--setenv|--property|--slice|--unit|--working-directory) shift 2 ;;
    --working-directory=*) cd "${1#*=}"; shift ;;
    -*) shift ;;
    *) break ;;
  esac
done
exec "$@"
SH
cat > $H/code/leap-scratch/heavy-run <<'SH'
#!/usr/bin/env bash
# The host's heavy slot: on a VM a job has the whole machine.
exec "$@"
SH
chmod +x $H/.local/remote-bin/systemd-run $H/code/leap-scratch/heavy-run
cat > $H/.remote-env <<SH
export HOME=$H ELAN_HOME=$H/.elan CARGO_HOME=$H/.cargo RUSTUP_HOME=$H/.rustup
export PATH=$H/.local/remote-bin:$H/.elan/bin:$H/.cargo/bin:/usr/local/bin:/usr/bin:/bin
# Every build on a VM is for one target, whichever processor the VM runs on (bench/measure-build.sh sets the same).
export RUSTFLAGS=-Ctarget-cpu=x86-64-v3
SH
# A worker's own VM (OWN=1, remote-run's REMOTE_VM; marked by $H/.worker-vm) keeps its disk as the worker keeps it,
# whatever setup runs on it, a pool lease's taken before the VM went to the worker included: it gets Mathlib's builds
# below and none of the trims after them.
[ "${OWN:-0}" != 1 ] || touch $H/.worker-vm
(
  set +e
  s=$H/code/leap-scratch
  # The builds of Mathlib and its dependencies, which shared.filter leaves out (CACHED_PACKAGES): fetched with Mathlib's cache into
  # ml-check (Mathlib's checkout) when missing (a disk restore can lose hard-linked files), and linked from the three
  # projects' packages at the same revisions, so that the disk holds one copy (a symbolic link survives a restore); a
  # project package at another revision keeps a build of its own, fetched the same way.
  export PATH=$H/.elan/bin:$PATH
  # A kernel VM or a worker VM with partial shared-roots may have no ml-check.
  if [ -f "$s/ml-check/lake-manifest.json" ]; then
    ml_rev=$(git -C "$s/ml-check" rev-parse HEAD)
    if [ ! -e "$s/ml-check/.lake/build/lib/lean/Mathlib.olean" ] ||
        [ "$(cat "$s/ml-check/.lake/build/.cache-rev" 2>/dev/null)" != "$ml_rev" ]; then
      rm -rf "$s/ml-check/.lake/build" "$s/ml-check/.lake/packages"/*/.lake/build
      (cd "$s/ml-check" && lake exe cache get > /dev/null 2>&1)
      [ ! -e "$s/ml-check/.lake/build/lib/lean/Mathlib.olean" ] ||
        printf '%s\n' "$ml_rev" > "$s/ml-check/.lake/build/.cache-rev"
    fi
    for d in projects/CompPoly projects/CompStark aeneas-lib/backends/lean; do
      [ -f "$s/$d/lake-manifest.json" ] || continue
      CACHED_PACKAGES=${CACHED_PACKAGES:-} python3 - "$s/ml-check" "$s/$d" "$ml_rev" <<'PY'
import json, os, shutil, sys
ml, project, ml_rev = sys.argv[1:]
cached = set(os.environ['CACHED_PACKAGES'].split())
revs = {p['name']: p['rev'] for p in json.load(open(f'{ml}/lake-manifest.json'))['packages']}
revs['mathlib'] = ml_rev
for p in json.load(open(f'{project}/lake-manifest.json'))['packages']:
    name = p['name']
    own = f'{project}/.lake/packages/{name}/.lake/build'
    common = f'{ml}/.lake/build' if name == 'mathlib' else f'{ml}/.lake/packages/{name}/.lake/build'
    if name not in cached or revs.get(name) != p['rev'] or not os.path.isdir(common) or not os.path.isdir(os.path.dirname(own)):
        continue
    if os.path.islink(own) and os.readlink(own) == common:
        continue
    if os.path.islink(own) or os.path.isfile(own):
        os.remove(own)
    elif os.path.isdir(own):
        shutil.rmtree(own)
    os.symlink(common, own)
PY
      d_ml_rev=$(python3 -c "import json,sys; print(next((p['rev'] for p in json.load(open(sys.argv[1]))['packages'] if p['name']=='mathlib'), ''))" "$s/$d/lake-manifest.json" 2>/dev/null || true)
      d_ml_build="$s/$d/.lake/packages/mathlib/.lake/build"
      if [ ! -L "$d_ml_build" ] && { [ ! -e "$d_ml_build/lib/lean/Mathlib.olean" ] ||
          { [ -n "$d_ml_rev" ] && [ "$(cat "$d_ml_build/.cache-rev" 2>/dev/null)" != "$d_ml_rev" ]; }; }; then
        rm -rf "$d_ml_build"
        (cd "$s/$d" && lake exe cache get > /dev/null 2>&1)
        [ ! -e "$d_ml_build/lib/lean/Mathlib.olean" ] || [ -z "$d_ml_rev" ] ||
          printf '%s\n' "$d_ml_rev" > "$d_ml_build/.cache-rev"
      fi
    done
  fi
) || true
[ ! -e $H/.worker-vm ] || exit 0
# Disk, so that the shared data fits a `large` VM's 147 GB: the kernel's base files of older kernel ABIs untouched for
# a day (the gate rebuilds a missing one) and file-build cache entries untouched for two days.
(
  set +e
  s=$H/code/leap-scratch
  find $s -name '*.kernelbase' -type f -delete 2>/dev/null || true
  find $s -name '*.kernelbase-*' -type f -printf '%T@ %p\n' 2>/dev/null | sort -rn |
    awk -v old=$(( $(date +%s) - 86400 )) '{p = $2; sub(/\.kernelbase-[^\/]*$/, "", p); if (seen[p]++ && $1 < old) print $2}' | xargs -r rm -f
  find $H/.cache/leap/projects -mindepth 2 -maxdepth 2 -type d -mtime +2 -exec rm -rf {} + 2>/dev/null || true
) || true
# Disk: a job needs room (FLOOR, lib.sh's lease_min_gb: a validation lane's builds and parts take about 25 GB, a
# shared VM's slot less). Below TARGET free (45 GB, or FLOOR where a lease needs more), what is made again when missing
# goes, least recently used first, until TARGET is free (a large VM's shared data, toolchains and system leave about 50);
# what was used in the last six hours goes only while below FLOOR. On a kernel VM first Lake's cache artifacts no build
# wrote in the last six hours (rk-lake). The candidates: kernel base files (the
# gate rebuilds a missing one), leap-elab's cache files (~/.cache/leap; its native objects last, since everything else in
# it is made from them in seconds, and their compilation takes minutes), the build directories of the clone's
# worktrees (cargo's target directories and Lake's builds outside .lake/packages; the checkouts stay),
# ~/code/leap-scratch's entries outside the shared data (job outputs, which remote-run copied back to the host, and
# caches), ~/validate's outputs and this user's files in /tmp.
free_gb() { df -BG --output=avail $H | tail -1 | tr -dc 0-9; }
TARGET=$(( ${FLOOR:-35} > 45 ? ${FLOOR:-35} : 45 ))
# Dependency term indexes of the LEXIDX02 format, which older binaries write and nothing removes, outlive the
# snapshots they index (about 366 MB for each of a fixture build's); one is safe to remove while jobs run (a reader
# keeps its mapping, a miss makes it again). Later formats' publishers remove their own stale indexes.
magic=$(mktemp)
printf LEXIDX02 > $magic
find $H/.cache/leap/term-index -maxdepth 1 -type f -mmin +20 -exec cmp -s -n 8 {} $magic \; -delete 2> /dev/null || true
rm -f $magic
# Not while another slot's job runs: its build reads cache artifacts nothing pins yet.
if [ "$(free_gb)" -lt $TARGET ] && [ -d $H/rk-lake/artifacts ] && [ "${BUSY:-0}" != 1 ]; then
  # Artifacts a build wrote in the last six hours stay: it may be running.
  find $H/rk-lake/artifacts -maxdepth 1 -type f -mmin +360 -delete 2> /dev/null || true
fi
[ "$(free_gb)" -ge $TARGET ] || TARGET=$TARGET SHARED_ROOTS=${SHARED_ROOTS:-} python3 - <<'EOF' || true
import glob, os, shutil, subprocess, time
H = '/home/agent'
S = f'{H}/code/leap-scratch'
TARGET = int(os.environ['TARGET'])


def free():
    st = os.statvfs(H)
    return st.f_bavail * st.f_frsize / 2**30


def newest(p):
    try:
        t = os.lstat(p).st_mtime
    except FileNotFoundError:
        return 0
    for root, dirs, files in os.walk(p):
        for n in dirs + files:
            try:
                t = max(t, os.lstat(os.path.join(root, n)).st_mtime)
            except OSError:
                pass
    return t


cands = []  # (last use, path)


def add(p):
    # Other slots' jobs write and rename files while this runs: one gone by now is no candidate.
    try:
        st = os.lstat(p)
    except FileNotFoundError:
        return
    cands.append((max(st.st_atime, st.st_mtime), p))


PROJECTS = f'{H}/.cache/leap/projects'  # dependency snapshots and kernel images, one entry per project and inputs
# leap-elab's caches whose entries are whole directories, each made aside and renamed into place, and read as a whole:
# a program's toolchain set (resolver, term-elab, sets) and a startup cache. Each entry goes as one (a set that lost a
# file is no set, and leap-elab, finding the entry there, would not make it again); the other files go one by one.
UNITS = [f'{H}/.cache/leap/{d}' for d in ('resolver', 'term-elab', 'sets', 'startup')]
for root, dirs, files in os.walk(f'{H}/.cache/leap'):
    dirs[:] = [d for d in dirs if os.path.join(root, d) not in [PROJECTS, *UNITS]]
    for f in files:
        add(os.path.join(root, f))
for unit in UNITS:
    if os.path.isdir(unit):
        cands.extend((newest(f'{unit}/{e}'), f'{unit}/{e}') for e in os.listdir(unit))
for root, dirs, files in os.walk(S):
    dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'target')]
    for f in files:
        if '.kernelbase' in f:
            add(os.path.join(root, f))
worktrees, builds = [], {}  # a worktree's build directories: path -> its worktree
TARGETS = f'{H}/.cache/cargo-target'  # the measured builds' cargo targets, one per kind of tree
out = subprocess.run(['git', '-C', f'{H}/code/leap', 'worktree', 'list', '--porcelain'], capture_output=True, text=True).stdout
for wt in [l[len('worktree '):] for l in out.splitlines() if l.startswith('worktree ')][1:]:
    worktrees.append(wt)
    try:
        gitdir = open(f'{wt}/.git').read().split('gitdir: ', 1)[1].strip()
        used = max(os.lstat(f'{gitdir}/{f}').st_mtime for f in ('HEAD', 'index') if os.path.exists(f'{gitdir}/{f}'))
    except (OSError, IndexError, ValueError):
        continue
    # A tree whose leap/target links into ~/.cache/cargo-target (validation's, the probes') builds there.
    link = f'{wt}/leap/target'
    if os.path.islink(link) and os.path.realpath(link).startswith(TARGETS + '/'):
        cands.append((used, os.path.realpath(link)))
        builds[os.path.realpath(link)] = wt
    for root, dirs, files in os.walk(wt):
        if 'CACHEDIR.TAG' in files and os.path.basename(root) == 'target':
            cands.append((used, root))
            builds[root] = wt
            dirs[:] = []
        elif os.path.basename(root) == '.lake':
            if 'build' in dirs:
                cands.append((used, os.path.join(root, 'build')))
                builds[os.path.join(root, 'build')] = wt
            dirs[:] = []
        else:
            dirs[:] = [d for d in dirs if d != '.git']
# The kernel data (KERNEL_DATA and the kernel gate's exports, a kernel VM's seed) is not shared data and stays too.
protect = set(os.environ['SHARED_ROOTS'].split()) | {'heavy-run', 'kernel-data'}
CACHES = ('env-cache',)  # the verification board's environment snapshots, one entry per key
if os.path.isdir(PROJECTS):
    cands.extend((newest(f'{PROJECTS}/{e}'), f'{PROJECTS}/{e}') for e in os.listdir(PROJECTS))
ARENA = f'{H}/.cache/kernel-arena'  # the daily Kernel Arena run's cache (bench/kernel-arena), one entry per top-level name
if os.path.isdir(ARENA):
    cands.extend((newest(f'{ARENA}/{e}'), f'{ARENA}/{e}') for e in os.listdir(ARENA))
for n in os.listdir(S):
    p = f'{S}/{n}'
    if n in CACHES and os.path.isdir(p):
        cands.extend((newest(f'{p}/{e}'), f'{p}/{e}') for e in os.listdir(p))
    elif n not in protect and not os.path.islink(p):
        cands.append((newest(p), p))
if os.path.isdir(f'{H}/validate'):
    for n in os.listdir(f'{H}/validate'):
        p = f'{H}/validate/{n}'
        if p not in worktrees and n not in ('validate-part.sh', 'validate-builds.sh', 'vm-only.sh', 'project-set.sh', 'leap-toolchain.sh'):
            cands.append((newest(p), p))
# This user's files in /tmp unused for six hours (a job's work directories there may be in use until then).
for n in os.listdir('/tmp'):
    p = f'/tmp/{n}'
    try:
        if os.lstat(p).st_uid == os.getuid() and time.time() - newest(p) > 6 * 3600:
            cands.append((newest(p), p))
    except OSError:
        pass
# Jobs' work directories under ~/scratch (mathlib-cold.sh's and the like, which a job stopped outright leaves behind)
# unused for six hours, as /tmp's.
if os.path.isdir(f'{H}/scratch'):
    for n in os.listdir(f'{H}/scratch'):
        p = f'{H}/scratch/{n}'
        try:
            if time.time() - newest(p) > 6 * 3600:
                cands.append((newest(p), p))
        except OSError:
            pass
# The candidates by what removing them costs: left-over work directories, job outputs, /tmp, ~/scratch, ~/validate and stale
# build targets first (tier 0), leap-elab's other cache files (1); kernel bases, dependency snapshots, native objects
# and the Kernel Arena run's cache (2) cost minutes of compute each time a job finds them gone. Tier 2 goes only when the disk would otherwise
# stay below what a lease needs (FLOOR), entries unused for six hours first; those used since go last, least recently
# used first, and only while no other job runs on the VM (a lease refused for want of disk costs more than the next job
# making one again). Entries of tiers 0 and 1 used in the last six hours go likewise only below the floor; while
# another job runs on the VM (BUSY, a shared VM's other slots), whose they may be, of these only the build directories
# of worktrees and leap-elab's cache files go that were last used before every other slot's lease began (its mark) and
# that no process uses now (runs in, has open or mapped), and never a leased checkout's: a shared VM serves dozens of
# checkouts a day, each with its own build and caches.
# Leap-elab's work directories stay while BUSY, and otherwise are left over.
FLOOR, RECENT = int(os.environ.get('FLOOR', 35)), 6 * 3600
busy = os.environ.get('BUSY') == '1'
# The other slots' lease marks (remote-run's): their checkouts, and since when they lease.
marks = [m for m in glob.glob(f'{H}/.remote-jobs/slot-*/lease') if not m.startswith(f"{H}/.remote-jobs/slot-{os.environ.get('SLOT', '0')}/")]
# A busy VM without marks (leases older than them) keeps everything recent.
leased_tops, since = set(), (time.time() if marks else 0)
for m in marks:
    try:
        leased_tops.add(open(m).read().strip())
        since = min(since, os.stat(m).st_mtime)
    except OSError:
        pass
running, open_files = set(), set()
for pid in filter(str.isdigit, os.listdir('/proc')):
    for link in ('cwd', 'exe'):
        try:
            t = os.readlink(f'/proc/{pid}/{link}')
        except OSError:
            continue
        running.update(w for w in worktrees if t == w or t.startswith(w + '/'))
        # A binary of a linked target runs for the tree that links it.
        running.update(w for b, w in builds.items() if b.startswith(TARGETS + '/') and (t == b or t.startswith(b + '/')))
    # The files processes have open or mapped (a job's leap-elab maps its caches).
    try:
        open_files.update(os.readlink(f'/proc/{pid}/fd/{fd}') for fd in os.listdir(f'/proc/{pid}/fd'))
        open_files.update(l.split(None, 5)[5].strip() for l in open(f'/proc/{pid}/maps') if len(l.split(None, 5)) == 6)
    except OSError:
        pass
OBJECTS, WORK = f'{H}/.cache/leap/native/objects/', f'{H}/.cache/leap/native/work/'


def in_use(p):
    """Whether a process has p, or a file in the directory p, open or mapped."""
    return p in open_files or any(f.startswith(p + '/') for f in open_files)


def tier(p):
    if '.kernelbase' in p or p.startswith(OBJECTS) or p.startswith(PROJECTS + '/') or p.startswith(ARENA + '/') or \
            any(p.startswith(f'{S}/{c}/') for c in CACHES):
        return 2
    if p.startswith(f'{H}/.cache/leap/') and not p.startswith(WORK):
        return 1
    return 0


before, removed, now = free(), 0, time.time()
passes = [(TARGET, (0, 1), False), (FLOOR, (2,), False), (FLOOR, (0, 1), True)] + ([] if busy else [(FLOOR, (2,), True)])
for target, tiers, recent in passes:
    for t, p in sorted(cands, key=lambda c: (tier(c[1]), not c[1].startswith(WORK), c[0])):
        if free() >= target:
            break
        if tier(p) not in tiers or not os.path.lexists(p):
            continue
        # While other jobs run, of what they may be using only the builds of worktrees no process runs in go, and
        # leap-elab's cache files (the term index, prepared code; one set per binary, which dozens of checkouts a day
        # multiply) that no process has open or mapped.
        if busy and recent and not (t < since and not in_use(p) and builds.get(p) not in leased_tops and
                                    builds.get(p) not in running and (p in builds or tier(p) == 1)):
            continue
        # Work directories are left over unless a job runs; otherwise an entry goes in its pass by its last use.
        if not (p.startswith(WORK) and not busy) and (now - t < RECENT) != recent:
            continue
        if os.path.isdir(p) and not os.path.islink(p):
            shutil.rmtree(p, ignore_errors=True)
        else:
            try:
                os.remove(p)
            except OSError:
                pass
        removed += 1
print(f'disk: {before:.0f} GB free; removed the {removed} least recently used of {len(cands)} rebuildable entries; {free():.0f} GB free')
EOF
