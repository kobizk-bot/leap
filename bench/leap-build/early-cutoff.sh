#!/usr/bin/env bash
# End-to-end verification of `leap build` incremental caching and `module` early cutoff:
# - Proof-body / comment / private-helper edits keeping `pub_hash` unchanged hit cache for downstream `module` files.
# - Soundness: `import all`, `sorry` (public axioms), `@[expose]` def edits, non-`module` files, legacy consumers,
#   and transitive `meta` IR rebuild downstream importers from source.
# - Caller environment isolation without leaking env into cache files, plus low-limit parity.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/remote/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }

work=$(mktemp -d)
cleanup() {
  python3 - "$work/home/.cache/leap" "$work/clean-home/.cache/leap" <<'CLEAN' || true
import os, signal, sys, time
cache_dirs = {os.path.realpath(p) for p in sys.argv[1:] if os.path.exists(p)}
if not cache_dirs:
    sys.exit(0)
def find_all():
    pids = []
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        pid = int(entry)
        try:
            argv = open(f"/proc/{pid}/cmdline", "rb").read().split(b"\x00")
            if len(argv) >= 2 and argv[1] == b"build-daemon" and os.path.realpath(os.readlink(f"/proc/{pid}/cwd")) in cache_dirs:
                pids.append(pid)
        except OSError:
            pass
    return pids
pids = find_all()
for pid in pids:
    try:
        os.kill(pid, signal.SIGTERM)
    except OSError:
        pass
deadline = time.monotonic() + 2.0
while time.monotonic() < deadline and find_all():
    time.sleep(0.05)
for pid in find_all():
    try:
        os.kill(pid, signal.SIGKILL)
    except OSError:
        pass
CLEAN
  rm -rf "$work"
}
trap cleanup EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base.$$" && mv -T "$base.$$" "$base"

proj=$work/proj
mkdir -p "$proj/Proj"
cp "$here/root/lean-toolchain" "$proj/lean-toolchain"
cat > "$proj/lakefile.lean" <<'EOF'
import Lake
open Lake DSL

package proj

@[default_target]
lean_lib Proj where
  globs := #[.submodules `Proj]
EOF

python3 - "$leap" "$proj" <<'PY'
import json, os, subprocess, sys

leap, proj = sys.argv[1], sys.argv[2]

def write(rel, text):
    with open(os.path.join(proj, rel), "w") as f:
        f.write(text)

write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42
@[expose] public def mod4Val : Nat := 40

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")

for i in range(1, 11):
    prev = f"public import Proj.Mod{i-1}\n" if i > 1 and i % 5 != 1 else ""
    extra = "public theorem mod4_only : mod4Val = 40 := rfl\n" if i == 4 else ""
    write(f"Proj/Mod{i}.lean", f"""module
public import Proj.Hub
{prev}
public theorem mod{i}_thm (n : Nat) : n + 0 = n := mainThm n
public theorem mod{i}_check : transparentVal = 42 := rfl
{extra}""")

write("Proj/AllUser.lean", """module
import all Proj.Hub

theorem all_uses_unexposed : exposedVal = 10 := rfl
""")

write("Proj/Plain.lean", "theorem plainThm : 1 + 1 = 2 := rfl\n")
write("Proj/PlainUser.lean", "import Proj.Plain\ntheorem plainUserThm : 1 + 1 = 2 := plainThm\n")

# Legacy consumer transitively seeing private imports of a `module` file.
write("Proj/PrivHelper.lean", "module\n@[expose] public def privNum : Nat := 1\n")
write("Proj/PrivWrap.lean", "module\nimport Proj.PrivHelper\npublic def wrapDummy : Nat := 0\n")
write("Proj/LegacyConsumer.lean", "import Proj.PrivWrap\ntheorem legacy_check : privNum = 1 := rfl\n")

# Transitive comptime IR through private imports and `public meta` reexports.
write("Proj/MetaHelper.lean", "module\npublic def mh (x : Nat) : Nat := x + 1\n")
write("Proj/MetaWrap.lean", "module\nimport Proj.MetaHelper\npublic def mf (x : Nat) : Nat := mh x\n")
write("Proj/MetaConsumer.lean", "module\nmeta import Proj.MetaWrap\n#eval mf 1\n")
write("Proj/MetaReexport.lean", "module\npublic meta import Proj.MetaWrap\n")
write("Proj/MetaTransConsumer.lean", "module\nimport Proj.MetaReexport\n#eval mf 1\n")

# Caller environment isolation across warm daemon requests.
write("Proj/EnvCheck.lean", """import Lean
open Lean Elab Command
-- rev 1
run_cmd do
  let v := (← IO.getEnv "LEAP_TEST_COLOR").getD "none"
  logInfo m!"COLOR={v}"
""")

# Effective kernel limits during Subcase 2b: uniform low limit rechecks under recorded limit;
# scoped per-declaration overrides fall back to full source elaboration.
write("Proj/LowLimit.lean", """module
public import Proj.Hub

set_option maxRecDepth 64
public theorem low_limit_thm (n : Nat) : n + 0 = n := mainThm n
""")
write("Proj/ScopedLimit.lean", """module
public import Proj.Hub

public def scopedDefault : Nat := 1
set_option maxHeartbeats 50000 in
public theorem scopedTight (n : Nat) : n + 0 = n := mainThm n
""")

cache_dir = os.path.realpath(os.path.join(os.environ["HOME"], ".cache/leap"))

def find_daemon_pids():
    matching = {}
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        pid = int(entry)
        try:
            argv = open(f"/proc/{pid}/cmdline", "rb").read().split(b"\x00")
            if len(argv) < 2 or argv[1] != b"build-daemon":
                continue
            if os.path.realpath(os.readlink(f"/proc/{pid}/cwd")) != cache_dir:
                continue
            ppid = 0
            for line in open(f"/proc/{pid}/status"):
                if line.startswith("PPid:"):
                    ppid = int(line.split()[1])
                    break
            matching[pid] = ppid
        except OSError:
            continue
    # Root `BuildDaemon` processes (excluding forked `PrefixHolder` children whose ppid is also in `matching`).
    return sorted(pid for pid, ppid in matching.items() if ppid not in matching)

def messages_of(mod):
    p = os.path.join(proj, ".lake/leap/build", f"{mod}.messages")
    return open(p).read() if os.path.exists(p) else ""

def build(label, expect_ok=True, env_overrides=None, env_unset=()):
    env = os.environ.copy()
    for k in env_unset:
        env.pop(k, None)
    if env_overrides:
        env.update(env_overrides)
    p = subprocess.run(["leap", "build"], executable=leap, cwd=proj, env=env, capture_output=True, text=True)
    if expect_ok and p.returncode != 0:
        sys.stderr.write(f"early-cutoff: {label} failed ({p.returncode})\n{p.stdout}\n{p.stderr}\n")
        sys.exit(1)
    if not expect_ok and p.returncode == 0:
        sys.stderr.write(f"early-cutoff: {label} unexpectedly succeeded\n{p.stdout}\n")
        sys.exit(1)
    rows = {}
    with open(os.path.join(proj, ".lake/leap/build/status.jsonl")) as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                rows[r["module"]] = r
    return rows

# 1. Cold build (with LEAP_TEST_COLOR=red)
r1 = build("initial build", env_overrides={"LEAP_TEST_COLOR": "red"})
hub_pub = r1["Proj.Hub"]["selfDigests"][0]
assert "COLOR=red" in messages_of("Proj.EnvCheck"), f"expected COLOR=red, got: {messages_of('Proj.EnvCheck')!r}"
assert "2" in messages_of("Proj.MetaConsumer"), f"expected 2, got: {messages_of('Proj.MetaConsumer')!r}"
assert "2" in messages_of("Proj.MetaTransConsumer"), f"expected 2, got: {messages_of('Proj.MetaTransConsumer')!r}"
assert find_daemon_pids() == [], f"no resident build-daemon expected, found {find_daemon_pids()}"

# 2. No-op build must be 100% cached
r_noop = build("no-op build")
assert all(r.get("cached") is True for r in r_noop.values()), "no-op build should be fully cached"

# 3. Proof-body edit + comment shifting DeclRanges (pub_hash unchanged)
write("Proj/Hub.lean", """module

-- Shift all declaration ranges down by two lines.
-- Second comment line.

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42
@[expose] public def mod4Val : Nat := 40

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")
r2a = build("proof-body + comment edit")
assert r2a["Proj.Hub"]["selfDigests"][0] == hub_pub
assert not r2a["Proj.Hub"].get("cached")
assert not r2a["Proj.AllUser"].get("cached"), "import all must rebuild from source"
for i in range(1, 11):
    assert r2a[f"Proj.Mod{i}"].get("cached") is True, f"Proj.Mod{i} should hit interface cache: {r2a[f'Proj.Mod{i}']}"

# 4. Private theorem added (changes kernel section, keeps pub_hash)
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42
@[expose] public def mod4Val : Nat := 40

private theorem privHelper : 3 + 3 = 6 := rfl
def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by
  have h : n + 0 = n := Nat.add_zero n
  exact h

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")
r2b = build("private theorem edit")
assert r2b["Proj.Hub"]["selfDigests"][0] == hub_pub
assert not r2b["Proj.AllUser"].get("cached"), "import all must rebuild from source"
for i in range(1, 11):
    row = r2b[f"Proj.Mod{i}"]
    assert row.get("cached") is True, f"Proj.Mod{i} should hit interface cache: {row}"

# 5. Soundness: introducing sorry changes exportedAxiomsExt -> invalidates downstream modules
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42
@[expose] public def mod4Val : Nat := 40

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by sorry

public theorem secondThm : 2 + 2 = 4 := by rfl
""")
r_sorry = build("sorry invalidation")
assert r_sorry["Proj.Hub"]["selfDigests"][0] != hub_pub
for i in range(1, 11):
    assert not r_sorry[f"Proj.Mod{i}"].get("cached"), f"Proj.Mod{i} must rebuild after sorry"

# 6. Soundness: changing @[expose] def invalidates and fails downstream modules
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 99
@[expose] public def mod4Val : Nat := 40

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by rfl
""")
r_exp = build("@[expose] invalidation", expect_ok=False)
assert r_exp["Proj.Mod1"]["status"] == "failed"

# 6b. Per-build kernel trust isolation via ForkProxy: fail Mod4 (begun without commit), then revert Hub with a comment
# shift so Mod4 repacks inline (`cutoff: true`) and simultaneously edit downstream Mod5 to replay Mod4 in the same holder.
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42
@[expose] public def mod4Val : Nat := 99

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by rfl
""")
r_mod4_fail = build("fail Mod4 only", expect_ok=False)
assert r_mod4_fail["Proj.Mod3"]["status"] == "built", f"Mod3 should succeed before Mod4 fails: {r_mod4_fail['Proj.Mod3']}"
assert r_mod4_fail["Proj.Mod4"]["status"] == "failed", f"Mod4 should fail: {r_mod4_fail['Proj.Mod4']}"

# 7. Revert Hub (matching Step 4's kernel section + comment shift) and edit downstream Mod5 on the same holder.
write("Proj/Hub.lean", """module

-- Revert comment shift so Hub produces a fresh artifact hash while keeping Step 4's publicHash and kernelHash.
public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42
@[expose] public def mod4Val : Nat := 40

private theorem privHelper : 3 + 3 = 6 := rfl
def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by
  have h : n + 0 = n := Nat.add_zero n
  exact h

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")
write("Proj/Mod5.lean", """module
public import Proj.Hub
public import Proj.Mod4

public theorem mod5_thm (n : Nat) : n + 0 = n := mainThm n
public theorem mod5_check : transparentVal = 42 := rfl
public theorem mod5_after_repack : 1 + 1 = 2 := rfl
""")
r_rev = build("revert Hub + interface repack Mod4 + replay Mod5")
assert r_rev["Proj.Hub"]["selfDigests"][0] == hub_pub
assert r_rev["Proj.Mod4"].get("cached") is True, f"Mod4 must hit interface cache after revert: {r_rev['Proj.Mod4']}"
assert r_rev["Proj.Mod5"]["status"] == "built" and not r_rev["Proj.Mod5"].get("cached"), f"Mod5 must build from source over repacked Mod4: {r_rev['Proj.Mod5']}"

# 8. Soundness: non-module file edit must rebuild downstream importer
write("Proj/Plain.lean", "theorem plainThm : 1 + 1 = 2 := by have h : 1 + 1 = 2 := rfl; exact h\n")
r_plain = build("non-module rebuild")
assert not r_plain["Proj.PlainUser"].get("cached"), "non-module importer must rebuild"

# 9. Soundness: legacy consumer importing a `module` sees its private imports transitively
write("Proj/PrivHelper.lean", "module\n@[expose] public def privNum : Nat := 2\n")
r_legacy = build("legacy consumer invalidation", expect_ok=False)
assert r_legacy["Proj.LegacyConsumer"]["status"] == "failed", f"legacy consumer must fail after private import edit: {r_legacy['Proj.LegacyConsumer']}"
write("Proj/PrivHelper.lean", "module\n@[expose] public def privNum : Nat := 1\n")
build("revert PrivHelper.lean")

# 10. Soundness: transitive meta IR through private imports and `public meta` reexports
write("Proj/MetaHelper.lean", "module\npublic def mh (x : Nat) : Nat := x + 10\n")
r_meta = build("meta IR invalidation")
assert not r_meta["Proj.MetaConsumer"].get("cached"), "meta import consumer must rebuild when private helper IR changes"
assert not r_meta["Proj.MetaTransConsumer"].get("cached"), "public meta reexport consumer must rebuild when private helper IR changes"
assert "11" in messages_of("Proj.MetaConsumer") and "2" not in messages_of("Proj.MetaConsumer"), f"unexpected MetaConsumer messages: {messages_of('Proj.MetaConsumer')!r}"
assert "11" in messages_of("Proj.MetaTransConsumer") and "2" not in messages_of("Proj.MetaTransConsumer"), f"unexpected MetaTransConsumer messages: {messages_of('Proj.MetaTransConsumer')!r}"

# 11. Caller environment isolation (`red` -> `blue` -> unset) without persisting/logging caller env
write("Proj/EnvCheck.lean", """import Lean
open Lean Elab Command
-- rev 2
run_cmd do
  let v := (← IO.getEnv "LEAP_TEST_COLOR").getD "none"
  logInfo m!"COLOR={v}"
""")
r_blue = build("env sync blue", env_overrides={"LEAP_TEST_COLOR": "blue", "LEAP_TEST_SECRET": "sentinel-not-logged-42"})
assert not r_blue["Proj.EnvCheck"].get("cached"), "edited EnvCheck must elaborate"
msg_blue = messages_of("Proj.EnvCheck")
assert "COLOR=blue" in msg_blue and "COLOR=red" not in msg_blue, f"expected COLOR=blue, got: {msg_blue!r}"
for scan_root in (cache_dir, os.path.join(proj, ".lake/leap")):
    for root_dir, _, files in os.walk(scan_root):
        for fname in files:
            fpath = os.path.join(root_dir, fname)
            try:
                if b"sentinel-not-logged-42" in open(fpath, "rb").read():
                    raise AssertionError(f"caller env leaked into {fpath}")
            except OSError:
                pass

write("Proj/EnvCheck.lean", """import Lean
open Lean Elab Command
-- rev 3
run_cmd do
  let v := (← IO.getEnv "LEAP_TEST_COLOR").getD "none"
  logInfo m!"COLOR={v}"
""")
r_unset = build("env sync unset", env_unset=("LEAP_TEST_COLOR", "LEAP_TEST_SECRET"))
assert not r_unset["Proj.EnvCheck"].get("cached"), "edited EnvCheck must elaborate"
msg_unset = messages_of("Proj.EnvCheck")
assert "COLOR=none" in msg_unset and "COLOR=blue" not in msg_unset and "COLOR=red" not in msg_unset, f"expected COLOR=none, got: {msg_unset!r}"

# 12. Alternating LEAP_ELAB_SYNC and LEAP_BUILD_CACHE works cleanly
write("Proj/EnvCheck.lean", """import Lean
open Lean Elab Command
-- rev 4
run_cmd do
  let v := (← IO.getEnv "LEAP_TEST_COLOR").getD "none"
  logInfo m!"COLOR={v}"
""")
build("LEAP_ELAB_SYNC=1", env_overrides={"LEAP_ELAB_SYNC": "1"}, env_unset=("LEAP_TEST_COLOR",))

alt_bc = os.path.join(os.path.dirname(proj), "alt-build-cache")
os.makedirs(alt_bc, exist_ok=True)
write("Proj/EnvCheck.lean", """import Lean
open Lean Elab Command
-- rev 5
run_cmd do
  let v := (← IO.getEnv "LEAP_TEST_COLOR").getD "none"
  logInfo m!"COLOR={v}"
""")
build("LEAP_BUILD_CACHE alt", env_overrides={"LEAP_BUILD_CACHE": alt_bc}, env_unset=("LEAP_ELAB_SYNC", "LEAP_TEST_COLOR"))
assert find_daemon_pids() == [], f"no resident build-daemon expected, found {find_daemon_pids()}"

# 13. Low-limit clean vs incremental parity: a failing maxRecDepth module must fail identically in clean and incremental builds.
deep_succ = "Nat.succ (" * 48 + "0" + ")" * 48
write("Proj/TooDeep.lean", f"""module
public import Proj.Hub

set_option maxRecDepth 1
public def tooDeep : Nat := {deep_succ}
""")
r_inc_fail = build("low-limit incremental failure", expect_ok=False, env_unset=("LEAP_ELAB_SYNC", "LEAP_BUILD_CACHE", "LEAP_TEST_COLOR"))
assert r_inc_fail["Proj.TooDeep"]["status"] == "failed", f"expected TooDeep failure incrementally: {r_inc_fail['Proj.TooDeep']}"
clean_home = os.path.join(os.path.dirname(proj), "clean-home")
os.makedirs(os.path.join(clean_home, ".cache/leap/toolchains"), exist_ok=True)
tc_src = os.readlink(os.path.join(cache_dir, "toolchains", os.listdir(os.path.join(cache_dir, "toolchains"))[0]))
tc_name = os.listdir(os.path.join(cache_dir, "toolchains"))[0]
os.symlink(tc_src, os.path.join(clean_home, ".cache/leap/toolchains", tc_name))
r_clean_fail = build("low-limit clean failure", expect_ok=False, env_overrides={"HOME": clean_home}, env_unset=("LEAP_ELAB_SYNC", "LEAP_BUILD_CACHE", "LEAP_TEST_COLOR"))
assert r_clean_fail["Proj.TooDeep"]["status"] == "failed", f"expected TooDeep failure cleanly: {r_clean_fail['Proj.TooDeep']}"
assert r_clean_fail["Proj.LowLimit"]["status"] == "built" and r_clean_fail["Proj.ScopedLimit"]["status"] == "built"

print("leap-build early-cutoff: pass")
PY
