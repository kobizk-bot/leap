"""Check the stamped x86-64 reserve witnesses against the linked map model."""
from pathlib import Path
import os
import subprocess
import json
import resource

ROOT = Path(__file__).resolve().parents[2]
MODEL = "std.collections.hash.map.HashMap.reserve"
MAX = 2**64 - 1
CASES = {0, 8, 2**59, MAX}
SITES = {
    "name_intern": ("env.NameKey", "U32", 1, MAX // 54 // 24, 40),
    "name_map": ("alloc.sync.Arc Str", "U32", 1, MAX // 54 // 24, 24),
    "decls": ("U32", "alloc.sync.Arc env.Decl", 0, MAX // 54 // 128, 16),
}
CLASSES = {"Ok", "AllocError", "CapacityOverflow"}
REPLY = {"Ok": "ok m", "CapacityOverflow": "fail .maximumSizeExceeded"}
PRELUDE = "import Kernel.FunsExternal\nopen Aeneas Aeneas.Std Result Kernel\n"


# The shipped kernel's and the extraction's arithmetic (translate.sh): debug assertions and overflow checks off.
RELEASE_ENV = {**os.environ, "CARGO_ENCODED_RUSTFLAGS": "-Cdebug-assertions=no\x1f-Coverflow-checks=no"}

def measure(output):
    """Probe the real local tables in an isolated copy of the stamped source."""
    from external_values.stamped import stamped_kernel
    here = Path(__file__).parent
    with stamped_kernel() as kernel:
        with (kernel / "src/storage.rs").open("a") as source:
            source.write("\n" + (here / "capacity-access.rs").read_text())
        (kernel / "examples/capacity_probe.rs").write_text((here / "capacity.rs").read_text())
        build = subprocess.run(["rustup", "run", "nightly-2026-09-17", "cargo", "build", "--locked", "--release", "--example",
                                "capacity_probe", "--message-format=json-render-diagnostics"],
                               cwd=kernel, stdout=subprocess.PIPE, text=True, env=RELEASE_ENV, check=True)
        executables = [item["executable"] for line in build.stdout.splitlines()
                       if (item := json.loads(line)).get("executable") and item["target"]["name"] == "capacity_probe"]
        if len(executables) != 1:
            raise ValueError(f"expected one capacity probe executable, got {executables}")
        run_probe(executables[0], kernel, output)


def run_probe(executable, kernel, output):
    def bound_address_space():
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
    with (output / "capacity-rust.log").open("w") as log:
        print("RLIMIT_AS=2147483648", file=log, flush=True)
        subprocess.run([executable], cwd=kernel, preexec_fn=bound_address_space, stdout=log,
                       stderr=subprocess.STDOUT, check=True)


def admitted(rust, linked):
    if rust not in CLASSES or linked not in REPLY:
        raise ValueError(f"unknown reserve outcome {rust}/{linked}")
    return linked == "Ok" or rust == "CapacityOverflow"


def read_rust(log):
    generic = {}
    sites = {}
    for line in log.splitlines():
        fields = line.split("\t")
        if fields[0] == "class":
            _, raw, reply = fields
            n = int(raw)
            if n in generic or reply not in CLASSES:
                raise ValueError(f"invalid or duplicate Rust case {fields}")
            generic[n] = reply
        elif fields[0] == "site":
            _, label, length, additional, size, reply = fields
            if label in sites or label not in SITES or reply not in CLASSES:
                raise ValueError(f"invalid or duplicate site {fields}")
            if tuple(map(int, (length, additional, size))) != SITES[label][2:]:
                raise ValueError(f"unexpected measured layout or request {fields}")
            sites[label] = reply
    if generic.keys() != CASES or sites.keys() != SITES.keys():
        raise ValueError("incomplete reserve measurement")
    if generic[0] != "Ok" or generic[8] != "Ok" or generic[2**59] != "CapacityOverflow" or generic[MAX] != "CapacityOverflow":
        raise ValueError(f"pinned Rust generic witnesses changed: {generic}")
    return generic, sites


def equation(fn, key, value, length, n, size, reply):
    return f"""example {{S A H : Type}} (eqK : core.cmp.Eq ({key})) (hashK : core.hash.Hash ({key}))
    (build : core.hash.BuildHasher S H) (m : std.collections.hash.map.HashMap ({key}) ({value}) S A)
    (card : m.contents.entries.length = {length})
    (abi : core.mem.size_of (({key}) × ({value})) = ok {size}#usize) (arch : System.Platform.numBits = 64) :
    {fn} eqK hashK build m (UScalar.mk (BitVec.ofNat _ {n})) = {REPLY[reply]} := by
  simp only [{fn}, abi, bind_ok, card, Usize.max, Usize.numBits, UScalarTy.numBits, UScalar.val,
    BitVec.toNat_ofNat, arch, show ({size}#usize).bv.toNat = {size} from rfl]
  norm_num
"""


def check_lean(output, stem, source):
    file = output / (stem + ".lean")
    file.write_text(source)
    with (output / (stem + ".log")).open("w") as log:
        subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(file)], cwd=ROOT, stdout=log,
                       stderr=subprocess.STDOUT, check=True)


def check(output):
    generic, sites = read_rust((output / "capacity-rust.log").read_text())
    # Lean verifies each named class for every related map with the measured cardinality and size.
    # An unexpected class fails elaboration of its equation.
    linked = {0: "Ok", 8: "Ok", 2**59: "Ok", MAX: "CapacityOverflow"}
    rows = []
    equations = []
    for n, rust in sorted(generic.items()):
        equations.append(equation(MODEL, "U32", "U32", 0, n, 8, linked[n]))
        rows.append((f"empty-u32/{n}", rust, linked[n]))
    for site, (key, value, length, n, size) in SITES.items():
        equations.append(equation(MODEL, key, value, length, n, size, "Ok"))
        if sites[site] == "CapacityOverflow":
            raise ValueError(f"capacity overflow in the fresh reader at {site}")
        rows.append((site, sites[site], "Ok"))
    check_lean(output, "LinkedClasses", PRELUDE + "\n".join(equations))
    raw = (ROOT / "models/KernelModel/Collections.lean").read_text()
    start = raw.index("def " + MODEL + "\n")
    body = raw[start:raw.index("\n@[rust_fun", start)]
    condition = "if needed ≤ isizeMax ∧"
    if body.count(condition) != 1:
        raise ValueError("the reserve mutation must change one guard")
    mutant = body.replace(MODEL, "mutantReserve", 1).replace(condition, "if additional.val ≠ 8 ∧ needed ≤ isizeMax ∧")
    check_lean(output, "MutantClasses", PRELUDE + "\nopen Aeneas.Std.Error\nnoncomputable " + mutant
               + "\n" + equation("mutantReserve", "U32", "U32", 0, 8, 8, "CapacityOverflow"))
    if admitted(generic[8], "CapacityOverflow"):
        raise ValueError("the relation accepted a mutant that refused an observed Rust return")
    with (output / "reserve-classes.tsv").open("w") as report:
        print("case\trust\tlinked\texact\tinclusion", file=report)
        for label, rust, lean in rows:
            print(label, rust, lean, rust == lean, admitted(rust, lean), sep="\t", file=report)
            if not admitted(rust, lean):
                raise ValueError(f"reserve correspondence failed for {label}")
        print("mutant/8", generic[8], "CapacityOverflow", False, False, sep="\t", file=report)
    print("Capacity boundaries probed: HashMap.reserve, Vec.reserve, SmallVec.with_capacity, String.with_capacity.")
    print("Unprobed: heap exhaustion in normal runs, near-limit existing Vec capacity, and allocation boundaries for clone, collect, format, push and BigUint arithmetic.")
