"""Generate fixtures once per set of inputs. Publish only complete directories."""
import hashlib
from pathlib import Path
import tempfile

from exporter import LEGACY_PIN, LEGACY_TOOLCHAIN, PIN, export

KERNEL = Path(__file__).resolve().parents[2]
CACHE = KERNEL / "target" / "fixtures"


def generate(root: Path):
    import small
    import verification

    # Native authorization checks the equation schemas of every binary operation.
    operations = "add sub mul pow div mod gcd beq ble land lor xor shiftLeft shiftRight"
    tests = root / "tests"
    tests.mkdir()
    (tests / "nat-init.ndjson").write_bytes(
        export("Init", ["Nat." + op for op in operations.split()])
    )
    slices = tests / "slices"
    slices.mkdir()
    for module, name in (("Trace", "trace_chain"), ("Borrow", "borrow_eq_one_iff"),
                         ("Enumeration", "resolve_max_zero"), ("Probe", "probeAfterMiss"),
                         ("Probe", "probeRepeatedHead"), ("Tail", "tailEq")):
        source = KERNEL / "tests" / "slices" / (module + ".lean")
        (slices / (name + ".ndjson")).write_bytes(export(source, [name]))
    gate = KERNEL / "tests" / "lean-deviations" / "Gate.lean"
    # Stock Lean 4.37 no longer unfolds opaque theorem major premises for Acc.rec iota, so Gate.lean's
    # historical 4.35/4.36 deviation fixture must be exported with the 4.36 pin.
    (tests / "opaque-theorem-major.ndjson").write_bytes(
        export(gate, ["Issue.gateT"], toolchain=LEGACY_TOOLCHAIN)
    )
    nat_alias = KERNEL / "tests" / "lean-deviations" / "NatAlias.lean"
    (tests / "nat-alias-conversion.ndjson").write_bytes(export(nat_alias, ["t"], toolchain=LEGACY_TOOLCHAIN))
    nat_big_alias = KERNEL / "tests" / "lean-deviations" / "NatBigAlias.lean"
    (tests / "nat-big-alias-conversion.ndjson").write_bytes(
        export(nat_big_alias, ["t"], toolchain=LEGACY_TOOLCHAIN, env={"LEAN_NAT_MAX_SIZE": "268435456"})
    )
    small.generate(root)
    verification.generate(root)


def cache():
    digest = hashlib.sha256()
    repo = KERNEL.parent
    inputs = [PIN, LEGACY_PIN, *(KERNEL / "tests").rglob("*.lean"), *(KERNEL / "tests/fixtures").glob("*.py")]
    for path in sorted(inputs):
        digest.update(str(path.relative_to(repo)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return CACHE / digest.hexdigest()


def fixtures():
    destination = cache()
    if not destination.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            root = Path(tmp) / "inputs"
            root.mkdir()
            generate(root)
            try:
                root.rename(destination)
            except OSError:
                if not destination.is_dir():
                    raise
    return destination


if __name__ == "__main__":
    print(fixtures())
