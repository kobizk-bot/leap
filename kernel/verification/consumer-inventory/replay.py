"""Replay the three consumer targets of a release's unwrapped Cargo build as compiler data."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import tomllib
import subprocess

TARGETS = {"leap-elab": ("leap_elab", "src/main.rs", "bin"),
           "leap-elab-lib": ("leap_elab", "src/lib.rs", "lib"),
           "leap-launch": ("leap_launch", "src/bin/leap-launch.rs", "bin")}
REVISION = "0ef1bc386059596dada8fb65b50425aab2ea637a"
BUILD_ENV_KEYS = {
    "KERNEL_BASE_ABI", "LEAN_TOOLCHAIN", "LEAN_VERSION", "LEAN_VERSION_MAJOR", "LEAN_VERSION_MINOR",
    "LEAN_VERSION_PATCH", "LEAN_ELAN", "LEAN_GITHASH", "LEAP_META_KEY", "LEAP_BUILD_ID",
    "LEAP_IMAGE_CACHE_ID", "LEAP_VERSION", "LEAP_COMMIT",
}



def checksum(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def commands(log):
    result = {}
    support = {}
    for line in log.read_text().splitlines():
        if line.lstrip().startswith("Fresh "):
            raise ValueError("the Cargo build reused previously compiled crates")
        match = re.fullmatch(r"\s*Running `(.*)`", line)
        if not match:
            continue
        argv = shlex.split(match[1])
        if "--crate-name" not in argv:
            continue
        name = argv[argv.index("--crate-name") + 1]
        if name in {"leap_kernel", "lean_rt"}:
            if name.replace("_", "-") in support or Path(argv[0]).name != "rustc":
                raise ValueError(f"{name}: expected one unwrapped library compilation")
            support[name.replace("_", "-")] = argv
        for target, (crate, source, kind) in TARGETS.items():
            if name == crate and source in argv and argv[argv.index("--crate-type") + 1] == kind:
                if target in result or Path(argv[0]).name != "rustc":
                    raise ValueError(f"{target}: expected exactly one unwrapped compiler invocation")
                result[target] = argv
                break
        else:
            for index, value in enumerate(argv):
                if value == "--extern" and re.search(r"=([^=]*/)?libleap_kernel-",
                                                     argv[index + 1]):
                    raise ValueError(f"unobserved crate linking the kernel: {name}")
    if support.keys() != {"leap-kernel", "lean-rt"}:
        raise ValueError("the release log must include the kernel and runtime libraries")
    if result.keys() != TARGETS.keys():
        raise ValueError(f"missing release compiler targets: {TARGETS.keys() - result.keys()}")
    return {**result, **support}


def compiler_environment(argv, root, package):
    name = argv[argv.index("--crate-name") + 1]
    # Cargo 1.100 passes exactly one `extra-filename` to a library and none to a binary.
    suffixes = [arg.split("=", 1)[1] for arg in argv if arg.startswith("extra-filename=")]
    kind = argv[argv.index("--crate-type") + 1]
    if len(suffixes) != (1 if kind == "lib" else 0):
        raise ValueError(f"{name} ({kind}): unexpected extra-filename arguments {suffixes}")
    suffix = suffixes[0] if suffixes else ""
    deps = Path(argv[argv.index("--out-dir") + 1])
    dep_info = deps / f"{name}{suffix}.d"
    env = {"CARGO_MANIFEST_DIR": str(root)}
    # Cargo's build script output records the exact values rustc received for env!().
    # Retain only public build identity settings in the audit record.
    # Cargo 1.100's build directory: build/PACKAGE/HASH/{out,run}, a build script's output in run/stdout.
    if deps.name != "out" or deps.parent.parent.name != package or deps.parent.parent.parent.name != "build":
        raise ValueError(f"{name}: output directory {deps} is not build/{package}/HASH/out")
    scripts = list(deps.parent.parent.glob("*/run/stdout"))
    if len(scripts) != (root / "build.rs").exists():
        raise ValueError(f"{package}: {len(scripts)} build-script results for {root}")
    for line in (scripts[0].read_text().splitlines() if scripts else ()):
        if line.startswith(("cargo:rustc-env=", "cargo::rustc-env=")):
            key, value = line.split("rustc-env=", 1)[1].split("=", 1)
            if key not in BUILD_ENV_KEYS:
                raise ValueError(f"unclassified build-script setting for rustc: {key}")
            env[key] = value
    if scripts:
        env["OUT_DIR"] = str(scripts[0].parent.parent / "out")
    for line in dep_info.read_text().splitlines():
        if line.startswith("# env-dep:"):
            key, sep, value = line.removeprefix("# env-dep:").partition("=")
            if (sep and env.get(key) != value) or (not sep and key in env):
                raise ValueError(f"compiler environment differs from dependency info for {key}")
    return env


def run(elab, log, deployed, output, driver):
    invocations = commands(log)
    compilers = {argv[0] for argv in invocations.values()}
    if len(compilers) != 1:
        raise ValueError("release targets used different compiler executables")
    compiler, = compilers
    version = subprocess.check_output([compiler, "-vV"], text=True)
    if f"commit-hash: {REVISION}\n" not in version:
        raise ValueError("observer needs the release rustc-dev revision it was built against")
    toolchain = Path(subprocess.check_output([compiler, "--print", "sysroot"], text=True).strip())
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=elab, text=True).strip()

    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("the build checkout has modified tracked files")
    def write_json(path, value):
        path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

    metadata = {
        "rustc": version, "cargoLogSha256": checksum(log),
        "sourceCommit": git("rev-parse", "HEAD"),
        "kernelTree": git("rev-parse", "HEAD:kernel/src"),
        "manifestSha256": checksum(elab / "Cargo.toml"),
        "lockSha256": checksum(elab / "Cargo.lock"),
        "profile": tomllib.loads((elab / "Cargo.toml").read_text())["profile"],
        "directory": str(elab), "binaries": {},
    }
    for target in ("leap-elab", "leap-launch"):
        local = elab / "target/measure" / target
        expected = checksum(deployed / target)
        if checksum(local) != expected:
            raise ValueError(f"the normal Cargo output differs from deployed {target}")
        notes = subprocess.check_output(["readelf", "-n", local], text=True)
        build_id, = re.findall(r"Build ID: ([0-9a-f]+)", notes)
        metadata["binaries"][target] = {
            "sha256": expected, "size": local.stat().st_size, "buildId": build_id,
        }
    output.mkdir()
    write_json(output / "build.json", metadata)
    for target, argv in invocations.items():
        package = target if target in {"leap-kernel", "lean-rt"} else "leap-elab"
        manifest_dir = {"leap-kernel": elab.parent / "kernel", "lean-rt": elab / "lean-rt",
                        "leap-elab": elab}[package]
        local = output / target
        local.mkdir()
        write_json(local / "argv.json", argv)
        settings = compiler_environment(argv, manifest_dir, package)
        write_json(local / "build-env.json", settings)
        cfg = {key: os.environ[key] for key in ("HOME", "PATH")}
        cfg.update(settings)
        cfg["LD_LIBRARY_PATH"] = str(toolchain / "lib")
        cfg["LEAP_TYPED_EDGES"] = str(local / "typed.tsv")
        cfg["LEAP_CALL_DETAILS"] = str(local / "details.tsv")
        cfg["LEAP_MONO_EDGES"] = str(local / "mono.tsv")
        flags = subprocess.check_output([*argv, "--print", "cfg"], cwd=elab, env=cfg, text=True)
        (local / "target.cfg").write_text(flags)
        with (local / "observer.log").open("w") as stream:
            subprocess.run([driver, *argv], cwd=elab, env=cfg,
                           stdout=stream, stderr=subprocess.STDOUT, check=True)
        for file in ("mono.tsv", "typed.tsv"):
            if not (local / file).stat().st_size:
                raise ValueError(f"missing {target} {file}")
    for name in ("leap-elab", "leap-launch"):
        if checksum(elab / "target/measure" / name) != metadata["binaries"][name]["sha256"]:
            raise ValueError(f"{name} changed during replay")
    (output / "complete").write_text("three consumer targets, the kernel and its consuming runtime\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("elab", "log", "deployed", "output", "driver"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    run(**vars(parser.parse_args()))
