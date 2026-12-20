#!/usr/bin/env python3
"""Build pinned dependency packages and their importers on our own import outputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCRATCH = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_version  # noqa: E402
LEAN = lean_version.LEAN
CORE = {'init': 'Init', 'std': 'Std', 'lean': 'Lean', 'lake': 'Lake'}
# The first name components of each core package's modules: Lean's include the `LeanExport` library (which Lake's CLI
# uses), and Lake's its executable's root module `LakeMain`.
CORE_ROOTS = {'init': {'Init'}, 'std': {'Std'}, 'lean': {'Lean', 'LeanExport'}, 'lake': {'Lake', 'LakeMain'}}
CORE_MODULE_ROOTS = set().union(*CORE_ROOTS.values())
# Init, Std, Lean and Lake sources come from the toolchain itself.
CORE_PACKAGES = {'init': LEAN.parent.parent / 'src/lean', 'std': LEAN.parent.parent / 'src/lean',
                 'lean': LEAN.parent.parent / 'src/lean', 'lake': LEAN.parent.parent / 'src/lean/lake'}
LIBRARIES = {'batteries': 'Batteries', 'Qq': 'Qq', 'aesop': 'Aesop', 'plausible': 'Plausible',
             'Cli': 'Cli', 'importGraph': 'ImportGraph', 'LeanSearchClient': 'LeanSearchClient',
             'proofwidgets': 'ProofWidgets', 'mathlib': 'Mathlib'}
PROJECTS = {'comppoly': SCRATCH / 'projects/CompPoly', 'compstark': SCRATCH / 'projects/CompStark',
            'aeneas': SCRATCH / 'aeneas-lib/backends/lean', 'strata': SCRATCH / 'projects/Strata', 'veil': SCRATCH / 'projects/veil'}
# The projects whose own packages are a part of their own (P-deps), over another part's set: CompStark's over Mathlib's,
# Strata's and Veil's (no Mathlib among them) over our own Lean core's toolchain set.
OWN_PACKAGES = ('compstark', 'strata', 'veil')
PACKAGES = {p: PROJECTS['comppoly'] / '.lake/packages' / p for p in LIBRARIES}
# Leap's meta layer, the LeapMeta library of leap/lean-meta: the toolchain's last part, over our own Lean core.
LEAPMETA = ROOT / 'leap/lean-meta'
SOURCES = {**PACKAGES, **PROJECTS, 'leapmeta': LEAPMETA}


def source(root, module):
    return root / (module.replace('.', '/') + '.lean')


def library_modules(package):
    """Every module of Lean core's package `package` (init, std, lean, lake), from its sources: the core parts build all
    of each, since a part above them may import any."""
    root, modules = CORE_PACKAGES[package], []
    for top in sorted(CORE_ROOTS[package]):
        modules += [top] if (root / f'{top}.lean').is_file() else []
        modules += sorted('.'.join(path.relative_to(root).with_suffix('').parts) for path in (root / top).rglob('*.lean'))
    return modules


def owns(package, root, module):
    if package in CORE and module.split('.')[0] not in CORE_ROOTS[package]:
        return False
    return source(root, module).is_file()


def run(args, env, cwd=None, stdout=None):
    print('+', ' '.join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), env=env, cwd=cwd, stdout=stdout, check=True)


def import_plan(export):
    names = (export / 'modules.txt').read_text().splitlines()
    imports = []
    for line in (export / 'imports.txt').read_text().splitlines():
        row = []
        for token in line.split():
            match = re.fullmatch(r'(\d+)([pam]*)', token)
            if match is None:
                raise ValueError(f'invalid import: {token}')
            row.append((int(match[1]), match[2]))
        imports.append(row)
    if len(names) != len(imports):
        raise ValueError('module and import counts differ')
    return names, imports


def filter_inputs(export, meta, destination, targets, include_core_bootstrap=True):
    """Keep the targets' import closure and parser bootstrap, preserving import flags and module ownership."""
    names, imports = import_plan(export)
    by_name = {name: i for i, name in enumerate(names)}
    keep = set()
    # Builtin parser initializers come from Lean's frontend even when a source imports a smaller core subset.
    todo = [by_name[name] for name in targets]
    if include_core_bootstrap:
        todo.extend(i for i, name in enumerate(names) if name.split('.')[0] in CORE_MODULE_ROOTS)
    while todo:
        i = todo.pop()
        if i in keep:
            continue
        keep.add(i)
        todo.extend(j for j, _ in imports[i])
    order = sorted(keep)
    index = {old: new for new, old in enumerate(order)}
    modules, metadata = destination / 'modules', destination / 'meta'
    modules.mkdir(parents=True)
    metadata.mkdir()
    visibility = (export / 'visibility.jsonl').read_text().splitlines()
    for new, old in enumerate(order):
        (modules / f'{new}.bin').symlink_to((export / f'{old}.bin').resolve())
        (metadata / f'{new}.jsonl').symlink_to((meta / f'{old}.jsonl').resolve())
    text = ''.join(names[i] + '\n' for i in order)
    (modules / 'modules.txt').write_text(text)
    (metadata / 'modules.txt').write_text(text)
    (metadata / 'head.jsonl').symlink_to((meta / 'head.jsonl').resolve())
    (modules / 'imports.txt').write_text(''.join(' '.join(str(index[j]) + flags for j, flags in imports[i]) + '\n' for i in order))
    (modules / 'visibility.jsonl').write_text(''.join(visibility[i] + '\n' for i in order))
    return [names[i] for i in order], [[(index[j], flags) for j, flags in imports[i]] for i in order]


def build_key(cmd, deps):
    """What a module's result depends on besides its own source: the elaborator binary, the checkout's revision and
    uncommitted changes (the meta layer's sources among them) and the dependency set."""
    digest = hashlib.sha256()
    with open(cmd[0], 'rb') as binary:
        for chunk in iter(lambda: binary.read(1 << 20), b''):
            digest.update(chunk)
    for args in (['rev-parse', 'HEAD'], ['diff', 'HEAD']):
        digest.update(subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, check=True).stdout)
    digest.update(str(deps).encode())
    return digest.hexdigest()


def passed(row):
    """Whether a module checkpoint holds a module built on its own imports and compatible with stock."""
    return row['status'] == 'built' and row.get('compatible') is True and not row.get('standIn') and not row.get('onStandIns')


def prune_checkpoints(checkpoints, key):
    """Remove the checkpoints a build with inputs `key` must not reuse: those without a status, those whose artifact
    is gone, and, when the store was made with other inputs, those of modules that did not pass."""
    checkpoints.mkdir(parents=True, exist_ok=True)
    same = (checkpoints / 'key').is_file() and (checkpoints / 'key').read_text() == key
    for entry in checkpoints.iterdir():
        if not entry.name.isdecimal():
            continue
        status = entry / 'status.json'
        row = json.loads(status.read_text()) if status.is_file() else None
        if row is None or (row['status'] == 'built' or row.get('standIn') is True) and not (
                checkpoints / 'artifacts' / f"{row.get('artifact')}.oleap").is_file() or not same and not passed(row):
            shutil.rmtree(entry)
    (checkpoints / 'key').write_text(key)


def measured(cmd, measure, attempt):
    """cmd, alone in a measured cgroup (bench/measured.sh, into MEASURE-ATTEMPT.*) when the build is measured."""
    return cmd if measure is None else [HERE.parent / 'measured.sh', f'{measure}-{attempt}', *cmd]


def checkpointed_build(cmd, env, build, names, owners, first, deps, measure):
    """Run the native build against one module checkpoint store: in lanes, each module in a process of its own forked
    from the zygote, which holds the modules the lanes published. The build's modules have checkpoint indices from
    `first`, the number of its dependency set's modules it loads. A checkpoint is reused when the build's inputs are the
    ones it was made with (a run resumed after its VM was lost); otherwise only the modules that passed are, so that a
    rebuild after a fix builds again every module that failed, stood in or was built on a stand-in, rather than report
    its old result. A build that ends abnormally is resumed once from the checkpoints."""
    checkpoints = Path(env['LEAP_BUILD_CHECKPOINTS'])
    prune_checkpoints(checkpoints, build_key(cmd, deps))
    modules = [name for name in names if name in owners]
    start = time.monotonic()
    for attempt in range(2):
        print(f'Building {len(modules)} modules in lanes', flush=True)
        job = subprocess.Popen(list(map(str, measured(cmd, measure, attempt))), env=env)
        completed = -1
        while job.poll() is None:
            count = sum(entry.name.isdecimal() for entry in checkpoints.iterdir())
            if count != completed:
                print(f'{count}/{len(modules)} modules checkpointed after {time.monotonic() - start:.0f}s', flush=True)
                completed = count
            try:
                job.wait(timeout=30)
            except subprocess.TimeoutExpired:
                pass
        if job.returncode == 0:
            break
        if attempt:
            raise RuntimeError(f'build exited {job.returncode} after resuming from checkpoints')
        print(f'Build exited {job.returncode}; resuming from checkpoints', flush=True)

    with (build / 'status.jsonl').open('w') as status:
        for index, module in enumerate(modules, first):
            row = (checkpoints / str(index) / 'status.json').read_text()
            if json.loads(row)['module'] != module:
                raise ValueError(f'checkpoint {index} does not match {module}')
            status.write(row)
    print(f'{len(modules)}/{len(modules)} modules checkpointed after {time.monotonic() - start:.0f}s', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path, help='new output directory')
    parser.add_argument('project', choices=['toolchain', 'core', *CORE, 'small', *LIBRARIES, *PROJECTS,
                                            *(p + '-deps' for p in OWN_PACKAGES), 'leapmeta'])
    parser.add_argument('modules', nargs='*', help='focused modules; mathlib defaults to the three projects\' union import closure')
    parser.add_argument('--deps', type=Path, help='the dependency set the build imports (a part\'s OUT/set); toolchain and core take none')
    parser.add_argument('--parser-bootstrap', type=Path, help='the bootstrap dependency set for building Lean core')
    parser.add_argument('--producer', type=Path, default=ROOT / 'leap/target/release/leap-elab',
                        help='the leap-elab that builds: a refresh of the toolchain set LEAP_TOOLCHAIN names runs the build of the '
                             'revision that set\'s LeapMeta is of, whose runtime calls that LeapMeta (deps/leap\'s leapmeta-revision)')
    parser.add_argument('--term-elab', type=Path, default=ROOT / 'bench/term-elab/TermElab.lean',
                        help='the TermElab.lean used to export stock comparison metadata: a refresh with an older --producer '
                             'passes that producer\'s own TermElab.lean so the oracle matches the record kinds the producer knows')
    parser.add_argument('--measure', type=Path,
                        help='measure the leap-elab build alone (bench/measured.sh), into PREFIX-K.{peak,pss,wall}, K each run '
                             'of it (a build resumed from its checkpoints runs twice); the steps before it (stock\'s parser '
                             'export) stay outside')
    args = parser.parse_intermixed_args()
    out = args.out.resolve()
    term_elab = args.term_elab.resolve()
    out.mkdir(parents=True, exist_ok=True)
    inputs = out / 'inputs'
    inputs.mkdir()  # Refuse to mix an existing plan or partial build with a new build.
    env = dict(os.environ)
    env['PATH'] = str(LEAN.parent) + ':' + env['PATH']
    is_core = args.project in ('toolchain', 'core') or args.project in CORE
    if not is_core and args.project not in ('leapmeta', 'compstark-deps') and args.project not in PROJECTS:
        env['LEAN_PATH'] = (SCRATCH / 'verif-elab/comppoly-env/lean-path.txt').read_text().strip()
    exporter = ROOT / 'bench/term-elab/export/.lake/build/bin/leapexport'
    run([LEAN.parent / 'lake', 'build', '-q'], env, ROOT / 'bench/term-elab/export')
    if (args.deps is None) != (args.project in ('toolchain', 'core', 'init', 'std')):
        raise ValueError('the toolchain and Lean core\'s Init and Std build without a dependency set; every other part takes one (--deps)')
    # The dependency set's modules are the build's dependencies, though their source is in a checkout here too.
    in_set = set() if args.deps is None else set(
        line.split(' ')[0] for line in (args.deps / 'modules.txt').read_text().splitlines())
    sources = CORE_PACKAGES if is_core else SOURCES
    parser_bootstrap = None
    if is_core:
        env['LEAN_PATH'] = str(LEAN.parent.parent / 'lib/lean')
        # The lean part builds all of Lean and Lake (projects import Lake: Aeneas's closure has Lake.Util.String); the
        # toolchain part stands in all four, stock's, as Lake builds projects over the toolchain's prebuilt modules.
        libraries = {'toolchain': ['init', 'std', 'lean', 'lake'], 'core': ['init', 'std'], 'lean': ['lean', 'lake']}.get(args.project, [args.project])
        targets = args.modules or [m for package in libraries for m in library_modules(package)
                                   # Lean core's libraries, not its executables' main modules (each declares `main`).
                                   if m.split('.')[0] not in ('LeanExport', 'LakeMain')]
        stock = inputs / 'stock'
        stock.mkdir()
        export, meta = stock / 'modules', stock / 'meta'
        run([exporter, f'--modules={export}', 'Lean', *targets], env)
        run([LEAN, '--run', term_elab, 'meta', meta, 'Lean', *targets], env)
        if args.project != 'toolchain':
            parser_bootstrap = args.parser_bootstrap or Path(env.get('LEAP_TOOLCHAIN', SCRATCH / 'deps/ours'))
    elif args.project.removesuffix('-deps') in OWN_PACKAGES and args.project.endswith('-deps'):
        # A project's own packages (CompStark's CompPoly, VCVio, Arklib and the rest; Strata's and Veil's), from its
        # checkout's, over the set given: those already in it (the Mathlib CompStark shares with the other projects)
        # are not built again.
        project = args.project.removesuffix('-deps')
        envdir = SCRATCH / f'verif-elab/{project}-env'
        export, meta = envdir / 'modules', envdir / 'meta'
        env['LEAN_PATH'] = (envdir / 'lean-path.txt').read_text().strip()
        packages = PROJECTS[project] / '.lake/packages'
        sources = {p.name: p for p in sorted(packages.iterdir()) if p.is_dir()}
        targets = [m for m in (export / 'modules.txt').read_text().splitlines()
                   if m not in in_set and any(owns(p, root, m) for p, root in sources.items())]
    elif args.project in PROJECTS:
        envdir = SCRATCH / f'verif-elab/{args.project}-env'
        export, meta = envdir / 'modules', envdir / 'meta'
        env['LEAN_PATH'] = (envdir / 'lean-path.txt').read_text().strip()
        targets = args.modules or [m for m in (export / 'modules.txt').read_text().splitlines()
                                   if source(PROJECTS[args.project], m).is_file()]
    elif args.project == 'leapmeta':
        # Stock's build of the library is the comparison oracle, as for the packages.
        env['LEAN_PATH'] = str(LEAN.parent.parent / 'lib/lean') + ':' + str(LEAPMETA / '.lake/build/lib/lean')
        run([LEAN.parent / 'lake', 'build', '-q', 'LeapMeta'], env, LEAPMETA)
        targets = args.modules or ['LeapMeta']
        stock = inputs / 'stock'
        stock.mkdir()
        export, meta = stock / 'modules', stock / 'meta'
        run([exporter, f'--modules={export}', 'Lean', *targets], env, LEAPMETA)
        run([LEAN, '--run', term_elab, 'meta', meta, 'Lean', *targets], env, LEAPMETA)
    elif args.project == 'mathlib':
        export, meta = SCRATCH / 'term-elab/mathlib-modules', SCRATCH / 'term-elab/meta'
        if args.modules:
            targets = args.modules
        else:
            # Every module of the projects' import closures that Mathlib's closure has: the projects import modules of
            # Mathlib's own dependencies (Batteries, …) that Mathlib does not.
            union = set()
            for p in PROJECTS:
                union.update((SCRATCH / f'verif-elab/{p}-env/modules/modules.txt').read_text().splitlines())
            targets = [m for m in (export / 'modules.txt').read_text().splitlines() if m in union and m not in in_set]
    else:
        packages = [p for p in LIBRARIES if p != 'mathlib'] if args.project == 'small' else [args.project]
        # Default Lean libraries, excluding test, demo and executable targets.
        targets = args.modules or [LIBRARIES[p] for p in packages]
        # Stock artifacts are the comparison oracle, never the source of successful module outputs.
        run([LEAN.parent / 'lake', 'build', *('+' + m + ':olean' for m in targets)], env, PROJECTS['comppoly'])
        stock = inputs / 'stock'
        stock.mkdir()
        export, meta = stock / 'modules', stock / 'meta'
        run([exporter, f'--modules={export}', 'Lean', *targets], env, PROJECTS['comppoly'])
        run([LEAN, '--run', term_elab, 'meta', meta, 'Lean', *targets], env, PROJECTS['comppoly'])
    names, imports = filter_inputs(export, meta, inputs, targets, include_core_bootstrap=not is_core)
    owners = {}
    checkout = inputs / 'source'
    checkout.mkdir()
    for name in names:
        providers = [p for p, root in sources.items() if owns(p, root, name) and name not in in_set]
        if len(providers) > 1:
            raise ValueError(f'ambiguous source module {name}: {providers}')
        if providers:
            package = providers[0]
            owners[name] = package
            path = source(checkout, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to(source(sources[package], name))
    external = sorted({names[j] for i, name in enumerate(names) if name in owners
                       for j, _ in imports[i] if names[j] not in owners})
    unexpected = [m for m in external if m not in in_set]
    if unexpected:
        raise ValueError(f'imports neither built here nor in the dependency set: {unexpected}')
    (inputs / 'external-roots.txt').write_text(''.join(m + '\n' for m in external))
    (inputs / 'owners.json').write_text(json.dumps(owners) + '\n')
    (inputs / 'expected-modules.txt').write_text(''.join(m + '\n' for m in names if m in owners))
    (inputs / 'lean-path.txt').write_text(env['LEAN_PATH'] + '\n')
    run([LEAN, '--run', HERE / 'ParseExport.lean', inputs / 'parse.jsonl', *targets], env)
    env['LEAP_LEAN_PATH'] = env['LEAN_PATH'] + ':' + str(ROOT / 'leap/lean-meta/.lake/build/lib/lean')
    env['LEAP_EQUIV_STOCK_VARIANTS'] = str(HERE / 'stock_variants')
    build = out / 'build'
    if args.deps is None:
        # Lean core's first modules import nothing: the empty set, with the toolchain's builtin entries and parser state.
        deps = inputs / 'deps'
        run([args.producer, 'deps-empty', inputs / 'meta' / 'head.jsonl', inputs / 'parse.jsonl', deps], env)
    else:
        deps = args.deps.resolve()
    build_cmd = [args.producer, 'build', checkout, deps, inputs / 'modules', inputs / 'meta',
                 inputs / 'parse.jsonl', build]
    if parser_bootstrap is not None:
        build_cmd.extend(['--parser-bootstrap', parser_bootstrap])
    if not is_core and args.project != 'leapmeta':
        # LeapMeta has no custom Lake options (leap/lean-meta/lakefile.toml) and leap-seed.sh builds it before
        # LeapMeta exists in LEAP_TOOLCHAIN, so resolving LakeOptions would be circular.
        workspace = PROJECTS.get(args.project.removesuffix('-deps'), PROJECTS['comppoly'])
        build_cmd.extend(['--lake-workspace', workspace])
    if args.project == 'toolchain':
        build_cmd.append('--toolchain')
    build_cmd.extend(targets)
    try:
        if 'LEAP_BUILD_CHECKPOINTS' in env:
            # The build loads the set's modules its export lists (`DependencySet::within`), its first indices.
            listed = set((inputs / 'modules' / 'modules.txt').read_text().splitlines())
            loaded = [line.split(' ')[0] for line in (deps / 'modules.txt').read_text().splitlines()]
            checkpointed_build(build_cmd, env, build, names, owners, sum(m in listed for m in loaded), deps, args.measure)
        else:
            run(measured(build_cmd, args.measure, 0), env)
    finally:
        if (build / 'status.jsonl').exists():
            by_package = {}
            for line in (build / 'status.jsonl').read_text().splitlines():
                row = json.loads(line)
                package = owners[row['module']]
                by_package.setdefault(package, []).append(line)
            for package, lines in by_package.items():
                destination = out / 'packages' / package
                destination.mkdir(parents=True, exist_ok=True)
                (destination / 'status.jsonl').write_text('\n'.join(lines) + '\n')
                for line in lines:
                    module = json.loads(line)['module']
                    for suffix in ('.bin', '.jsonl', '.diff.json', '.messages'):
                        artifact = build / (module + suffix)
                        link = destination / artifact.name
                        if artifact.is_file() and not link.exists():
                            link.symlink_to(artifact)
            expected = set(owners)
            actual = [json.loads(line)['module'] for line in (build / 'status.jsonl').read_text().splitlines()]
            summary = {'complete': len(actual) == len(set(actual)) and set(actual) == expected,
                       'expected': len(expected), 'recorded': len(actual)}
            records = [json.loads(line) for line in (build / 'status.jsonl').read_text().splitlines()]
            summary['compatibleOnOwnImports'] = sum(r['status'] == 'built' and r.get('compatible', False)
                                                    and not r['onStandIns'] for r in records)
            (out / 'summary.json').write_text(json.dumps(summary) + '\n')
            if summary['complete']:
                # The dependency set of the parts above this one: its own and this build's modules.
                run([args.producer, 'deps-set', build, deps, out / 'set'], env)
            # The shared build owns every module artifact; package columns retain the original rows.
            print(f"Compatible modules built on own imports: {summary['compatibleOnOwnImports']} / {summary['expected']} (including dependencies)", flush=True)
            run([sys.executable, HERE / 'board.py', out / 'packages', SCRATCH / 'baseline-run/out'], env)


if __name__ == '__main__':
    main()
