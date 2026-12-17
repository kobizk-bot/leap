#!/usr/bin/env python3
"""Lean 4.35's own tests (the piles README.md lists, of the pinned source ~/code/leap-scratch/lean4-src) through stock
Lean and through leap-elab.

`run.py prepare` makes the shared inputs, ~/code/leap-scratch/lean-tests/inputs (PREP): stock's results (each file once
under `perf stat`: exit, output, pass, instructions), and for the files stock passes, each file's import header built
by stock (stock's reference for the module: stock writes no .olean for a file with errors, and only our messages and
status are read) and stock's exports of Init, Std, Lean and those headers. They depend on the toolchain, the pinned
tests and the exporter (PREP/key.json), not on the commit; run it under shared-write. `run.py exports STAGE` makes only
the exports again, from the headers already in PREP, into STAGE (a remote-run job; what `land` runs when the export
identity changes, before it takes the write lock), and `run.py exchange STAGE` puts them in PREP's place (under it).

`run.py build OUT K/N [PILE/NAME.lean...]` builds shard K of N of those files (of the files named, if any) with this
checkout's leap-elab into OUT/ours-K.jsonl: each file a project module `PILE.NAME` of a checkout of links to the test
files, in a `leap-elab build` of its own (Lean runs each file in a process of its own; tests declare the same names). Our output is Lean's rendering of our messages (an
info message's text alone, a warning or error as `printMessageEndPos` prints it, `FILE:LINE:COL[-LINE:COL]:
SEVERITY[(ERROR NAME)]: TEXT`), our exit status 1 when the build
failed the module or logged an error.

A test passes as Lean's test runner has it (the pile's run_test.sh): its output, with `?m.N` suffixes, reference URLs
and measurements normalized, equals FILE.out.expected (or is empty without one, or is not checked with
FILE.out.ignored), and the exit status is the pile's. Lean runs as the runner runs it, in the pile's directory, with
the runner's options; with `--root=..` for the piles in tests/, so the file is module `PILE.NAME` (private names follow
it). Ours is also scored ignoring end positions."""
import errno, hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile
from typing import NamedTuple
from threading import Lock
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCRATCH = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
SRC = SCRATCH / 'lean4-src'
sys.path.insert(0, str(HERE.parent))
import lean_version  # noqa: E402
TOOLCHAIN = lean_version.LEAN.parent.parent
LEAN, LIB = TOOLCHAIN / 'bin/lean', TOOLCHAIN / 'lib/lean'
class Pile(NamedTuple):
    """A test pile, as Lean's test suite registers it (tests/CMakeLists.txt's `add_test_pile`) and its run_test.sh runs
    it: its directory in the source; the exit status its files expect; the options the runner gives them (stock gets them
    as `-D` flags, our build as the test checkout's Lake options, lakefile.toml); whether the runner passes `--root=..`;
    and whether a file's test is its `main`'s run (compile, compile_bench: the binary `lean --c` and `leanc` make, then
    `lean --run`, each with the shell arguments, exit status and environment of the file's `.init.sh`, its output
    checked), rather than its elaboration's messages. A pile of `cases` (docparse: `*.txt`) has one program,
    `run_test.lean` (PROGRAM), and a test per case file: `lean --run run_test.lean CASE`, its output checked. A pile of
    `packages` (pkg) has a Lake package per directory, its test the package's own run_test.sh: Lake builds and runs it
    (`leap` as `lake`, for ours)."""
    path: str
    exit: int
    options: dict
    root: bool
    runs: bool
    cases: str | None = None
    packages: bool = False


COMMON = {'printMessageEndPos': True, 'linter.all': False, 'Elab.inServer': True}
ELAB = {**COMMON, 'compiler.postponeCompile': False}
# `lean --c` takes `compiler.postponeCompile`, `lean --run` `linter.all`; our build elaborates once with both.
RUN = {'compiler.postponeCompile': False, 'linter.all': False}
PILES = {
    'elab': Pile('tests/elab', 0, ELAB, True, False),
    'elab_fail': Pile('tests/elab_fail', 1, COMMON, True, False),
    'elab_bench': Pile('tests/elab_bench', 0, ELAB, True, False),
    # Run without `--root`: stock's module is the file's stem, ours `doc_examples.NAME`; their outputs show neither.
    'doc_examples': Pile('doc/examples', 0, {'linter.all': False}, False, False),
    'compile': Pile('tests/compile', 0, RUN, False, True),
    'compile_bench': Pile('tests/compile_bench', 0, RUN, False, True),
    'docparse': Pile('tests/docparse', 0, {'linter.all': False}, False, True, '*.txt'),
    'pkg': Pile('tests/pkg', 0, {}, False, True, packages=True),
}
# The packages of tests/pkg the lane leaves out, with the reason (README.md).
PKG_EXCLUDED = {
    'mod_clash': 'tests Lake\'s dependency resolution', 'ver_clash': 'tests Lake\'s dependency resolution',
    'def_clash': 'a workspace of several packages, which the lane builds one package at a time',
    'rebuild': 'tests Lake\'s rebuild detection', 'setup': 'tests `lean --setup`', 'path with spaces': 'tests Lake on paths',
    'con-leche': 'an external kernel checker', 'con-ron': 'an external kernel checker', 'lean4lean': 'an external kernel checker',
    'nanoda': 'an external kernel checker', 'leanchecker': 'the leanchecker tool',
    'user_plugin': 'a native plugin loaded into `lean`',
    'signal': 'excluded by Lean\'s suite (flaky)', 'test_extern': 'excluded by Lean\'s suite (flaky)',
    'user_ext': 'excluded by Lean\'s suite (nondeterministic)',
}
# A case pile's program.
PROGRAM = 'run_test'
DIRS = {d: p.exit for d, p in PILES.items()}
# The runtime's environment variables a run pile's `.init.sh` sets.
RUN_ENV = ('LEAN_ABORT_ON_NONLINEAR', 'LEAN_STACK_SIZE_KB')


def pile_dir(d):
    return SRC / PILES[d].path


def test_file(d, name):
    """Test NAME's file in pile `d`: a package pile's package directory, a case pile's case file NAME, else NAME.lean."""
    return pile_dir(d) / (name if PILES[d].cases or PILES[d].packages else f'{name}.lean')


def test_rel(d, name):
    """A test as the lane names it (passes.txt, deviations.tsv, `run.py build`'s files): PILE/FILE."""
    return f'{d}/{test_file(d, name).name}'


def module_name(d, name):
    """The module a test builds: a case pile's program, else the file's."""
    return PROGRAM if PILES[d].cases else name


def flags(d):
    return [f'-D{k}={str(v).lower()}' for k, v in PILES[d].options.items()]


def lakefile():
    """The test checkout's lakefile.toml: a library per pile, with the runner's options for its files."""
    out = ['name = "leanTests"']
    for d, pile in PILES.items():
        if pile.packages:
            continue
        opts = pile.options
        # Bare dotted keys: Lake reads `linter.all` as the option's hierarchical name (a quoted key is one component).
        table = ', '.join(f'{k} = {str(v).lower()}' for k, v in opts.items())
        out += ['', '[[lean_lib]]', f'name = "{d}"', f'globs = ["{d}.+"]', f'leanOptions = {{{table}}}']
    return '\n'.join(out) + '\n'
# The directories of tests/ the lane leaves out, with the reason (README.md).
SKIPPED_DIRS = {
    'server': 'the language server', 'server_interactive': 'the language server',
    'lake': 'Lake\'s own test suite', 'misc': 'the `lean` executable\'s command line',
    'misc_dir': 'a native plugin, a C program on lean.h and the language server',
    'bench': 'benchmarks', 'lake_bench': 'benchmarks', 'misc_bench': 'benchmarks',
    'elabissues': 'not part of the test suite', 'ir': 'not part of the test suite', 'lean': 'not part of the test suite',
    'playground': 'not part of the test suite', 'simpperf': 'not part of the test suite',
}
BUILDS = 6
HEADER = re.compile(r'\s*(--.*)?$|\s*(module|prelude)\s*$|\s*(public\s+)?(meta\s+)?import\s')


def normalize(out):
    out = re.sub(r'(\?(\w|_\w+))\.[0-9]+', r'\1', out)
    out = re.sub(r'https://lean-lang\.org/doc/reference/(v?[0-9.]+(-rc[0-9]+)?|latest)', 'REFERENCE', out)
    out = re.sub(r'^measurement: (\S+) \S+( \S+)?$', r'measurement: \1 ...', out, flags=re.M)
    return out.replace('\r\n', '\n')


def expected(path):
    if Path(f'{path}.out.ignored').exists():
        return None
    p = Path(f'{path}.out.expected')
    if not p.exists():
        return ''
    # Bytes as written: a lone `\r` of a program's output stays (Python's universal newlines would make it `\n`).
    with open(p, newline='') as f:
        return f.read().replace('\r\n', '\n')


GUARD_FAILED = '❌️ Docstring on `#guard_msgs` does not match generated message:'


def without_kernel_diagnostics(text):
    """Guard text (messages joined by `---`) without the `[kernel] …` section of `set_option diagnostics` output, and
    without a `[diag] Diagnostics` message left empty by that."""
    # Our kernel checks by normalization by evaluation with memoized evaluation, so it cannot reproduce Lean's lazy-delta
    # unfold counts: this section is a deliberate deviation (the kernel's goal allows it); everything else is compared.
    kept = []
    for m in text.split('\n---\n'):
        lines = [l for l in m.split('\n') if not re.match(r'\s*\[kernel\] ', l)]
        if not (len(lines) == 2 and lines[0].endswith('[diag] Diagnostics') and 'diagnostics.threshold' in lines[1]):
            kept.append('\n'.join(lines))
    return '\n---\n'.join(kept).strip()


def kernel_only_guard_failure(body):
    """The messages a `#guard_msgs` failure (its message body, with Lean's line diff) re-logged, `severity: text` each,
    when expected and generated messages agree but for the kernel's diagnostics; None otherwise."""
    if not body.startswith(GUARD_FAILED):
        return None
    diff = body[len(GUARD_FAILED):].strip('\n').split('\n')
    if not all(l[:2] in ('- ', '+ ', '  ') or l in ('-', '+', '') for l in diff):
        return None
    want = '\n'.join(l[2:] for l in diff if l[:1] in ('-', ' '))
    got = '\n'.join(l[2:] for l in diff if l[:1] in ('+', ' '))
    if without_kernel_diagnostics(want) != without_kernel_diagnostics(got):
        return None
    return [m.strip() for m in got.split('\n---\n') if m.strip()]


def rendered(name, msgs):
    """Lean's console rendering of a module's messages (an info message's text alone, a warning or error as
    `FILE:LINE:COL[-ELINE:ECOL]: SEVERITY[(NAME)]: TEXT`), normalized; whether an error remains; and the number of
    `#guard_msgs` failures dropped (kernel_only_guard_failure)."""
    # Messages: a header line `LINE:COL[-ELINE:ECOL]: SEVERITY[(NAME)]: TEXT` and the lines up to the next header;
    # lines before any header (what the module printed) stay as they are.
    parsed = []
    for line in msgs:
        mm = re.match(r'(\d+):(\d+)((?:-\d+:\d+)?): (info|warning|error)((?:\([^)]*\))?): (.*)$', line, re.S)
        if mm:
            parsed.append(list(mm.groups()))
        elif parsed:
            parsed[-1][5] += '\n' + line
        else:
            parsed.append([None, None, None, None, None, line])
    # A `#guard_msgs` that fails only on the kernel's diagnostics passes: its failure and the messages it re-logged go.
    relogged, guards = [], 0
    for p in parsed:
        if p[3] == 'error' and (r := kernel_only_guard_failure(p[5])) is not None:
            relogged += r
            p[3], guards = 'dropped', guards + 1
    text, error = [], False
    for ln, col, end, sev, kind, body in parsed:
        if sev == 'dropped':
            continue
        # In a guard's text a message is `SEVERITY: TEXT`, a trace `trace: TEXT` (an info message here).
        key = next((k for k in (f'{sev}: {body.strip()}', f'trace: {body.strip()}' if sev == 'info' else None) if k in relogged), None)
        if key:
            relogged.remove(key)
            continue
        if sev is None:
            text.append(body + '\n')
            continue
        error |= sev == 'error'
        message = body if sev == 'info' else f'{name}.lean:{ln}:{col}{end}: {sev}{kind}: {body}'
        text.append(message if message.endswith('\n') else message + '\n')
    return normalize(''.join(text)), error, guards


def without_end_positions(out):
    return re.sub(r'^(\S+?:\d+:\d+)-\d+:\d+:', r'\1:', out, flags=re.M)


def selection(files):
    """(dir, name, skip reason or None) for each test file."""
    items = []
    for d, pile in PILES.items():
        if pile.packages:
            for f in sorted(x for x in pile_dir(d).iterdir() if (x / 'run_test.sh').is_file()):
                if not files or f'{d}/{f.name}' in files:
                    items.append((d, f.name, PKG_EXCLUDED.get(f.name)))
            continue
        if pile.cases:
            for f in sorted(pile_dir(d).glob(pile.cases)):
                if not files or f'{d}/{f.name}' in files:
                    items.append((d, f.name, 'excluded from testing' if Path(f'{f}.no_test').exists() else None))
            continue
        for f in sorted(pile_dir(d).glob('*.lean')):
            rel = f'{d}/{f.name}'
            if files and rel not in files:
                continue
            why = None
            # A run pile's `.init.sh` sets the run's arguments, exit status and environment (run_settings).
            scripts = ('.no_test', '.before.sh', '.after.sh') + (() if PILES[d].runs else ('.init.sh',))
            if any(Path(f'{f}{x}').exists() for x in scripts):
                why = 'needs a setup script of its own (or is excluded from testing)'
            elif PILES[d].runs and not run_modes(f):
                why = 'neither compiled nor interpreted'
            elif '.' in f.stem:
                why = 'its name is no module name'
            else:
                imports = re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$', f.read_text(errors='replace'), re.M)
                roots = {m.split('.')[0] for line in imports for m in line.split() if not m.startswith('--')}
                if roots - {'Init', 'Std', 'Lean'}:
                    why = 'imports modules outside Init, Std and Lean'
            items.append((d, f.stem, why))
    return items


def run_modes(path):
    """The modes a run pile's file runs in (compile/run_test.sh): `compile` (the binary) and `interpret` (`lean --run`),
    each unless the file's `.no_compile` (`.no_compile_test`) or `.no_interpret` (`.no_interpret_test`) says otherwise."""
    def on(mode):
        if Path(f'{path}.do_{mode}_test').exists():
            return True
        if Path(f'{path}.no_{mode}_test').exists():
            return False
        return Path(f'{path}.do_{mode}').exists() or not Path(f'{path}.no_{mode}').exists()
    return [m for m in ('compile', 'interpret') if on(m)]


def run_settings(path):
    """A run pile file's `.init.sh`, sourced as its runner sources it for a test (not a benchmark): the run's shell
    arguments (TEST_ARGS), its expected exit status (TEST_EXIT: a number or `nonzero`, else 0) and the runtime's
    environment variables it sets (RUN_ENV)."""
    init = Path(f'{path}.init.sh')
    if not init.exists():
        return [], '0', {}
    script = ('TEST_BENCH=; source "$1" > /dev/null; printf "%s\\0" "${TEST_ARGS[@]}"; printf "\\1%s\\1" "${TEST_EXIT:-0}"; '
              + ''.join(f'printf "%s\\0" "${{{v}+set:${v}}}"; ' for v in RUN_ENV))
    out = subprocess.run(['bash', '-c', script, 'init', str(init)], capture_output=True, text=True, check=True, cwd=path.parent).stdout
    args, exit_, env = out.split('\1')
    values = env.split('\0')[:len(RUN_ENV)]
    return [a for a in args.split('\0') if a], exit_, {v: x[4:] for v, x in zip(RUN_ENV, values) if x.startswith('set:')}


def exit_matches(status, want):
    return status != 0 if want == 'nonzero' else str(status) == want


# A program run under `perf stat` exits through this wrapper: perf reports a program a signal ended as exiting with 0,
# where the shell, as Lean's test runner, sees 128 plus the signal.
EXIT_THROUGH = 'import subprocess, sys; r = subprocess.run(sys.argv[1:]); sys.exit(r.returncode if r.returncode >= 0 else 128 - r.returncode)'


def stat_run(args, cwd, env=None, stdin=None, program=False):
    """`args` run under `perf stat` in `cwd`, a test's `program` through EXIT_THROUGH: (exit status, output: standard
    output and error, instructions)."""
    fd, stat = tempfile.mkstemp(prefix='lean-tests-stat-')
    os.close(fd)
    wrapper = [sys.executable, '-I', '-c', EXIT_THROUGH] if program else []
    # Standard output and error in the order written, as the runner's `> FILE 2>&1` has them.
    proc = subprocess.Popen(['perf', 'stat', '-e', 'instructions:u', '-x,', '-o', stat, *wrapper, *map(str, args)],
                            cwd=cwd, env=env, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            start_new_session=True)
    try:
        out_bytes, _ = proc.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        os.remove(stat)
        return 124, 'timeout', None
    instr = None
    try:
        for line in open(stat):
            if 'instructions' in line:
                instr = int(line.split(',')[0])
    except (OSError, ValueError):
        pass
    os.remove(stat)
    return proc.returncode, out_bytes.decode(errors='replace'), instr


def normalize_measurements(out):
    return re.sub(r'^measurement: (\S+) \S+( \S+)?$', r'measurement: \1 ...', out, flags=re.M).replace('\r\n', '\n')


def run_stock(item):
    d, name, _ = item
    path = test_file(d, name)
    want = expected(path)
    if PILES[d].packages:
        return run_package(d, name, dict(os.environ, PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}'))
    if PILES[d].cases:
        return run_stock_case(d, name, want)
    if PILES[d].runs:
        return run_stock_main(d, name, path, want)
    root = ['--root=..'] if PILES[d].root else []
    status, out, instr = stat_run([LEAN, *root, *flags(d), f'{name}.lean'], pile_dir(d))
    out = normalize(out)
    ok = status == DIRS[d] and (want is None or out == want)
    return {'dir': d, 'name': name, 'exit': status, 'pass': ok, 'instructions': instr, 'output': out[:4000]}


def make_writable(root):
    for p in (root, *root.rglob('*')):
        if not p.is_symlink():
            os.chmod(p, p.stat().st_mode | 0o200)


def scratch_pile(d, tmp):
    """A copy of run pile `d`'s directory in `tmp`, which a run reads and writes as its directory: a program writes files
    beside it (`compact_closure`'s olean, the `incr_*` tests' sources), which must not reach the pinned source."""
    copy = Path(tmp) / d
    shutil.copytree(pile_dir(d), copy, symlinks=True)
    make_writable(copy)
    return copy


def run_stock_case(d, name, want):
    """A case pile's case as its runner runs it (docparse/run_test.sh): `lean --run` of the pile's program with
    `linter.all` off and the case file's name as its argument, in a copy of the pile's directory; it passes when its
    output equals the expected and it succeeds."""
    with tempfile.TemporaryDirectory() as tmp:
        status, out, instr = stat_run([LEAN, '-Dlinter.all=false', '--run', f'{PROGRAM}.lean', name], scratch_pile(d, tmp),
                                      None, subprocess.DEVNULL, program=True)
    ok = status == 0 and (want is None or out == want)
    return {'dir': d, 'name': name, 'exit': status, 'pass': ok, 'instructions': instr, 'output': out[:4000]}


def run_package(d, name, env):
    """Package NAME's test as Lean's suite runs a test directory (`with_env.sh` on its run_test.sh, util.sh's helpers),
    in a copy of the package, `lake` and `lean` the first on `env`'s PATH: it passes when the script succeeds."""
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / name
        shutil.copytree(pile_dir(d) / name, copy, symlinks=True)
        make_writable(copy)
        shutil.rmtree(copy / '.lake', ignore_errors=True)
        # Lean's in-tree tests/pkg/* carry relative `../../../build/release/stage*` toolchains (or none);
        # point the copied package at the v4.35.0 toolchain this lane tests.
        (copy / 'lean-toolchain').write_text(lean_version.TOOLCHAIN + '\n')
        # with_env.sh exports `$TEST_VARS`, CMake's test environment: a variable of the lane's own (an empty one would
        # make it `export`, which prints the environment).
        env = dict(env, TEST_DIR=str(SRC / 'tests'), TEST_VARS='LEAN_TESTS_LANE=1')
        status, out, instr = stat_run(['bash', SRC / 'tests/with_env.sh.in', './run_test.sh'], copy, env, subprocess.DEVNULL,
                                      program=True)
    return {'dir': d, 'name': name, 'exit': status, 'pass': status == 0, 'instructions': instr, 'output': out[-4000:]}


def run_stock_main(d, name, path, want):
    """A run pile's file as its runner runs it, in each of its modes: compiled (`lean --c` with
    `compiler.postponeCompile` off, `leanc -O3 -DNDEBUG` against the shared runtime, the binary run) and interpreted
    (`lean --run` with `linter.all` off); it passes when every mode's output equals the expected and its exit status is
    the expected. The instructions are the interpreted run's (elaboration and run, as our build's), else the compiled
    run's compilation and run."""
    args, want_exit, run_env = run_settings(path)
    env = dict(os.environ, **run_env)
    ok, instr, outs, status = True, None, [], None
    with tempfile.TemporaryDirectory() as tmp:
        cwd = scratch_pile(d, tmp)
        for mode in run_modes(path):
            if mode == 'compile':
                c, binary = Path(tmp) / f'{name}.c', Path(tmp) / f'{name}.out'
                built, log, i0 = stat_run([LEAN, f'--c={c}', '-Dcompiler.postponeCompile=false', f'{name}.lean'], cwd, env)
                if built == 0:
                    built, log2, _ = stat_run([TOOLCHAIN / 'bin/leanc', '-O3', '-DNDEBUG', '-o', binary, c, '-leanshared',
                                               '-lleanshared', f'-Wl,-rpath,{LIB}'], cwd, env)
                    log += log2
                if built != 0:
                    ok, status, outs = False, built, outs + [log]
                    continue
                status, out, i1 = stat_run([binary, *args], cwd, env, subprocess.DEVNULL, program=True)
                instr = instr if instr is not None else (i0 or 0) + (i1 or 0)
            else:
                status, out, instr = stat_run([LEAN, '-Dlinter.all=false', '--run', f'{name}.lean', *args], cwd, env,
                                              subprocess.DEVNULL, program=True)
            out = normalize_measurements(out)
            outs.append(out)
            ok &= exit_matches(status, want_exit) and (want is None or out == want)
    return {'dir': d, 'name': name, 'exit': status, 'pass': ok, 'instructions': instr, 'output': outs[-1][:4000] if outs else ''}


def header(path):
    lines, block = [], False
    for line in path.read_text(errors='replace').splitlines():
        if block:
            lines.append(line)
            block = '-/' not in line
            continue
        if line.lstrip().startswith('/-') and not line.lstrip().startswith(('/--', '/-!')):
            lines.append(line)
            block = '-/' not in line
            continue
        if not HEADER.match(line):
            break
        lines.append(line)
    return '\n'.join(lines) + '\n'


def run(args, env, **kw):
    print('+', ' '.join(map(str, args[:6])), '…' if len(args) > 6 else '', flush=True)
    return subprocess.run(list(map(str, args)), env=env, check=True, **kw)


PREP = SCRATCH / 'lean-tests/inputs'


def prepare():
    """The shared inputs (PREP): the selection, stock's results, each stock-passing test's import header built by
    stock (stock's reference for the module: stock writes no .olean for a file with errors), one module importing them
    all (the exports are made of it; the tests' names like `1058` are no identifiers, so they are quoted), and the
    exports leap-elab builds on. They depend on the toolchain, the pinned tests and the exporter, not on the commit."""
    tmp = PREP.with_name('inputs.new')
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    items = selection(set())
    (tmp / 'items.jsonl').write_text(''.join(json.dumps({'dir': d, 'name': n, 'skipped': w}) + '\n' for d, n, w in items))
    (tmp / 'skipped-dirs.json').write_text(json.dumps(SKIPPED_DIRS) + '\n')
    todo = [i for i in items if i[2] is None]
    print(f'{len(todo)} tests to run, {len(items) - len(todo)} skipped', flush=True)
    with ThreadPoolExecutor(os.cpu_count()) as ex:
        stock = list(ex.map(run_stock, todo))
    (tmp / 'stock.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in stock))
    print(f'stock passes {sum(r["pass"] for r in stock)} of {len(stock)}', flush=True)
    # The modules the passing tests build: a case pile's program once. A package builds with no stock input.
    passing = list(dict.fromkeys((r['dir'], module_name(r['dir'], r['name'])) for r in stock
                                 if r['pass'] and not PILES[r['dir']].packages))
    ph, phb, inputs = tmp / 'header', tmp / 'header-build', tmp / 'inputs'
    for d, name in passing:
        for base in (ph, phb):
            (base / d).mkdir(parents=True, exist_ok=True)
        (ph / d / f'{name}.lean').write_text(header(pile_dir(d) / f'{name}.lean'))
    env = dict(os.environ, LEAN_PATH=f'{phb}:{LIB}', PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}')

    def compile_header(dn):
        d, name = dn
        r = subprocess.run([str(LEAN), '-R', str(ph), '-o', str(phb / d / f'{name}.olean'), str(ph / d / f'{name}.lean')],
                           env=env, capture_output=True)
        return dn, r.returncode == 0
    with ThreadPoolExecutor(os.cpu_count()) as ex:
        built = dict(ex.map(compile_header, passing))
    modules = [f'{d}.{name}' for (d, name), ok in built.items() if ok]
    (tmp / 'header-failed.txt').write_text(''.join(f'{d}/{name}.lean\n' for (d, name), ok in built.items() if not ok))
    (ph / 'LeanTestsAll.lean').write_text(''.join(f'import «{d}».«{n}»\n' for d, n in (m.split('.', 1) for m in modules)))
    run([LEAN, '-R', ph, '-o', phb / 'LeanTestsAll.olean', ph / 'LeanTestsAll.lean'], env)
    make_exports(tmp)
    shutil.rmtree(PREP, ignore_errors=True)
    tmp.rename(PREP)


def make_exports(base):
    """BASE/inputs: stock's exports of Init, Std, Lean and the headers built in BASE/header-build (LeanTestsAll), as
    leap-elab builds on them (module records, stock metadata, parser export, kernel export), and BASE/key.json, the
    exporter trees they come from."""
    ph, phb, inputs = base / 'header', base / 'header-build', base / 'inputs'
    env = dict(os.environ, LEAN_PATH=f'{phb}:{LIB}', PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}')
    inputs.mkdir()
    exporter = ROOT / 'bench/term-elab/export/.lake/build/bin/leapexport'
    run([TOOLCHAIN / 'bin/lake', 'build', '-q'], env, cwd=ROOT / 'bench/term-elab/export')
    run([exporter, f'--modules={inputs / "modules"}', 'Lean', 'LeanTestsAll'], env)
    run([LEAN, '--run', ROOT / 'bench/term-elab/TermElab.lean', 'meta', inputs / 'meta', 'Lean', 'LeanTestsAll'], env)
    run([LEAN, '--run', ROOT / 'bench/file-build/ParseExport.lean', inputs / 'parse.jsonl', 'LeanTestsAll'], env)
    # The export names modules as Lean prints them (`elab.«1058»`), and leap-elab finds a module's files by that name:
    # stock's build of each gets links under it (build() links the sources likewise).
    for q in (inputs / 'modules/modules.txt').read_text().split():
        if '«' in q and not q.startswith('LeanTestsAll'):
            d, n = q.split('.', 1)
            plain = n.replace('«', '').replace('»', '')
            for f in (phb / d).glob(f'{plain}.*'):
                link = phb / d / (n + f.name[len(plain):])
                if not link.is_symlink():
                    link.symlink_to(f.name)
    tree = lambda p: subprocess.run(['git', '-C', str(ROOT), 'rev-parse', f'HEAD:{p}'], capture_output=True, text=True).stdout.strip()
    (base / 'key.json').unlink(missing_ok=True)
    (base / 'key.json').write_text(json.dumps({p: tree(p) for p in ('bench/term-elab/export', 'bench/term-elab/TermElab.lean',
                                                                     'bench/file-build/ParseExport.lean', 'bench/lean-tests/run.py')}) + '\n')


def exports(stage):
    """PREP's exports made again with this checkout's exporters (make_exports) into STAGE (STAGE/inputs and
    STAGE/key.json), from PREP's stock results and headers."""
    shutil.rmtree(stage, ignore_errors=True)
    stage.mkdir(parents=True)
    for d in ('header', 'header-build'):
        (stage / d).symlink_to(PREP / d)
    make_exports(stage)


def exchange(stage):
    """STAGE's exports (exports) in PREP's place."""
    shutil.rmtree(PREP / 'inputs')
    (stage / 'inputs').rename(PREP / 'inputs')
    (PREP / 'key.json').unlink(missing_ok=True)
    (stage / 'key.json').rename(PREP / 'key.json')
    shutil.rmtree(stage)


def shard_targets(prep, shard, shards, files=()):
    """The tests of shard SHARD of SHARDS (of `files`, PILE/FILE each, if any): a module `PILE.NAME`, or a case pile's
    program and case `PILE.run_test@CASE` for each case stock passes."""
    cases, packages = {}, []
    for r in map(json.loads, (prep / 'stock.jsonl').read_text().splitlines()):
        if r['dir'] in PILES and PILES[r['dir']].cases and r['pass']:
            cases.setdefault(r['dir'], []).append(r['name'])
        if r['dir'] in PILES and PILES[r['dir']].packages and r['pass']:
            packages.append(f'{r["dir"]}.{r["name"]}')
    targets = []
    for q in (prep / 'inputs/modules/modules.txt').read_text().split():
        d = q.split('.')[0]
        if '.' in q and d in DIRS:
            targets += [f'{q}@{c}' for c in cases.get(d, [])] if PILES[d].cases else [q]
    targets += packages
    if files:
        # In the files' order, so that a caller's ordering decides the shards (the CI balances its tests by cost).
        order = {f: i for i, f in enumerate(files)}
        targets = sorted((t for t in targets if target_rel(t) in order), key=lambda t: order[target_rel(t)])
    return targets[shard::shards]


def target_rel(t):
    """A shard target's test, PILE/FILE (test_rel)."""
    q, _, case = t.replace('«', '').replace('»', '').partition('@')
    d, name = q.split('.', 1)
    return test_rel(d, case or name)


def save_result(checkpoints, i, row):
    # remote-run copies immutable numeric directories. The staging name stays outside its filter.
    dest = checkpoints / str(i)
    stage = checkpoints / 'pending'
    stage.mkdir(exist_ok=True)
    (stage / 'result.jsonl').write_text(json.dumps(row) + '\n')
    stage.rename(dest)


def checkpoint_rows(checkpoints, count):
    return {i: json.loads(path.read_text()) for i in range(count)
            if (path := checkpoints / str(i) / 'result.jsonl').is_file()}


def build(out, shard, shards, files):
    """Build a shard of stock-passing tests, each test in a build of its own."""
    out.mkdir(parents=True, exist_ok=True)
    targets = shard_targets(PREP, shard, shards, files)
    checkpoint_env = os.environ.get('LEAP_BUILD_CHECKPOINTS')
    checkpoints = Path(checkpoint_env) if checkpoint_env else None
    results = checkpoint_rows(checkpoints, len(targets)) if checkpoints else {}
    if checkpoints:
        # The store's key, the shard's targets, after which remote-run copies the store back (follow.py); a run's
        # store is its own (daily.sh's OUT/checkpoints-K), so it holds no checkpoints of other targets.
        checkpoints.mkdir(parents=True, exist_ok=True)
        (checkpoints / 'key').write_text(hashlib.sha256(json.dumps(targets).encode()).hexdigest() + '\n')
    if results:
        print(f'Resuming shard {shard} with {len(results)} of {len(targets)} tests checkpointed', flush=True)
    # Daily jobs use a temporary directory so remote-run only transfers completed rows.
    temp = tempfile.TemporaryDirectory(dir=checkpoints.parent) if checkpoints else None
    work = Path(temp.name) if temp else out / f'work-{shard}'
    if not temp:
        shutil.rmtree(work, ignore_errors=True)
    try:
        build_shard(work, targets, checkpoints, results)
    finally:
        if temp:
            temp.cleanup()
    ours = [results[i] for i in range(len(targets))]
    if not checkpoints:
        (out / f'ours-{shard}.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in ours))
        shutil.rmtree(work)
    print(f'ours passes {sum(r["pass"] for r in ours)} of {len(ours)} ({sum(r["passIgnoringEndPos"] for r in ours)} ignoring end positions)', flush=True)


def memory_exhausted(target):
    q, _, case = target.replace('«', '').replace('»', '').partition('@')
    d, name = q.split('.', 1)
    name = case or name
    return {'dir': d, 'name': name, 'status': 'resource exhausted', 'stage': None, 'kind': None,
            'command': None, 'line': None, 'reason': 'out of memory', 'exit': None, 'pass': False,
            'passIgnoringEndPos': False, 'output': '', 'instructions': None}


def test_timeout(stock_instructions):
    """A test's build's time limit: 30 times stock's time for the test (its instructions at ~3 G a second), at least
    180 s (our slowest passing tests take ~100 s, at 100 to 200 times stock's instructions), at most 300 s, so that a
    hang costs a shard 5 minutes; a test over its limit fails ("timed out")."""
    return min(300, max(180, 10 * stock_instructions / 1e9))


def build_shard(work, targets, checkpoints, results):
    oom_retry = checkpoints is not None and os.environ.get('LEAP_TEST_OOM_RETRY') == '1'
    src, phb, inputs = work / 'src', PREP / 'header-build', PREP / 'inputs'
    src.mkdir(parents=True)
    for q in dict.fromkeys(t.partition('@')[0] for t in targets if not PILES[t.split('.')[0]].packages):
        d, n = q.split('.', 1)
        (src / d).mkdir(parents=True, exist_ok=True)
        (src / d / f'{n}.lean').symlink_to(pile_dir(d) / f'{n.replace("«", "").replace("»", "")}.lean')
    shutil.copy(PREP / 'header/LeanTestsAll.lean', src / 'LeanTestsAll.lean')
    (src / 'lakefile.toml').write_text(lakefile())
    env = dict(os.environ, LEAN_PATH=f'{phb}:{LIB}', PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}',
               LEAP_LEAN_PATH=f'{phb}:{LIB}:{ROOT / "leap/lean-meta/.lake/build/lib/lean"}')
    # LEAP_BUILD_CHECKPOINTS is the shard's own result store (remote-run's), not a dependency run's: a build that sees
    # it runs as one of a dependency run's lanes.
    env.pop('LEAP_BUILD_CHECKPOINTS', None)

    stock = {(r['dir'], r['name']): r['instructions'] or 0 for r in map(json.loads, (PREP / 'stock.jsonl').read_text().splitlines())}
    active = set()
    lock = Lock()
    stopping = False

    def stop_builds(signum, _):
        nonlocal stopping
        with lock:
            stopping = True
            for pid in active:
                try:
                    os.killpg(pid, signum)
                except ProcessLookupError:
                    pass
        raise SystemExit(128 + signum)

    if checkpoints:
        for sig in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
            signal.signal(sig, stop_builds)

    def run_build(args, log, cwd, run_env, timeout):
        build_env = dict(env, **run_env)
        if not checkpoints:
            try:
                return subprocess.run(args, env=build_env, cwd=cwd, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                      timeout=timeout).returncode
            except subprocess.TimeoutExpired:
                return None
        with lock:
            if stopping:
                raise RuntimeError("shard stopped")
            child = subprocess.Popen(args, env=build_env, cwd=cwd, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                                     process_group=0)
            active.add(child.pid)
        try:
            return child.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
        finally:
            with lock:
                # The native compiler may still have a linker child after a timeout or an OOM kill.
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                active.remove(child.pid)
            child.wait()

    # A package's test runs its script with `leap` as `lake` (leap-elab run as `leap`), over the base dependency set
    # leap finds for its toolchain: the published complete set of our own Lean core and this checkout's LeapMeta,
    # deps/leap/NAME, NAME what `leapmeta-key.py dir` names for the checkout's head.
    shim = work / 'lake'
    shim.mkdir()
    (shim / 'lake').write_text(f'#!/usr/bin/env bash\nexec -a leap {ROOT / "leap/target/release/leap-elab"} "$@"\n')
    (shim / 'lake').chmod(0o755)
    name = subprocess.run([sys.executable, '-B', ROOT / 'bench/remote/leapmeta-key.py', 'dir', 'HEAD'], cwd=ROOT,
                          check=True, capture_output=True, text=True).stdout.strip()
    if not re.fullmatch(r'[0-9a-f]{64}', name):
        raise ValueError(f'leapmeta-key.py dir HEAD: not a set name: {name!r}')
    toolchain_set = SCRATCH / 'deps/leap' / name
    base = Path.home() / '.cache/leap/toolchains' / TOOLCHAIN.name
    base.parent.mkdir(parents=True, exist_ok=True)
    if not (base.is_symlink() and base.readlink() == toolchain_set):
        link = base.with_name(f'{base.name}.{os.getpid()}')
        link.symlink_to(toolchain_set)
        link.rename(base)
    # The tests' Lake options, resolved at once: each test's file build resolves its module's, and finds them kept.
    modules = list(dict.fromkeys(t.partition('@')[0] for t in targets if not PILES[t.split('.')[0]].packages))
    if modules:
        subprocess.run([str(ROOT / 'leap/target/release/leap-elab'), 'lake-options', str(src), *modules], env=env, cwd=src,
                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, check=True)

    def package_row(d, name):
        # No search path of stock's or ours: leap finds its toolchain's set itself.
        package_env = {k: v for k, v in env.items() if k not in ('LEAN_PATH', 'LEAP_LEAN_PATH')}
        package_env['PATH'] = f'{shim}:{TOOLCHAIN / "bin"}:{os.environ["PATH"]}'
        r = run_package(d, name, package_env)
        last = next((l for l in reversed(r['output'].splitlines()) if l.strip()), '')
        return {'dir': d, 'name': name, 'status': 'built' if r['pass'] else 'failed', 'stage': None, 'kind': None,
                'command': None, 'line': None, 'reason': None if r['pass'] else last, 'exit': r['exit'], 'pass': r['pass'],
                'passIgnoringEndPos': r['pass'], 'output': r['output'], 'instructions': r['instructions']}

    def oom_kills():
        return next(line.split()[1] for line in Path('/proc/vmstat').read_text().splitlines()
                    if line.startswith('oom_kill '))

    def score_row(d, name, row, msgs, runs, run, want_exit, timed_out, timeout):
        output, error, guards = rendered(name, msgs)
        # Our messages carry their end positions; a pile's runner without `printMessageEndPos` prints none.
        if not PILES[d].options.get('printMessageEndPos'):
            output = without_end_positions(output)
        if row is None:
            status = 'timed out' if timed_out else 'not built'
        elif row['status'] == 'failed' and not (guards and not error and row.get('kind') == 'Lean.guardMsgsCmd'):
            status, error = 'failed', True
        else:
            status = 'built' if row['status'] == 'failed' else row['status']
        # A runtime exception native code dropped instead of propagating it fails the test, whatever its output.
        swallowed = (row or {}).get('runtimeSwallowed', 0)
        if swallowed:
            status, error = 'failed', True
        exit_ = 1 if error else 0
        want = expected(test_file(d, name))
        reason = row and row.get('reason')
        if swallowed:
            reason = f'{swallowed} runtime exception(s) swallowed (runtimeSwallowed)'
        if timed_out and row is None:
            reason = f'over its {timeout:.0f} s limit (stock: {stock[d, name] / 1e9:.1f} G instructions)'
        if runs:
            # The run's output and exit status, the module built; its own messages are the compilation's, unchecked.
            output, exit_ = run if run else ('', None)
            ran = run is not None and not error and exit_.lstrip('-').isdigit()
            ok = ok_pos = ran and exit_matches(int(exit_), want_exit) and (want is None or output == want)
            if run is not None and not ran and not error:
                status, reason = 'failed', f'main: {exit_}'
        else:
            ok = row is not None and exit_ == DIRS[d] and (want is None or output == want)
            ok_pos = row is not None and exit_ == DIRS[d] and (want is None or without_end_positions(output) == without_end_positions(want))
        return {'dir': d, 'name': name, 'status': status, 'stage': row and row.get('stage'), 'kind': row and row.get('kind'),
                'command': row and row.get('command'), 'line': row and row.get('line'), 'reason': reason,
                'exit': exit_, 'pass': ok, 'passIgnoringEndPos': ok_pos, 'output': output[:4000],
                'instructions': row and (row.get('instructions') or {}).get('total')}

    def build_one(i):
        (q, _, case), build = targets[i].partition('@'), work / f'build-{i}'
        logfile = build.with_suffix('.log')
        oom = oom_kills() if checkpoints else None
        d, module = q.replace('«', '').replace('»', '').split('.', 1)
        if PILES[d].packages:
            return package_row(d, module)
        name = case or module
        runs = PILES[d].runs
        # A run pile's test runs the module's `main` once it builds, with its `.init.sh`'s arguments and environment;
        # a case pile's, with the case file's name.
        run_args, want_exit, run_env = ([case], '0', {}) if case else run_settings(test_file(d, name)) if runs else ([], None, {})
        # A run pile's program runs in a copy of the pile's directory (scratch_pile).
        cwd = scratch_pile(d, build.with_suffix('.pile')) if runs else pile_dir(d)
        timeout = test_timeout(stock[d, name])
        with logfile.open('w') as log:
            status = run_build(
                # The tests import Lean core alone: the published set of Lean core's Init, Std, Lean and Lake.
                [str(ROOT / 'leap/target/release/leap-elab'), 'build', str(src), str(SCRATCH / 'deps/lean'), str(inputs / 'modules'),
                 # A test's reference is its import header (prepare).
                 str(inputs / 'meta'), str(inputs / 'parse.jsonl'), str(build), '--header-references', q,
                 *(['--run-main', *run_args] if runs else [])], log,
                # In the test's directory, as Lean's test runner runs it: what a test reads by a relative path is there.
                cwd, run_env, timeout)
        timed_out = status is None
        if runs:
            shutil.rmtree(build.with_suffix('.pile'), ignore_errors=True)
        exhausted = False
        if checkpoints:
            log = logfile.read_text(errors='replace')
            if 'No space left on device' in log:
                raise OSError(errno.ENOSPC, f'No space left on device while building {q}')
            exhausted = status == -signal.SIGKILL or oom_kills() != oom
            if exhausted and not oom_retry:
                raise MemoryError(f'{q}: a process was killed while the test was building')
        row, msgs, run = None, [], None
        if not exhausted and (build / 'status.jsonl').is_file():
            for candidate in map(json.loads, (build / 'status.jsonl').read_text().splitlines()):
                if candidate['module'].replace('«', '').replace('»', '') == f'{d}.{module}':
                    row = candidate
                    mf = build / f'{row["module"]}.messages'
                    msgs = mf.read_text().splitlines() if mf.is_file() else []
                    rf, ef = build / f'{row["module"]}.run', build / f'{row["module"]}.run-exit'
                    if runs and ef.is_file():
                        with open(rf, newline='', errors='replace') as f:
                            run = (normalize_measurements(f.read()), ef.read_text().strip())
        shutil.rmtree(build, ignore_errors=True)
        if checkpoints:
            logfile.unlink()
        if exhausted:
            print(f'{q}: out of memory on the isolated retry', flush=True)
            return memory_exhausted(q)
        return score_row(d, name, row, msgs, runs, run, want_exit, timed_out, timeout)

    def build_batch(batch_idx, d, items):
        """Build pure-elaboration tests of pile `d` together in one multi-lane zygote, returning indices to retry isolated."""
        build = work / f'batch-{d}-{batch_idx}'
        logfile = build.with_suffix('.log')
        timeout = min(600, max(300, max(test_timeout(stock[d, module]) for _, _, module in items)))
        with logfile.open('w') as log:
            run_build(
                [str(ROOT / 'leap/target/release/leap-elab'), 'build', str(src), str(SCRATCH / 'deps/lean'), str(inputs / 'modules'),
                 str(inputs / 'meta'), str(inputs / 'parse.jsonl'), str(build), '--header-references', *(q for _, q, _ in items)],
                log, pile_dir(d), {}, timeout)
        by_mod = {}
        if (build / 'status.jsonl').is_file():
            for candidate in map(json.loads, (build / 'status.jsonl').read_text().splitlines()):
                by_mod[candidate['module'].replace('«', '').replace('»', '')] = candidate
        retry = []
        for i, q, module in items:
            row = by_mod.get(f'{d}.{module}')
            if row is None:
                retry.append(i)
                continue
            mf = build / f'{row["module"]}.messages'
            msgs = mf.read_text().splitlines() if mf.is_file() else []
            scored = score_row(d, module, row, msgs, False, None, None, False, 0)
            # Only passing rows are accepted from a batch; any failure is verified isolated to rule out cross-test effects.
            if scored['pass']:
                results[i] = scored
            else:
                retry.append(i)
        shutil.rmtree(build, ignore_errors=True)
        return retry

    pending = [i for i in range(len(targets)) if i not in results]
    single = []
    if checkpoints is None:
        by_pile = {}
        for i in pending:
            q, _, case = targets[i].partition('@')
            d, module = q.replace('«', '').replace('»', '').split('.', 1)
            if not case and not PILES[d].runs and not PILES[d].packages:
                by_pile.setdefault(d, []).append((i, q, module))
            else:
                single.append(i)
        batch_size = 120
        for d, items in by_pile.items():
            if len(items) <= 1:
                single.extend(i for i, _, _ in items)
                continue
            for b, start in enumerate(range(0, len(items), batch_size)):
                single.extend(build_batch(b, d, items[start:start + batch_size]))
    else:
        single = pending

    # A build's startup makes the VM-local caches the builds read (the startup caches of its image set); on a cold VM
    # the first concurrent builds would each make them inside their time limit. One build's startup runs alone first
    # (`--startup-only`), as validation's measured file builds warm up.
    warm = [targets[i].partition('@')[0] for i in single if not PILES[targets[i].split('.')[0]].packages]
    if len(warm) > 1:
        with (work / 'warm.log').open('w') as log:
            warmed = run_build([str(ROOT / 'leap/target/release/leap-elab'), 'build', str(src), str(SCRATCH / 'deps/lean'),
                       str(inputs / 'modules'), str(inputs / 'meta'), str(inputs / 'parse.jsonl'), str(work / 'warm'),
                       '--header-references', warm[0], '--startup-only'], log, pile_dir(warm[0].split('.')[0]), {}, 1800)
        if warmed != 0:
            print(f"the startup warm-up exited {warmed}: {(work / 'warm.log').read_text(errors='replace')[-500:]}", flush=True)
    # Three concurrent builds leave room for their native linkers and kernel checkers.
    # An OOM retry isolates tests so the VM's OOM counter identifies the affected test.
    if single:
        workers = (1 if oom_retry else 3) if checkpoints else BUILDS
        batch = 2 * workers if checkpoints else max(1, len(single))
        with ThreadPoolExecutor(workers) as ex:
            for start in range(0, len(single), batch):
                error = None
                futures = {ex.submit(build_one, i): i for i in single[start:start + batch]}
                for future in as_completed(futures):
                    i = futures[future]
                    try:
                        row = future.result()
                    except (OSError, MemoryError) as exc:
                        if not checkpoints:
                            raise
                        if not isinstance(error, OSError):
                            error = exc
                        continue
                    if checkpoints:
                        save_result(checkpoints, i, row)
                    results[i] = row
                    if len(results) % 250 == 0:
                        print(f'{len(results)} of {len(targets)} tests built', flush=True)
                if error:
                    raise error


if __name__ == '__main__':
    if sys.argv[1] == 'prepare':
        prepare()
    elif sys.argv[1] == 'exports':
        exports(Path(sys.argv[2]).resolve())
    elif sys.argv[1] == 'exchange':
        exchange(Path(sys.argv[2]).resolve())
    else:
        k, n = map(int, sys.argv[3].split('/'))
        try:
            build(Path(sys.argv[2]).resolve(), k, n, sys.argv[4:])
        except MemoryError as e:
            print(e, file=sys.stderr)
            sys.exit(128 + signal.SIGKILL)
