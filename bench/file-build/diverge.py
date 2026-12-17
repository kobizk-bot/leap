#!/usr/bin/env python3
"""Compare elaborated declaration terms and source checkpoints from stock and native InfoTrees."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from dependencies import CORE_PACKAGES, PACKAGES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
COMPARATOR = ROOT / 'leap/target/release/leap-elab'
SCRATCH = Path.home() / 'code/leap-scratch'
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_version  # noqa: E402
LEAN = lean_version.LEAN
PROJECTS = {'comppoly': SCRATCH / 'projects/CompPoly',
            'compstark': SCRATCH / 'projects/CompStark',
            'aeneas': SCRATCH / 'aeneas-lib/backends/lean',
            **CORE_PACKAGES,
            **{('mathlib-source' if p == 'mathlib' else p): root for p, root in PACKAGES.items()}}


def dependency_set(project, metadata, out):
    """The dependency set a tactic dump of a module of `project` builds over (the dump builds the module from source,
    and stock's stand in for its imports the set lacks): the published set below the project's own modules
    (bench/file-build.md); for Mathlib and the packages below it, the mathlib part's set (published as the projects'
    deps/comppoly), which has the Mathlib modules the projects import; for Lean core's Init and Std, the empty set
    with the environment's builtin entries (`metadata`'s head.jsonl) and builtin parser state (its parser export's)."""
    if project in ('init', 'std'):
        deps = out / 'deps'
        subprocess.run([str(ROOT / 'leap/target/release/leap-elab'), 'deps-empty', str(metadata / 'head.jsonl'),
                        str(out / 'environment/parse.jsonl'), str(deps)], check=True)
        return deps
    if project in ('lean', 'lake'):
        return SCRATCH / 'deps/core'
    if project in PROJECTS and project not in ('comppoly', 'compstark', 'aeneas'):
        return SCRATCH / 'deps/comppoly'
    return SCRATCH / f'deps/{project}'


def read_rows(path):
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def steps(rows):
    """Discard nested macro nodes of the same range, retaining repeated evaluations of source syntax."""
    groups = {}
    for row in rows:
        kind = row['kind']
        if kind in {'null', 'Lean.cdotTk', 'Lean.Parser.Tactic.paren'} or 'tacticSeq' in kind or kind.endswith('byTactic'):
            continue
        groups.setdefault((row['start'], row['end']), []).append(row)
    result = {}
    for span, group in groups.items():
        depth = min(row['depth'] for row in group)
        for occurrence, row in enumerate(row for row in group if row['depth'] == depth):
            result[*span, occurrence] = row
    return result


def normalized(row):
    # Metavariable identities are private to each elaborator. Preserve repeated identities across both states.
    names = {}
    def rename(match):
        return names.setdefault(match[0], f'?goal{len(names)}')
    # Goal tags identify presentation branches; compare the ordered contexts and targets.
    text = '\0'.join(re.sub(r'(?m)^case [^\n]*(?:\n|$)', '', row[side]) for side in ['before', 'after'])
    pattern = r'"(?:\\.|[^"\\])*"|(?P<space>\s+)|(?P<mvar>\?(?:m[._]?\d+|_uniq\.\d+|_leap_(?:info_)?mvar(?:\.\d+)+))|(?P<binding>(?<![\w.«])(?:have|let)(?![\w.»]))|.'
    return ''.join(' ' if token.lastgroup == 'space' else rename(token) if token.lastgroup == 'mvar'
                   else 'let' if token.lastgroup == 'binding' else token[0] for token in re.finditer(pattern, text, re.DOTALL)).strip()


def compare(stock, native):
    stock, native = steps(stock), steps(native)
    rows = []
    for key in sorted(stock.keys() | native.keys(), key=lambda k: (k[1], -k[0], k[2])):
        a, b = stock.get(key), native.get(key)
        state = ('recording gap' if a is None or b is None else
                 'different' if normalized(a) != normalized(b) else 'equal')
        rows.append({'status': state, 'occurrence': key[2] + 1, 'stock': a, 'native': b})
    # Missing nodes can be macro instrumentation differences; never call them a goal divergence.
    first = next((r for r in rows if r['status'] == 'different'), None)
    return rows, first


def term_normalized(row):
    names = {}
    pattern = r'"(?:\\.|[^"\\])*"|(?P<hyg>[^\s()\[\]{}:;,=→]+\._hyg\.\d+)|(?P<sort>Sort\([^()]*\))'
    def clean(value):
        return re.sub(pattern, lambda m: names.setdefault(m[0], f'hyg{len(names)}') if m.lastgroup == 'hyg'
                      else 'Sort' if m.lastgroup == 'sort' else m[0], value or '')
    return normalized({'before': clean(row.get('expected')), 'after': clean(row['value']) + '\0' + clean(row.get('binderType'))})


def term_differences(stock, native):
    def indexed(rows):
        groups = {}
        for row in rows:
            groups.setdefault((row['start'], row['end'], row['binder']), []).append(row)
        result = {}
        for span, group in groups.items():
            depth = min(row['depth'] for row in group)
            for occurrence, row in enumerate(row for row in group if row['depth'] == depth):
                result[*span, occurrence] = row
        return result
    stock, native = indexed(stock), indexed(native)
    return [{'stock': stock[key], 'native': native[key]} for key in sorted(stock.keys() & native.keys(), key=lambda k: (k[1], -k[0], k[2:]))
            if term_normalized(stock[key]) != term_normalized(native[key])]


def render_step(row):
    step = row['stock'] or row['native']
    lines = [f"{location(step)} {step['tactic'].strip()} [{row['status']}]"]
    for side in ('stock', 'native'):
        node = row[side]
        lines.append(f'{side} after:\n' + (node['after'] if node else '(no recorded node)'))
    return '\n'.join(lines)


def detail(row):
    step = row['stock'] or row['native']
    lines = [f"First recorded goal divergence: {location(step)} {step['tactic'].strip()}"]
    for side in ('stock', 'native'):
        node = row[side]
        lines.extend([f'{side} before:\n{node["before"]}', f'{side} after:\n{node["after"]}'])
        if node.get('error'):
            lines.append(f'{side} error: {node["error"]}')
    return '\n\n'.join(lines)


def declaration_differences(envdir, module, command, native, env):
    """Compare the selected declarations under the module contract, including hygienic-name sharing."""
    diagnostic = native / 'command.bin'
    if not diagnostic.is_file():
        raise RuntimeError(f'probe did not save command terms: {diagnostic}')
    names = (envdir / 'modules/modules.txt').read_text().splitlines()
    stock = envdir / f'modules/{names.index(module)}.bin'
    result = subprocess.run([str(COMPARATOR), 'equiv', str(stock), str(diagnostic)], env=env,
                            text=True, capture_output=True, check=True)
    differences = []
    for name in command['declarations']:
        for line in result.stdout.splitlines():
            if line.startswith(f'differs {name}: '):
                field = line.removeprefix(f'differs {name}: ')
                selector = name + ('@type' if field == 'type' else '')
                detail = subprocess.run([str(COMPARATOR), 'equiv-show', str(stock), str(diagnostic), selector, '12'],
                                        env=env, text=True, capture_output=True, check=True).stdout
                subterm = structural_difference(COMPARATOR, stock, diagnostic, name, env) if field in {'type', 'value'} else None
                differences.append({'name': name, 'field': field, 'detail': detail, 'subterm': subterm})
    return differences


def structural_difference(binary, stock, native, selector, env):
    result = subprocess.run([str(binary), 'equiv-diff', str(stock), str(native), selector],
                            env=env, text=True, capture_output=True, check=True)
    difference = json.loads(result.stdout)
    if difference and 'error' in difference:
        raise RuntimeError(difference['error'] + ': ' + selector)
    return difference


def matching_checkpoint(difference, checkpoints):
    """Recover a producing checkpoint only when both structural signatures match the differing subterms."""
    if not difference or difference['stockShape'] == difference['nativeShape']:
        return None
    for row in checkpoints:
        for field in ['value', 'binderType', 'expected']:
            if (row['stock'].get(field + 'Shape') == difference['stockShape'] and
                    row['native'].get(field + 'Shape') == difference['nativeShape']):
                return {'field': field, 'stock': row['stock'], 'native': row['native']}
    return None


def location(node):
    return f"L{node['line']}"


def render_declaration(d):
    result = f"Declaration divergence: {d['name']} ({d['field']})"
    subterm = d.get('subterm')
    if subterm:
        result += f"\nFirst differing subterm: {'.'.join(subterm['path'])} ({subterm['reason']})"
        result += f"\nstock: {subterm['stock']}\nnative: {subterm['native']}"
        checkpoint = subterm.get('checkpoint')
        if checkpoint:
            node = checkpoint['stock']
            result += f"\nMatching elaboration checkpoint: {location(node)} {node['kind']} ({checkpoint['field']})"
        else:
            result += '\nNo matching producing checkpoint was retained.'
    else:
        result += '\n' + d['detail']
    return result


def mask_source(raw, ranges):
    """Preserve UTF-8 byte offsets and line numbers while removing commands supplied by the prefix import. A range
    with a replacement (a local instance's `attribute [local instance] N`) puts that text on the range's longest line."""
    prepared = bytearray(10 if byte == 10 else 32 for byte in raw)
    for start, end, *replacement in ranges:
        if replacement:
            text = replacement[0].encode()
            lines, at = [], start
            for part in raw[start:end].split(b'\n'):
                lines.append((len(part), at))
                at += len(part) + 1
            width, at = max(lines)
            assert len(text) <= width, replacement
            prepared[at:at + len(text)] = text
        else:
            prepared[start:end] = raw[start:end]
    return prepared


def overlay_search_path(destination, roots):
    """Lean chooses package directories before checking module files; merge a sparse prefix overlay."""
    def merge(source, target):
        for child in source.iterdir():
            link = target / child.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(child.resolve())
            elif link.is_dir() and not link.is_symlink() and child.is_dir():
                merge(child, link)
    for root in roots:
        source = Path(root)
        if source.is_dir():
            merge(source, destination)


def prepare_environment(out, project, module, source, envdir, parser_export, env):
    """Import only stock's exact command prefix, with original declaration names and scope syntax."""
    command = json.loads((out / 'command.json').read_text())
    prefix = command['prefixModule']
    overlay_search_path(out / 'prefix', env['LEAN_PATH'].split(':'))
    env['LEAN_PATH'] = str(out / 'prefix') + ':' + env['LEAN_PATH']
    exporter = ROOT / 'bench/term-elab/export/.lake/build/bin/leapexport'
    with (out / 'prefix.log').open('w') as log:
        if not exporter.is_file():
            subprocess.run([str(LEAN.parent / 'lake'), 'build', '-q'],
                           cwd=ROOT / 'bench/term-elab/export', env=env, stdout=log,
                           stderr=subprocess.STDOUT, check=True)
        # Lean itself imports core targets. Only their parser reads the full bootstrap.
        bootstrap = ['Lean'] if envdir == out / 'stock-inputs' and project not in CORE_PACKAGES.values() else []
        modules = out / 'environment/modules'
        metadata = out / 'environment/meta'
        subprocess.run([str(exporter), f'--modules={modules}', *bootstrap, prefix, '--', prefix],
                       cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run([str(LEAN), '--run', str(ROOT / 'bench/term-elab/TermElab.lean'),
                        'meta', str(metadata), *bootstrap, prefix, '--', prefix],
                       cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        subprocess.run([str(LEAN), '--run', str(HERE / 'ParseExport.lean'),
                        str(out / 'environment/parse.jsonl'), prefix],
                       cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    names = (modules / 'modules.txt').read_text().splitlines()
    original = (envdir / 'modules/modules.txt').read_text().splitlines()
    original_indices = {name: i for i, name in enumerate(original)}
    for i, name in enumerate(names):
        if name == prefix:
            continue
        j = original_indices[name]
        (modules / f'{i}.bin').symlink_to(envdir / f'modules/{j}.bin')
        (metadata / f'{i}.jsonl').symlink_to(envdir / f'meta/{j}.jsonl')
    # Preserve the target's original direct import flags, with the prefix's private declarations visible.
    target_imports = (envdir / 'modules/imports.txt').read_text().splitlines()[original_indices[module]]
    indices = {name: i for i, name in enumerate(names)}
    imports = []
    for token in target_imports.split():
        match = re.fullmatch(r'(\d+)([pam]*)', token)
        imports.append(str(indices[original[int(match[1])]]) + match[2])
    imports.append(str(indices[prefix]) + 'pa')
    for path in [modules / 'modules.txt', metadata / 'modules.txt']:
        with path.open('a') as f:
            f.write(module + '\n')
    with (modules / 'imports.txt').open('a') as f:
        f.write(' '.join(imports) + '\n')
    with (modules / 'visibility.jsonl').open('a') as f:
        f.write(json.dumps({'module': True, 'absent': [], 'axioms': []}) + '\n')
    # Parser registration lives in the prefix; the target is parsed under that registration and its scopes.
    target_parse = next(row for row in read_rows(parser_export)
                        if row.get('module') == module.split('.'))
    target_parse['imports'].append({'module': prefix.split('.'), 'exported': True, 'all': True, 'meta': False})
    with (out / 'environment/parse.jsonl').open('a') as f:
        f.write(json.dumps(target_parse) + '\n')
    raw = source.read_bytes()
    prepared = mask_source(raw, [*command['scopes'], [command['start'], command['end']]])
    checkout = out / 'source'
    target = checkout / (module.replace('.', '/') + '.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(prepared)
    return command, checkout, modules, metadata


def cleanup_prefix_cache(native):
    # A prefix export has a unique input directory, so its dependency snapshot cannot serve another probe.
    link = native / 'deps/snap'
    if link.is_symlink():
        project = link.resolve().parent
        if project.parent == Path.home() / '.cache/leap/projects' and project.name.startswith('environment-'):
            shutil.rmtree(project)


def run(args):
    binary = args.bin.resolve()
    if not binary.is_file():
        raise RuntimeError(f'build the elaborator first: cargo build --release --manifest-path {ROOT}/leap/Cargo.toml')
    # The selected binary and its Lean image must come from the same checkout.
    image = binary.parent.parent.parent / 'lean-meta/.lake/build/lib/lean'
    if not (image / 'LeapMeta.olean').is_file():
        raise RuntimeError(f'build the matching Lean image first: cd {image.parents[4]}; lake build')
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix='diverge-', dir=SCRATCH))
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise RuntimeError(f'output directory must be empty: {out}')
    args.out = out
    args.created_output = True
    project = PROJECTS[args.project]
    source = project / (args.module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise RuntimeError(f'no pinned module source: {source}')
    envdir = SCRATCH / f'verif-elab/{args.project}-env'
    env = os.environ.copy()
    env['PATH'] = str(LEAN.parent) + ':' + env['PATH']
    if args.project in {'comppoly', 'compstark', 'aeneas'}:
        parser_export = SCRATCH / f'parse/stock/{args.project}/export.jsonl'
    else:
        envdir = out / 'stock-inputs'
        envdir.mkdir()
        core = args.project in CORE_PACKAGES
        env['LEAN_PATH'] = (str(LEAN.parent.parent / 'lib/lean') if core else
                            (SCRATCH / 'verif-elab/comppoly-env/lean-path.txt').read_text().strip())
        exporter = ROOT / 'bench/term-elab/export/.lake/build/bin/leapexport'
        with (out / 'stock-inputs.log').open('w') as log:
            subprocess.run([str(LEAN.parent / 'lake'), 'build', '-q'], cwd=ROOT / 'bench/term-elab/export',
                           env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
            if not core:
                subprocess.run([str(LEAN.parent / 'lake'), 'build', '+' + args.module + ':olean'],
                               cwd=PROJECTS['comppoly'], env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
            subprocess.run([str(exporter), f'--modules={envdir / "modules"}', 'Lean', args.module], cwd=project,
                           env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
            subprocess.run([str(LEAN), '--run', str(ROOT / 'bench/term-elab/TermElab.lean'),
                            'meta', str(envdir / 'meta'), 'Lean', args.module], cwd=project, env=env,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
            parser_export = envdir / 'parse.jsonl'
            subprocess.run([str(LEAN), '--run', str(HERE / 'ParseExport.lean'), str(parser_export), args.module],
                           cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        (envdir / 'lean-path.txt').write_text(env['LEAN_PATH'] + '\n')
    env['LEAN_PATH'] = (envdir / 'lean-path.txt').read_text().strip()
    env['LEAP_LEAN_PATH'] = env['LEAN_PATH'] + ':' + str(image)
    settings = {}
    if args.project not in CORE_PACKAGES:
        workspace = project if args.project in {'comppoly', 'compstark', 'aeneas'} else PROJECTS['comppoly']
        target_list = out / 'lake-modules.txt'
        target_list.write_text(args.module + '\n')
        prefix = subprocess.check_output([LEAN, '--print-prefix'], cwd=workspace, env=env, text=True).strip()
        resolver = image.parents[1] / 'bin/leap-lake-options'
        resolved = subprocess.check_output([resolver, 'options', target_list.resolve(), prefix],
                                           cwd=workspace, env=env)
        module_settings = json.loads(resolved)[args.module]['settings']
        settings = {entry['name']: entry['value'] for entry in module_settings}
    (out / 'lake-options.json').write_text(json.dumps(settings))
    with (out / 'stock.log').open('w') as log:
        subprocess.run([str(LEAN), '--run', str(HERE / 'TacticDump.lean'), args.module,
                        str(source), args.selector, str(out), *args.trace], cwd=project, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    command, checkout, modules, metadata = prepare_environment(out, project, args.module, source, envdir, parser_export, env)
    env['LEAP_LEAN_PATH'] = env['LEAN_PATH'] + ':' + str(image)
    native = out / 'native'
    parser_args = ['--parser-bootstrap', env.get('LEAP_TOOLCHAIN', str(SCRATCH / 'deps/ours'))] if args.project in CORE_PACKAGES else []
    with (out / 'native.log').open('w') as log:
        result = subprocess.run([str(binary), 'tactic-dump', str(checkout), str(dependency_set(args.project, metadata, out)), str(modules),
                                 str(metadata), str(out / 'environment/parse.jsonl'),
                                 str(native), args.module, str(command['start']), str(command['end']), *parser_args, *args.trace],
                                cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    if not (native / 'tactics.jsonl').is_file():
        raise RuntimeError(f'binary does not support tactic-dump; see {out}/native.log')
    status = read_rows(native / 'status.jsonl') if (native / 'status.jsonl').is_file() else []
    complete = bool(result.returncode == 0 and status and status[-1]['status'] == 'probed')
    declarations = declaration_differences(envdir, args.module, command, native, env) if complete else []
    stock = read_rows(out / 'stock.jsonl')
    ours = read_rows(native / 'tactics.jsonl')
    rows, first = compare(stock, ours)
    def checkpoints(path):
        return [r for r in read_rows(path) if command['start'] <= r['start'] and r['end'] <= command['end']]
    terms = term_differences(checkpoints(out / 'stock-terms.jsonl'), checkpoints(native / 'terms.jsonl'))
    do_terms = term_differences(read_rows(out / 'stock-do.jsonl'), read_rows(native / 'do.jsonl'))
    for d in declarations:
        if d.get('subterm'):
            d['subterm']['checkpoint'] = matching_checkpoint(d['subterm'], [*do_terms, *terms])
    gaps = sum(r['status'] == 'recording gap' for r in rows)
    if first:
        summary = detail(first)
        if declarations:
            summary += '\n\n' + '\n\n'.join(render_declaration(d) for d in declarations)
    elif declarations:
        summary = '\n\n'.join(render_declaration(d) for d in declarations)
    elif not complete:
        summary = 'No goal divergence in the recorded steps; native elaboration stopped before completing the declaration.'
    elif gaps:
        summary = 'No goal divergence in aligned steps; recording gaps prevent a complete comparison.'
    else:
        summary = 'The selected declarations and all recorded tactic states agree.'
    if declarations and do_terms and not first:
        node = do_terms[0]['stock']
        summary = f'First live do checkpoint divergence: L{node["line"]} {node["source"].strip()}\n\n' + summary
    report = {'project': args.project, 'module': args.module, 'command': command,
              'nativeExit': result.returncode, 'nativeStatus': status, 'complete': complete, 'recordingGaps': gaps,
              'firstDifference': first, 'declarationDifferences': declarations, 'termDifferences': terms[:100], 'doDifferences': do_terms[:100], 'steps': rows}
    (out / 'report.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
    messages = []
    for label, path in [('stock', out / 'stock.messages'), ('native', native / f'{args.module}.messages')]:
        if path.is_file() and path.read_text().strip():
            messages.append(f'{label} messages and traces:\n{path.read_text()}')
    text = summary + '\n\n' + '\n\n'.join(render_step(r) for r in rows)
    if status and not complete:
        text += '\n\nNative stopped:\n' + (status[-1].get('reason') or status[-1].get('error') or json.dumps(status[-1], ensure_ascii=False))
    if result.returncode:
        text += f'\n\nNative process exited {result.returncode}; see native.log.'
    if messages:
        text += '\n\n' + '\n\n'.join(messages)
    for label, checkpoints in [('Live do checkpoint', do_terms), ('Term checkpoint', terms)]:
        for row in checkpoints[:20]:
            node = row['stock']
            text += f'\n\n{label} {location(node)}: {node["source"]}\n'
            for side in ['stock', 'native']:
                r = row[side]
                text += f'{side} expected: {r["expected"]}\n{side} value: {r["value"]}\n'
                if r.get('binderType'):
                    text += f'{side} binder type: {r["binderType"]}\n'
    (out / 'report.txt').write_text(text + '\n')
    # Retain the diagnostic artifacts; the content-addressed shared snapshot has its own retention policy.
    cleanup_prefix_cache(native)
    shutil.rmtree(native / 'deps', ignore_errors=True)
    print(summary)
    if result.returncode:
        print(f'Native process exited {result.returncode}; see {out}/native.log')
    if status and not complete:
        print('Native stopped:', (status[-1].get('reason') or status[-1].get('error') or status[-1].get('status', 'elaboration failed')).splitlines()[0])
    print(f'{len(rows)} source steps; {gaps} recording gaps. Report: {out}/report.txt')
    return 1 if first or declarations or not complete or gaps else 0


def main():
    parser = argparse.ArgumentParser(prog='diverge.sh', description='Compare tactic goals and declaration terms on identical stock imports. Runs through diverge.sh on a Boat VM.')
    parser.add_argument('project', choices=[*PROJECTS])
    parser.add_argument('module', help='project module')
    parser.add_argument('selector', help='declaration or line')
    parser.add_argument('--bin', type=Path, default=ROOT / 'leap/target/release/leap-elab', help='instrumented leap-elab binary, with its matching checkout Lean image')
    parser.add_argument('--trace', action='append', default=[], metavar='CLASS', help='enable a Lean trace class on both sides (repeatable)')
    parser.add_argument('--out', type=Path, help='empty output directory (default: scratch/diverge-*)')
    args = parser.parse_args()
    args.created_output = False
    try:
        return run(args)
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        print(f'diverge: {error}', file=sys.stderr)
        if args.out:
            print(f'Logs: {args.out.resolve()}', file=sys.stderr)
        return 2
    finally:
        if args.created_output:
            cleanup_prefix_cache(args.out / 'native')
            for path in ['environment', 'prefix', 'source', 'stock-modules', 'native/deps', 'stock-inputs']:
                shutil.rmtree(args.out / path, ignore_errors=True)


if __name__ == '__main__':
    sys.exit(main())
