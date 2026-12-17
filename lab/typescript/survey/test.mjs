import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import { test } from 'node:test';
import ts from '../parse/node_modules/typescript/lib/typescript.js';
import { filesAt, inventory, closure, sliceText } from './inventory.ts';

test('discovery counts implementations, aliases, default functions and public callable members once', () => {
  const root = mkdtempSync(join(tmpdir(), 'leap-survey-test-'));
  try {
    writeFileSync(join(root, 'api.ts'), `function helper(n: number): number { return n; }
export function overloaded(n: number): number;
export function overloaded(n: number): number { return helper(n); }
export const arrow = (n: number) => n;
export { helper as renamed };
export default function(n: number): number { return n; }
export const codec = { encode(n: number) { return n; }, decode(n: number) { return n; } };
export const plain = 'not an API';
export const values = [1, 2];
export class Box { method(n: number) { return n; } }
export interface Shape { method(): number; }
`);
    writeFileSync(join(root, 'index.ts'), "export { arrow } from './api';\n");
    writeFileSync(join(root, 'api.spec.ts'), 'throw 0;');
    mkdirSync(join(root, 'test'));
    writeFileSync(join(root, 'test/skipped.ts'), 'throw 0;');
    assert.equal(filesAt(root, ['.']).length, 2);
    const modules = inventory(root, ['.']);
    assert.deepEqual(modules[0].functions.map(f => f.name).sort(), ['Box.method', 'arrow', 'codec.decode', 'codec.encode', 'default', 'overloaded', 'renamed'].sort());
    assert.equal(modules[0].functions.find(f => f.name === 'overloaded').line, 3);
    assert.deepEqual(modules[1].functions, []);
    assert.deepEqual(modules[1].reexports, ['arrow']);
  } finally { rmSync(root, { recursive: true, force: true }); }
});

test('closure retains imports, recursion, type dependencies and side-effect imports at original offsets', () => {
  const text = `import './effect';\r\nimport { dep } from './dep';\r\ninterface R { x: number }\r\nconst unrelated = '😀';\r\nfunction helper(x: R): number { return dep(x.x); }\r\nexport function f(x: R): number { return helper(x); }\r\n`;
  const source = ts.createSourceFile('api.ts', text, ts.ScriptTarget.Latest, true);
  const selected = closure(source, source.statements[5]);
  assert.deepEqual(selected.map(s => source.statements.indexOf(s)), [0, 1, 2, 4, 5]);
  const sliced = sliceText(source, selected);
  assert.equal(sliced.length, text.length);
  assert.equal(sliced.indexOf('export function f'), text.indexOf('export function f'));
  assert.equal(sliced.split('\n')[3].trim(), '');
});

test('worker checks an actual verify_ts link and records frontend prerequisite failures', () => {
  const root = mkdtempSync(join(tmpdir(), 'leap-survey-pipeline-'));
  try {
    const file = join(root, 'identity.ts');
    const spec = join(root, 'job.json');
    writeFileSync(file, 'export function identity(x: number): number { return x; }\n');
    writeFileSync(spec, JSON.stringify({ file, repo: resolve(import.meta.dirname, '../..'), corpusRoot: root }));
    const execute = () => {
      const p = spawnSync('node', [join(import.meta.dirname, 'worker.ts'), spec], { encoding: 'utf8', timeout: 90000 });
      assert.equal(p.status, 0, p.stderr);
      return JSON.parse(p.stdout);
    };
    const good = execute();
    for (const stage of ['frontend', 'typedFrontend', 'typechecker', 'generator', 'verify']) assert.equal(good[stage].status, 'accepted', JSON.stringify(good));
    assert.ok(good.generator.bytes > 0);
    writeFileSync(file, 'export const run = eval;\n');
    const bad = execute();
    assert.equal(bad.frontend.status, 'rejected');
    assert.equal(bad.frontend.diagnostic.position.line, 1);
    assert.match(bad.frontend.diagnostic.reason, /eval is unsupported/);
    assert.deepEqual(bad.typechecker, { status: 'blocked', by: 'frontend' });
    assert.deepEqual(bad.verify, { status: 'blocked', by: 'frontend' });
    assert.deepEqual(readFileSync(file, 'utf8'), 'export const run = eval;\n');
    writeFileSync(file, 'export function first(xs: number[]): number { const [x] = xs; return x; }\n');
    const unsafe = execute();
    assert.equal(unsafe.frontend.status, 'accepted');
    assert.equal(unsafe.typedFrontend.status, 'accepted');
    assert.equal(unsafe.typechecker.status, 'rejected');
    assert.match(unsafe.typechecker.diagnostic.reason, /undefined.*not assignable/);
    assert.equal(unsafe.generator.status, 'rejected');
  } finally { rmSync(root, { recursive: true, force: true }); }
});
