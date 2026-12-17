import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { createRequire, registerHooks } from 'node:module';
import { dirname, extname, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const ts = createRequire(new URL('../../parse/package.json', import.meta.url))('typescript');
assert.equal(process.argv.length, 3, 'usage: node estoolkit/check.mjs UPSTREAM_CHECKOUT');
const upstream = resolve(process.argv[2]);
const commit = 'c70e15eab45a4b6e34a3c29041ded945266a20d7';
assert.equal(execFileSync('git', ['-C', upstream, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim(), commit);
execFileSync('git', ['-C', upstream, 'diff', '--exit-code', commit, '--', 'src']);

// Resolve and erase TypeScript as the upstream compiler does, including imports used only as types.
registerHooks({
  resolve(specifier, context, nextResolve) {
    if (specifier.startsWith('.') && extname(specifier) === '') specifier += '.ts';
    return nextResolve(specifier, context);
  },
  load(url, context, nextLoad) {
    if (!url.endsWith('.ts')) return nextLoad(url, context);
    const { outputText, diagnostics } = ts.transpileModule(readFileSync(fileURLToPath(url), 'utf8'), {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
      reportDiagnostics: true,
    });
    assert.equal(diagnostics.length, 0);
    return { format: 'module', source: outputText, shortCircuit: true };
  },
});

const original = (await import(pathToFileURL(resolve(upstream, 'src/compat/array/sortedIndex.ts')).href)).sortedIndex;
const adapted = (await import(new URL('./sortedIndex.ts', import.meta.url).href)).sortedIndex;
const values = [-Infinity, -1, -0, 0, 1, Infinity];
let cases = 0;
function check(xs, first, remaining) {
  for (const value of values) {
    const before = xs.slice();
    const actual = adapted(xs, value);
    assert.equal(actual, original(xs, value));
    assert.ok(0 <= actual && actual <= xs.length);
    assert.ok(xs.slice(0, actual).every(x => x < value));
    assert.ok(xs.slice(actual).every(x => value <= x));
    assert.deepEqual(xs, before);
    cases++;
  }
  if (remaining === 0) return;
  for (let i = first; i < values.length; i++) check([...xs, values[i]], i, remaining - 1);
}
check([], 0, 6);
console.log(`sortedIndex: ${cases} differential and insertion-order checks against ${commit}`);

// The array functions with callbacks: each adapted function against the complete upstream
// implementation, on every array of up to four of these values, with predicates reading the
// element, the index and the array.
async function load(path, name) {
  return (await import(pathToFileURL(resolve(upstream, path)).href))[name];
}
async function adaptedOf(name) {
  return (await import(new URL(`./${name}.ts`, import.meta.url).href))[name];
}
const elements = [-Infinity, -1, -0, 0, 1, NaN, Infinity];
const arrays = [[]];
for (let n = 1; n <= 4; n++) for (const a of arrays.filter(a => a.length === n - 1)) for (const v of elements) arrays.push([...a, v]);
const predicates = [x => x > 0, x => Number.isNaN(x), (x, i) => i % 2 === 0, (x, i, a) => a.length > i + 1 && x <= a[i + 1], () => true, () => false];
const sameValues = (a, b) => a.length === b.length && a.every((x, i) => Object.is(x, b[i]));
const counted = new Map();
const count = name => counted.set(name, (counted.get(name) ?? 0) + 1);
for (const [name, path] of [['partition', 'src/array/partition.ts'], ['takeWhile', 'src/array/takeWhile.ts'], ['dropWhile', 'src/array/dropWhile.ts']]) {
  const original = await load(path, name), adapted = await adaptedOf(name);
  for (const xs of arrays) for (const p of predicates) {
    const before = xs.slice();
    assert.deepStrictEqual(adapted(xs, p), original(xs, p));
    assert.ok(sameValues(xs, before));
    count(name);
  }
}
for (const [name, path] of [['difference', 'src/array/difference.ts'], ['intersection', 'src/array/intersection.ts']]) {
  const original = await load(path, name), adapted = await adaptedOf(name);
  for (const xs of arrays) for (const ys of arrays.filter(a => a.length <= 2)) {
    assert.deepStrictEqual(adapted(xs, ys), original(xs, ys));
    count(name);
  }
}
for (const [name, path] of [['compact', 'src/array/compact.ts'], ['uniq', 'src/array/uniq.ts']]) {
  const original = await load(path, name), adapted = await adaptedOf(name);
  for (const xs of arrays) {
    assert.deepStrictEqual(adapted(xs), original(xs));
    count(name);
  }
}
for (const [name, n] of counted) console.log(`${name}: ${n} differential checks against ${commit}`);
