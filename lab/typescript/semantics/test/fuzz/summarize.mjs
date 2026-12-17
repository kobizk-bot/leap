import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { resolve, join } from 'node:path';
import { gzipSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import ts from '../../../parse/node_modules/typescript/lib/typescript.js';
import { generate } from './generate.mjs';

const [outputText, ...inputs] = process.argv.slice(2);
if (!outputText || !inputs.length) throw new Error('usage: node test/fuzz/summarize.mjs NEW_OUTPUT_DIRECTORY RUN_DIRECTORY ...');
const output = resolve(outputText);
const counts = { pass: 0, mismatch: 0, unsupported: 0, limit: 0, 'out-of-fuel': 0, 'frontend-rejected': 0 };
const reasons = {}, byFamily = {}, sources = new Set(), cases = new Set(), outcomes = [], reductions = [], runs = [];
const roots = { 'binding-elision': [], 'assignment-elision': [], 'node-sealed-function': [] };
const hash = source => createHash('sha256').update(source).digest('hex');
function classify(source) {
  const root = ts.createSourceFile('witness.js', source, ts.ScriptTarget.ESNext, true, ts.ScriptKind.JS);
  let binding = false, assignment = false;
  function visit(node) {
    if (ts.isArrayBindingPattern(node) && node.elements.some(ts.isOmittedExpression)) binding = true;
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isArrayLiteralExpression(node.left) && node.left.elements.some(ts.isOmittedExpression)) assignment = true;
    ts.forEachChild(node, visit);
  }
  visit(root);
  if (binding && !assignment) return 'binding-elision';
  if (assignment && !binding) return 'assignment-elision';
  if (source.includes('Object.seal(') && source.includes('Object.isFrozen(')) return 'node-sealed-function';
  throw new Error('witness needs specification triage:\n' + source);
}
for (const inputText of inputs) {
  const input = resolve(inputText), summary = JSON.parse(readFileSync(join(input, 'summary.json'), 'utf8'));
  if (runs.length) {
    for (const key of ['commit', 'node', 'lean', 'fuel', 'sources']) assert.deepEqual(summary[key], runs[0][key]);
  }
  const records = readFileSync(join(input, 'programs.jsonl'), 'utf8').trim().split('\n').map(JSON.parse).sort((a, b) => a.index - b.index);
  assert.equal(records.length, summary.count, 'incomplete campaign');
  const recounted = Object.fromEntries(Object.keys(counts).map(k => [k, 0]));
  for (const [index, record] of records.entries()) {
    assert.equal(record.index, index, 'missing or duplicate program index');
    assert.equal(record.seed, summary.seed);
    const key = `${record.seed}:${record.index}`;
    assert.ok(!cases.has(key), 'overlapping campaigns'); cases.add(key);
    const program = generate(record.seed, record.index);
    assert.equal(program.family, record.family);
    const sourceHash = hash(program.source); sources.add(sourceHash);
    assert.ok(Object.hasOwn(counts, record.category));
    counts[record.category]++; recounted[record.category]++;
    byFamily[record.family] ??= Object.fromEntries(Object.keys(counts).map(k => [k, 0]));
    byFamily[record.family][record.category]++;
    if (record.reason) reasons[record.reason] = (reasons[record.reason] ?? 0) + 1;
    outcomes.push({ ...record, sourceHash });
    if (record.category !== 'mismatch') continue;
    const name = String(index).padStart(6, '0');
    assert.equal(readFileSync(join(input, 'mismatches', `${name}.js`), 'utf8'), program.source);
    const source = readFileSync(join(input, 'mismatches', `${name}.min.js`), 'utf8');
    const reduced = JSON.parse(readFileSync(join(input, 'mismatches', `${name}.min.json`), 'utf8'));
    assert.equal(reduced.category, 'mismatch'); assert.notEqual(reduced.node, reduced.lean);
    assert.equal(reduced.key, hash(source).slice(0, 16));
    const cause = classify(source);
    roots[cause].push(key);
    reductions.push({ seed: record.seed, index, family: record.family, cause,
      original: { source: program.source, node: record.node, lean: record.lean },
      minimized: { ...reduced, source },
    });
  }
  assert.deepEqual(recounted, summary.counts);
  runs.push(summary);
}
assert.equal(reductions.length, counts.mismatch);
mkdirSync(output, { recursive: false });
const writeJson = (name, value) => writeFileSync(join(output, name), JSON.stringify(value, null, 2) + '\n');
const writeLines = (name, values) => writeFileSync(join(output, name), gzipSync(values.map(v => JSON.stringify(v) + '\n').join(''), { level: 9 }));
writeJson('runs.json', runs);
writeJson('summary.json', { programs: outcomes.length, distinctSources: sources.size, counts, reasons, byFamily,
  minimized: reductions.length, distinctMinima: new Set(reductions.map(r => r.minimized.key)).size,
  rootCounts: Object.fromEntries(Object.entries(roots).map(([k, v]) => [k, v.length])),
});
writeJson('triage.json', roots);
writeLines('outcomes.jsonl.gz', outcomes);
writeLines('reductions.jsonl.gz', reductions);
console.log(JSON.stringify({ programs: outcomes.length, distinctSources: sources.size, counts, minimized: reductions.length }));
