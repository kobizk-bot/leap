import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, writeFileSync, rmSync, readFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { resolve, join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Worker } from 'node:worker_threads';
import { spawnSync } from 'node:child_process';
import { generate, families } from './generate.mjs';
import { translate } from '../../../parse/ts2ast.ts';

const here = dirname(fileURLToPath(import.meta.url));

test('seed/index reproduction and balanced scenario coverage', () => {
  const forward = Array.from({ length: 1000 }, (_, index) => generate(20261106, index));
  for (let index = 999; index >= 0; index--) assert.deepEqual(generate(20261106, index), forward[index]);
  assert.equal(new Set(forward.slice(0, families.length).map(p => p.family)).size, families.length);
  assert.notEqual(generate(1, 0).source, generate(2, 0).source);
  assert.ok(forward.every(p => p.source.length < 5000));
});

test('every scenario translates through the actual frontend', () => {
  const temp = mkdtempSync(join(tmpdir(), 'leap-fuzz-test-'));
  try {
    for (let index = 0; index < families.length; index++) {
      const program = generate(20261106, index);
      const file = join(temp, 'module.js');
      writeFileSync(file, program.source);
      assert.doesNotThrow(() => translate(file), program.family);
    }
  } finally { rmSync(temp, { recursive: true, force: true }); }
});

test('pipeline classification, realm isolation, and mismatch-preserving reduction', async () => {
  const temp = mkdtempSync(join(tmpdir(), 'leap-fuzz-test-'));
  const worker = new Worker(new URL('./worker.mjs', import.meta.url), { execArgv: ['--experimental-vm-modules', '--disable-warning=ExperimentalWarning'], workerData: { temp, id: 0 } });
  function request(task) {
    return new Promise((resolve, reject) => {
      const message = result => { worker.off('error', error); result.error ? reject(new Error(result.error)) : resolve(result); };
      const error = err => { worker.off('message', message); reject(err); };
      worker.once('message', message); worker.once('error', error); worker.postMessage(task);
    });
  }
  const evaluate = source => request({ kind: 'evaluate', source });
  try {
    assert.equal((await evaluate('export function main(){return [NaN,-0,"\\ud800",,Symbol("x")];}')).category, 'pass');
    assert.equal((await evaluate('export async function* main(){}')).category, 'frontend-rejected');
    const unsupported = await evaluate('export function main(){return "a".localeCompare("b");}');
    assert.equal(unsupported.category, 'unsupported');
    assert.match(unsupported.reason, /locale-sensitive/);
    assert.equal((await evaluate('Array.prototype.x=1;export function main(){return [].x;}')).category, 'pass');
    const freshRealm = await evaluate('export function main(){return [].x;}');
    assert.equal(freshRealm.category, 'pass');
    assert.equal(freshRealm.node, 'u');
    // Compare every grammar family against the existing process-based oracles.
    for (let index = 0; index < families.length; index++) {
      const program = generate(20261106, index);
      const file = join(temp, 'reference.js'), ast = file + '.json';
      writeFileSync(file, program.source); writeFileSync(ast, JSON.stringify(translate(file)));
      const node = spawnSync(process.execPath, [resolve(here, '../../../parse/node-run.mjs'), file], { encoding: 'utf8', timeout: 5000 });
      const lean = spawnSync(resolve(here, '../../.lake/build/bin/jsrun'), [ast, 'main', '100000'], { encoding: 'utf8', timeout: 5000 });
      assert.equal(node.status, 0, node.stderr); assert.equal(lean.status, 0, lean.stderr);
      const batch = await evaluate(program.source), actual = lean.stdout.trimEnd();
      if (actual.startsWith('unsupported:')) assert.equal(batch.category, 'unsupported', program.family);
      else {
        assert.equal(batch.node, node.stdout.trimEnd(), program.family);
        assert.equal(batch.lean, actual, program.family);
      }
    }
    // Node reports a sealed function frozen although its `prototype` stays writable (node-deviations/sealed-function.js).
    const source = 'export function main(){const noise=[1,2,3];const f=function(){};Object.seal(f);return [Object.isFrozen(f),noise];}';
    assert.equal((await evaluate(source)).category, 'mismatch');
    const reduced = await request({ kind: 'minimize', source });
    assert.equal(reduced.category, 'mismatch');
    assert.ok(!reduced.source.includes("noise"));
    assert.ok(reduced.attempts > 0);
    assert.notEqual(reduced.node, reduced.lean);
    assert.deepEqual(await evaluate(reduced.source), { category: 'mismatch', node: reduced.node, lean: reduced.lean });
  } finally {
    await request({ kind: 'stop' });
    await worker.terminate();
    rmSync(temp, { recursive: true, force: true });
  }
});


test('campaign resumes missing indices without duplicating completed outcomes', () => {
  const temp = mkdtempSync(join(tmpdir(), 'leap-fuzz-test-'));
  const output = join(temp, 'run');
  function run() {
    const result = spawnSync(process.execPath, [join(here, 'run.mjs'), '20261106', '3', '1', output], { encoding: 'utf8', timeout: 120000 });
    assert.equal(result.status, 0, result.stderr);
  }
  try {
    run();
    const log = join(output, 'programs.jsonl');
    const records = readFileSync(log, 'utf8').trim().split('\n').map(JSON.parse);
    assert.equal(records.length, 3);
    writeFileSync(log, records.filter(r => r.index !== 1).map(r => JSON.stringify(r) + '\n').join(''));
    run();
    const resumed = readFileSync(log, 'utf8').trim().split('\n').map(JSON.parse);
    assert.deepEqual(resumed.map(r => r.index).sort(), [0, 1, 2]);
    assert.equal(JSON.parse(readFileSync(join(output, 'metadata.json'), 'utf8')).executions.length, 2);
    const summary = JSON.parse(readFileSync(join(output, 'summary.json'), 'utf8'));
    assert.equal(Object.values(summary.counts).reduce((a, b) => a + b, 0), 3);
  } finally { rmSync(temp, { recursive: true, force: true }); }
});
