import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { translate } from '../../../parse/ts2ast.ts';
import { matches, memoryBytes, timeoutMs } from './config.mjs';

const here = dirname(fileURLToPath(import.meta.url));
function evaluate(source, fuel) {
  const temp = mkdtempSync(join(tmpdir(), 'leap-test262-check-'));
  try {
    const file = join(temp, 'test.js');
    writeFileSync(file, source);
    const ast = join(temp, 'ast.json');
    writeFileSync(ast, JSON.stringify(translate(file)));
    return JSON.parse(execFileSync('prlimit', [`--as=${memoryBytes}`, '--core=0', '--',
      resolve(here, '../../.lake/build/bin/jsrun'), ast, '--module', String(fuel)], {
      encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL',
    }));
  } finally { rmSync(temp, { recursive: true, force: true }); }
}

test('module mode evaluates the body without an export and preserves thrown values', () => {
  assert.deepEqual(evaluate('const value = 42;', 1000), { status: 'completed', output: [] });
  assert.deepEqual(evaluate('throw 42;', 1000), { status: 'threw', value: 'n:4045000000000000', errorType: null, output: [] });
});

test('asynchronous tests pass when their output reports completion after the job queue', () => {
  const done = 'function $DONE(e) { console.log(e ? "Test262:AsyncTestFailure:" + e : "Test262:AsyncTestComplete"); }\n';
  assert(matches(evaluate(done + 'Promise.resolve().then(() => $DONE());', 1000), null, true));
  assert(!matches(evaluate(done + 'Promise.reject(1).then(() => $DONE(), $DONE);', 1000), null, true));
  assert(!matches(evaluate(done + 'new Promise(() => {}).then(() => $DONE());', 1000), null, true));
  assert.deepEqual(evaluate('await new Promise(r => setTimeout(r, 1)); throw 1;', 1000).status, 'threw');
});

test('runtime negatives recognize native and user-defined error constructors', () => {
  assert(matches(evaluate('throw new TypeError("message");', 1000), { type: 'TypeError' }));
  assert(matches(evaluate('function Test262Error() {} throw new Test262Error();', 1000), { type: 'Test262Error' }));
  assert(!matches(evaluate('throw new RangeError();', 1000), { type: 'TypeError' }));
});

test('unsupported aborts and fuel exhaustion are not JavaScript exceptions', () => {
  const unsupported = evaluate('Math.random();', 1000);
  assert.deepEqual(unsupported, { status: 'unsupported', reason: 'implementation-defined Math.random' });
  assert(!matches(unsupported, { type: 'TypeError' }));
  const exhausted = evaluate('while (true) {}', 20);
  assert.deepEqual(exhausted, { status: 'out-of-fuel' });
  assert(!matches(exhausted, { type: 'TypeError' }));
});
