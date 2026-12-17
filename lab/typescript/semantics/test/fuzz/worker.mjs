import { parentPort, workerData } from 'node:worker_threads';
import { spawn } from 'node:child_process';
import { writeFileSync, readFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createInterface } from 'node:readline';
import { createContext, Script, SourceTextModule } from 'node:vm';
import { translate } from '../../../parse/ts2ast.ts';
import { generate } from './generate.mjs';
import { minimize } from './minimize.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const file = join(workerData.temp, `worker-${workerData.id}.js`);
const cache = new Map();
const serializer = readFileSync(resolve(here, '../../../parse/serialize.mjs'), 'utf8').replace(/^export /gm, '');
const serializeScript = new Script(serializer);
const callScript = new Script('try { serialize(Reflect.apply(__fuzzMain, undefined, [])); } catch (value) { "throw:" + serialize(value); }');
const throwScript = new Script('"throw:" + serialize(__fuzzThrown)');

/** Each SourceTextModule and serializer share a fresh realm, including Error and Symbol intrinsics. */
async function nodeOutcome(source) {
  const context = createContext();
  serializeScript.runInContext(context, { timeout: 60000 });
  try {
    const module = new SourceTextModule(source, { context });
    await module.link(() => { throw new Error('frontend accepted an import'); });
    await module.evaluate({ timeout: 60000 });
    context.__fuzzMain = module.namespace.main;
    return callScript.runInContext(context, { timeout: 60000 });
  } catch (value) {
    if (value?.code === 'ERR_SCRIPT_EXECUTION_TIMEOUT') throw value;
    context.__fuzzThrown = value;
    return throwScript.runInContext(context, { timeout: 60000 });
  }
}

// The Lean process calls the same runExport and Outcome.serialize definitions as jsrun.
const lean = spawn('lake', ['env', 'lean', '--run', 'test/fuzz/Batch.lean'], { cwd: resolve(here, '../..'), stdio: ['pipe', 'pipe', 'pipe'] });
let pending, failure, stderr = '', stopping = false;
const ready = new Promise((resolve, reject) => { pending = { resolve, reject }; });
const lines = createInterface({ input: lean.stdout });
lean.stderr.setEncoding('utf8').on('data', text => { stderr += text; });
lines.on('line', line => {
  const waiter = pending; pending = undefined;
  try {
    const value = JSON.parse(line);
    if (!waiter) throw new Error('unsolicited Lean response');
    value.error ? waiter.reject(new Error(value.error)) : waiter.resolve(value);
  } catch (error) { waiter?.reject(error); }
});
lean.on('error', error => { failure = error; pending?.reject(error); });
lean.on('exit', code => { if (!stopping) { failure = new Error(`Lean exited ${code}: ${stderr}`); pending?.reject(failure); } });
async function leanOutcome(module) {
  await ready;
  if (failure) throw failure;
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => { lean.kill('SIGKILL'); reject(new Error('Lean evaluator exceeded sixty seconds')); }, 60000);
    pending = { resolve(value) { clearTimeout(timer); resolve(value.result); }, reject(error) { clearTimeout(timer); reject(error); } };
    lean.stdin.write(JSON.stringify(module) + '\n');
  });
}

async function evaluate(source) {
  if (cache.has(source)) return cache.get(source);
  writeFileSync(file, source);
  let module;
  try { module = translate(file); }
  catch (error) {
    const result = { category: 'frontend-rejected', reason: error.message.replaceAll(file, '<program>') };
    cache.set(source, result); return result;
  }
  const [actual, expected] = await Promise.all([leanOutcome(module), nodeOutcome(source)]);
  let result;
  if (actual === 'out-of-fuel') result = { category: 'out-of-fuel', reason: '100000 fuel' };
  else if (actual.startsWith('unsupported:')) result = { category: 'unsupported', reason: actual.slice('unsupported:'.length).trim() };
  else if (actual.startsWith('limit:')) result = { category: 'limit', reason: actual.slice('limit:'.length).trim() };
  else result = { category: actual === expected ? 'pass' : 'mismatch', node: expected, lean: actual };
  cache.set(source, result);
  return result;
}

parentPort.on('message', async task => {
  try {
    if (task.kind === 'stop') {
      stopping = true; lean.kill('SIGKILL'); lines.close();
      parentPort.postMessage({ stopped: true }); return;
    }
    if (task.kind === 'generate') {
      const program = generate(task.seed, task.index);
      const result = await evaluate(program.source);
      parentPort.postMessage({ ...program, ...result });
    } else if (task.kind === 'minimize') {
      const reduced = await minimize(task.source, evaluate);
      parentPort.postMessage({ ...task, ...reduced });
    } else if (task.kind === 'evaluate') parentPort.postMessage(await evaluate(task.source));
    else throw new Error(`unknown task ${task.kind}`);
    if (cache.size > 50000) cache.clear();
  } catch (error) { parentPort.postMessage({ error: `${JSON.stringify({ kind: task.kind, seed: task.seed, index: task.index })}\n${error.stack}` }); }
});
