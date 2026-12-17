import { Worker } from 'node:worker_threads';
import { mkdirSync, mkdtempSync, writeFileSync, appendFileSync, rmSync, readFileSync, existsSync } from 'node:fs';
import { availableParallelism, tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { families } from './generate.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const [seedText, countText, jobsText, outputText] = process.argv.slice(2);
if (process.argv.length !== 6 || !/^\d+$/.test(seedText) || !/^\d+$/.test(countText) || !/^\d+$/.test(jobsText)) {
  console.error('usage: node test/fuzz/run.mjs SEED COUNT JOBS OUTPUT_DIRECTORY');
  process.exit(1);
}
const seed = Number(seedText), count = Number(countText), jobs = Number(jobsText), output = resolve(outputText);
if (!Number.isSafeInteger(seed) || seed < 0 || seed > 0xffffffff || !Number.isSafeInteger(count) || count < 1 || !Number.isSafeInteger(jobs) || jobs < 1 || jobs > availableParallelism()) throw new Error('invalid seed, count, or jobs');
const resuming = existsSync(output);
if (!resuming) { mkdirSync(output); mkdirSync(join(output, 'mismatches')); }
const workers = [];
let interrupted = false;
for (const signal of ['SIGINT', 'SIGTERM']) process.once(signal, () => {
  interrupted = true;
  for (const worker of workers) worker.postMessage({ kind: 'stop' });
});
const counts = { pass: 0, mismatch: 0, unsupported: 0, limit: 0, 'out-of-fuel': 0, 'frontend-rejected': 0 };
const reasons = {}, byFamily = Object.fromEntries(families.map(f => [f, { ...counts }]));
const started = Date.now();
const execution = {
  seed, count, jobs, fuel: 100000, evaluatorTimeoutMs: 60000, node: process.version,
  commit: execFileSync('git', ['rev-parse', 'HEAD'], { cwd: here, encoding: 'utf8' }).trim(),
  lean: readFileSync(resolve(here, '../../lean-toolchain'), 'utf8').trim(),
  families,
  sources: Object.fromEntries(['generate.mjs', 'minimize.mjs', 'worker.mjs', 'run.mjs', 'Batch.lean'].map(name => [name, createHash('sha256').update(readFileSync(join(here, name))).digest('hex')])),
};
const metadata = resuming ? JSON.parse(readFileSync(join(output, 'metadata.json'), 'utf8')) : { ...execution, executions: [] };
for (const key of ['seed', 'count', 'node', 'lean', 'fuel']) {
  if (metadata[key] !== execution[key]) throw new Error(`resume changes ${key}`);
}
for (const key of ['generate.mjs', 'minimize.mjs', 'Batch.lean']) {
  if (metadata.sources[key] !== execution.sources[key]) throw new Error(`resume changes ${key}`);
}
if (resuming && execFileSync('git', ['diff', metadata.commit, '--', 'JS', 'JSRun.lean', 'lean-toolchain', '../parse'], { cwd: resolve(here, '../..'), encoding: 'utf8' }).trim()) throw new Error('resume changes the frontend or semantics');
metadata.executions.push(execution);
writeFileSync(join(output, 'metadata.json'), JSON.stringify(metadata, null, 2) + '\n');
const log = join(output, 'programs.jsonl');
const records = resuming ? readFileSync(log, 'utf8').trim().split('\n').filter(Boolean).map(JSON.parse) : [];
const done = new Set();
const mismatches = [];
for (const record of records) {
  if (record.seed !== seed || record.index < 0 || record.index >= count || done.has(record.index)) throw new Error('invalid resume record');
  done.add(record.index); counts[record.category]++; byFamily[record.family][record.category]++;
  if (record.reason) reasons[record.reason] = (reasons[record.reason] ?? 0) + 1;
  if (record.category === 'mismatch') mismatches.push({ ...record, source: readFileSync(join(output, 'mismatches', String(record.index).padStart(6, '0') + '.js'), 'utf8') });
}
let completed = records.length, nextIndex = 0;
if (resuming) console.log(`resuming ${completed}/${count}`);
function saveSummary() {
  writeFileSync(join(output, 'summary.json'), JSON.stringify({ ...metadata, counts, reasons, byFamily, elapsedSeconds: (Date.now() - started) / 1000 }, null, 2) + '\n');
}
function request(worker, task) {
  return new Promise((resolve, reject) => {
    function cleanup() { worker.off('message', message); worker.off('error', error); worker.off('exit', exited); }
    function message(result) { cleanup(); result.error ? reject(new Error(result.error)) : resolve(result); }
    function error(err) { cleanup(); reject(err); }
    function exited(code) { cleanup(); reject(new Error(`worker exited ${code}`)); }
    worker.once('message', message); worker.once('error', error); worker.once('exit', exited);
    if (worker.threadId === -1) { exited(-1); return; }
    worker.postMessage(task);
  });
}

const temp = mkdtempSync(join(tmpdir(), 'leap-fuzz-'));
try {
  for (let id = 0; id < jobs; id++) workers.push(new Worker(new URL('./worker.mjs', import.meta.url), { execArgv: ['--experimental-vm-modules', '--disable-warning=ExperimentalWarning'], workerData: { id, temp } }));
  await Promise.all(workers.map(async worker => {
    for (;;) {
      while (done.has(nextIndex)) nextIndex++;
      const index = nextIndex++;
      if (index >= count) return;
      const result = await request(worker, { kind: 'generate', seed, index });
      if (interrupted) return;
      const { source, ...record } = result;
      counts[result.category]++; byFamily[result.family][result.category]++;
      if (result.reason) reasons[result.reason] = (reasons[result.reason] ?? 0) + 1;
      appendFileSync(log, JSON.stringify(record) + '\n');
      if (result.category === 'mismatch') {
        const name = String(index).padStart(6, '0');
        writeFileSync(join(output, 'mismatches', `${name}.js`), source);
        writeFileSync(join(output, 'mismatches', `${name}.json`), JSON.stringify(record, null, 2) + '\n');
        mismatches.push(result);
      }
      completed++;
      if (completed % 250 === 0 || completed === count) { saveSummary(); console.log(`${completed}/${count} ${JSON.stringify(counts)}`); }
    }
  }));
  if (interrupted) throw new Error('campaign interrupted');
  // Group scheduling gives each worker related reductions and a reusable evaluation cache.
  mismatches.sort((a, b) => a.family.localeCompare(b.family) || a.index - b.index);
  let nextMismatch = 0, minimized = 0;
  await Promise.all(workers.map(async worker => {
    for (;;) {
      const index = nextMismatch++;
      if (index >= mismatches.length) return;
      const program = mismatches[index];
      const existingName = String(program.index).padStart(6, '0');
      if (existsSync(join(output, 'mismatches', `${existingName}.min.js`)) && existsSync(join(output, 'mismatches', `${existingName}.min.json`))) { minimized++; continue; }
      const result = await request(worker, { kind: 'minimize', ...program });
      if (interrupted) return;
      const key = createHash('sha256').update(result.source).digest('hex').slice(0, 16);
      const name = String(program.index).padStart(6, '0');
      writeFileSync(join(output, 'mismatches', `${name}.min.js`), result.source);
      const { source, ...record } = result;
      writeFileSync(join(output, 'mismatches', `${name}.min.json`), JSON.stringify({ ...record, key }, null, 2) + '\n');
      minimized++;
      if (minimized % 10 === 0 || minimized === mismatches.length) console.log(`minimized ${minimized}/${mismatches.length}`);
    }
  }));
  if (interrupted) throw new Error('campaign interrupted');
  saveSummary();
  console.log(JSON.stringify({ counts, mismatchesMinimized: mismatches.length, elapsedSeconds: (Date.now() - started) / 1000 }));
} finally {
  await Promise.allSettled(workers.map(w => request(w, { kind: 'stop' })));
  await Promise.all(workers.map(w => w.terminate()));
  rmSync(temp, { recursive: true, force: true });
}
