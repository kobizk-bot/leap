import { readdirSync, readFileSync, writeFileSync, appendFileSync, mkdirSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawn, execFileSync } from 'node:child_process';
import YAML from 'yaml';
import { roots, features, workers, fuel, timeoutMs, memoryBytes, nodeArgs, categories } from './config.mjs';

const here = dirname(fileURLToPath(import.meta.url));
if (process.argv.length !== 3) throw new Error('usage: node run.mjs /path/to/test262');
const suite = resolve(process.argv[2]);
const pin = JSON.parse(readFileSync(join(here, 'pin.json'), 'utf8'));
const git = args => execFileSync('git', ['-C', suite, ...args], { encoding: 'utf8' }).trim();
if (git(['rev-parse', 'HEAD']) !== pin.commit) throw new Error(`test262 must be at ${pin.commit}`);
if (git(['status', '--porcelain'])) throw new Error('test262 checkout must be clean');
const report = join(here, 'report');
mkdirSync(report, { recursive: true });
const results = [];
const tasks = [];
const skippedFeatures = {};
function* walk(dir) {
  for (const item of readdirSync(join(suite, dir), { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))) {
    const path = `${dir}/${item.name}`;
    if (item.isDirectory()) yield* walk(path);
    else if (item.name.endsWith('.js') && !item.name.includes('_FIXTURE')) yield path;
  }
}
for (const root of roots) for (const path of walk(root)) {
  const source = readFileSync(join(suite, path), 'utf8');
  const match = /\/\*---([\s\S]*?)---\*\//.exec(source);
  if (!match) throw new Error(`missing metadata: ${path}`);
  // Metadata can use lone CR line endings; preserve the test source byte for byte.
  const meta = YAML.parse(match[1].replace(/\r\n?/g, '\n'));
  const flags = meta.flags ?? [];
  const excluded = (meta.features ?? []).filter(f => !features.has(f));
  for (const feature of excluded) skippedFeatures[feature] = (skippedFeatures[feature] ?? 0) + 1;
  const async = flags.includes('async');
  const flag = ['noStrict', 'raw', 'CanBlockIsTrue'].find(f => flags.includes(f)) ??
    (async && meta.negative ? 'async' : undefined);
  const agent = /\$262\s*\.\s*agent\b/.test(source);
  if (flag || agent || excluded.length) {
    results.push({ path, category: 'skipped', reason: flag ? `flag: ${flag}` : agent ? 'agent test' : `features: ${excluded.join(', ')}` });
  } else {
    tasks.push({ path, includes: [...(meta.includes ?? []), ...(async ? ['doneprintHandle.js'] : [])],
      negative: meta.negative ?? null, async });
  }
}
console.log(`${results.length + tasks.length} tests; ${tasks.length} selected; ${results.length} skipped; ${workers} workers`);
writeFileSync(join(report, 'results.ndjson'), results.map(r => JSON.stringify(r)).join('\n') + '\n');
const temp = mkdtempSync(join(tmpdir(), 'leap-test262-'));
const active = new Set();
function kill(child) {
  try { process.kill(-child.pid, 'SIGKILL'); } catch (error) { if (error.code !== 'ESRCH') throw error; }
}
function cleanup() {
  for (const child of active) kill(child);
  rmSync(temp, { recursive: true, force: true });
}
process.on('SIGINT', () => process.exit(130));
process.on('SIGTERM', () => process.exit(143));
process.on('exit', cleanup);
let next = 0;
let completed = 0;
const started = Date.now();
let lastProgress = started;
async function slot(index) {
  const slotTemp = join(temp, String(index));
  mkdirSync(slotTemp);
  let child;
  function start() {
    const p = spawn('prlimit', [`--as=${memoryBytes}`, '--core=0', '--', process.execPath, ...nodeArgs,
      join(here, 'worker.mjs'), suite, slotTemp], {
      detached: true, stdio: ['ignore', 'ignore', 'pipe', 'ipc'],
      env: { ...process.env, NODE_OPTIONS: nodeArgs.join(' ') },
    });
    active.add(p);
    return p;
  }
  while (next < tasks.length) {
    const task = tasks[next++];
    child ??= start();
    const current = child;
    const result = await new Promise(resolveResult => {
      let stderr = '';
      const onStderr = bytes => { stderr = (stderr + bytes).slice(-2000); };
      const finish = result => {
        clearTimeout(timer);
        current.off('message', onMessage);
        current.off('exit', onExit);
        current.off('error', onError);
        current.stderr.off('data', onStderr);
        resolveResult(result);
      };
      const died = reason => {
        kill(current);
        active.delete(current);
        child = undefined;
        finish({ category: 'resource-limit', reason });
      };
      const onMessage = result => finish(result);
      const onExit = (code, signal) => died(`worker exited ${signal ?? code}: ${stderr}`);
      const onError = error => died(error.message);
      const timer = setTimeout(() => died(`wall time exceeded ${timeoutMs}ms`), timeoutMs);
      current.on('message', onMessage);
      current.once('exit', onExit);
      current.once('error', onError);
      current.stderr.on('data', onStderr);
      current.send(task);
    });
    results.push({ path: task.path, ...result });
    appendFileSync(join(report, 'results.ndjson'), JSON.stringify({ path: task.path, ...result }) + '\n');
    completed++;
    if (Date.now() - lastProgress > 15000) {
      console.log(`${completed}/${tasks.length} processed in ${Math.round((Date.now() - started) / 1000)}s`);
      lastProgress = Date.now();
    }
  }
  if (child) { kill(child); active.delete(child); }
}
await Promise.all(Array.from({ length: workers }, (_, i) => slot(i)));
results.sort((a, b) => a.path.localeCompare(b.path));
const count = () => Object.fromEntries(categories.map(category => [category, 0]));
const total = count();
const directories = {};
const reasons = {};
const early = {};
for (const result of results) {
  total[result.category]++;
  for (let directory = dirname(result.path); directory !== '.'; directory = dirname(directory)) {
    (directories[directory] ??= count())[result.category]++;
  }
  if (result.early) early[result.early] = (early[result.early] ?? 0) + 1;
  if (result.reason) {
    const key = `${result.category}: ${result.reason.replace(/test\.js:\d+:\d+: /g, '').split('\n')[0]}`;
    reasons[key] = (reasons[key] ?? 0) + 1;
  }
}
const semanticsCommit = execFileSync('git', ['-C', here, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();
const lean = readFileSync(resolve(here, '../../lean-toolchain'), 'utf8').trim();
const summary = { pin, semanticsCommit, lean, node: process.version, fuel, workers, timeoutMs, memoryBytes,
  total, early, features: [...features].sort(), excludedFeatures: skippedFeatures,
  directories: Object.fromEntries(Object.entries(directories).sort(([a], [b]) => a.localeCompare(b))),
  reasons: Object.fromEntries(Object.entries(reasons).sort((a, b) => b[1] - a[1])) };
const failures = results.filter(r => ['fail', 'module-incompatible', 'resource-limit'].includes(r.category) || r.early === 'missed');
writeFileSync(join(report, 'results.ndjson'), results.map(r => JSON.stringify(r)).join('\n') + '\n');
writeFileSync(join(report, 'summary.json'), JSON.stringify(summary, null, 2) + '\n');
writeFileSync(join(report, 'failures.json'), JSON.stringify(failures, null, 2) + '\n');
const cell = s => String(s).replaceAll('|', '&#124;').replaceAll('\n', ' ');
writeFileSync(join(report, 'summary.md'), [
  '# test262 results', '',
  `Suite: tc39/test262 at \`${pin.commit}\`. Semantics: \`${semanticsCommit}\`, ${lean}. Node ${process.version}; Lean fuel ${fuel}; ${workers} workers; ${timeoutMs / 1000}s wall time per test; ${memoryBytes / 1024 ** 3} GiB address-space limit per worker and inherited by its children; 256 MiB Node old space.`, '',
  'Each selected positive/runtime-negative test is the official harness and body concatenated as one strict ECMAScript module. These counts describe the subset under module execution; they are not an official test262 conformance score. Frontend rejections and unsupported aborts are separate from JavaScript failures. Node checks every candidate failure using the identical module; an incompatible Node outcome is reported separately.', '',
  `Early negatives: ${Object.entries(early).map(([name, n]) => `${name}: ${n}`).join('; ')}. Only syntax rejections confirmed by Node count as correctly rejected.`, '',
  `| Directory (recursive) | ${categories.join(' | ')} |`,
  `| --- | ${categories.map(() => '---:').join(' | ')} |`,
  `| TOTAL | ${categories.map(c => total[c]).join(' | ')} |`,
  ...Object.entries(summary.directories).map(([path, counts]) => `| ${path} | ${categories.map(c => counts[c]).join(' | ')} |`), '',
  '## Failures and exclusions requiring inspection', '',
  '| Path | Category | Actual | Expected | Node module |', '| --- | --- | --- | --- | --- |',
  ...failures.map(r => `| ${r.path} | ${r.category} | ${cell(r.actual ?? r.reason)} | ${cell(r.expected ?? '')} | ${cell(r.node ?? '')} |`), '',
].join('\n'));
console.log(JSON.stringify({ total, early }, null, 2));
process.exitCode = total.fail || total['resource-limit'] || early.missed ? 1 : 0;
