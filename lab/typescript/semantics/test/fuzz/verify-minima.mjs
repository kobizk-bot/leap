import { readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir, availableParallelism } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { gunzipSync } from 'node:zlib';
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { translate } from '../../../parse/ts2ast.ts';

if (process.argv.length !== 4) throw new Error('usage: node test/fuzz/verify-minima.mjs REDUCTIONS.jsonl.gz NEW_OUTPUT.json');
const here = dirname(fileURLToPath(import.meta.url));
const records = gunzipSync(readFileSync(resolve(process.argv[2]))).toString().trim().split('\n').map(JSON.parse);
const minima = new Map();
for (const record of records) {
  const m = record.minimized, hash = createHash('sha256').update(m.source).digest('hex');
  if (minima.has(hash)) {
    const previous = minima.get(hash);
    assert.equal(previous.node, m.node); assert.equal(previous.lean, m.lean);
  }
  minima.set(hash, { ...m, hash });
}
const temp = mkdtempSync(join(tmpdir(), 'leap-fuzz-verify-'));
function run(command, args) {
  return new Promise((resolve, reject) => {
    const child = spawn(command, args, { stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '', stderr = '';
    const timer = setTimeout(() => { child.kill('SIGKILL'); reject(new Error('reference evaluator exceeded sixty seconds')); }, 60000);
    child.stdout.setEncoding('utf8').on('data', chunk => { stdout += chunk; });
    child.stderr.setEncoding('utf8').on('data', chunk => { stderr += chunk; });
    child.on('error', reject);
    child.on('close', code => { clearTimeout(timer); code === 0 ? resolve(stdout.trimEnd()) : reject(new Error(stderr)); });
  });
}
const queue = [...minima.values()], verified = [];
let next = 0;
try {
  await Promise.all(Array.from({ length: Math.min(8, availableParallelism()) }, async (_, id) => {
    for (;;) {
      const m = queue[next++];
      if (!m) return;
      const file = join(temp, `worker-${id}.js`), ast = file + '.json';
      writeFileSync(file, m.source); writeFileSync(ast, JSON.stringify(translate(file)));
      const [node, lean] = await Promise.all([
        run(process.execPath, [resolve(here, '../../../parse/node-run.mjs'), file]),
        run(resolve(here, '../../.lake/build/bin/jsrun'), [ast, 'main', '100000']),
      ]);
      assert.equal(node, m.node, m.hash); assert.equal(lean, m.lean, m.hash); assert.notEqual(node, lean);
      verified.push({ hash: m.hash, node, lean });
    }
  }));
  verified.sort((a, b) => a.hash.localeCompare(b.hash));
  writeFileSync(resolve(process.argv[3]), JSON.stringify({ node: process.version, verified }, null, 2) + '\n', { flag: 'wx' });
  console.log(`verified ${verified.length} distinct minima with the original process-based runners`);
} finally { rmSync(temp, { recursive: true, force: true }); }
