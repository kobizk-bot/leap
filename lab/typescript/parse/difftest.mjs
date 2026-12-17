import { readdirSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const here = dirname(fileURLToPath(import.meta.url));
const jsrun = resolve(here, '../semantics/.lake/build/bin/jsrun');
const fuel = '10000';
const timeout = 60000;
function run(command, args) {
  const result = spawnSync(command, args, { encoding: 'utf8', timeout, maxBuffer: 16 * 1024 * 1024 });
  if (result.error) throw result.error;
  return result;
}
if (process.argv.length !== 3) {
  console.error('usage: node difftest.mjs DIR');
  process.exit(1);
}
const counts = { pass: 0, fail: 0, unsupported: 0, limit: 0, 'out of fuel': 0 };
const temp = mkdtempSync(join(tmpdir(), 'leap-difftest-'));
try {
  for (const name of readdirSync(resolve(process.argv[2])).filter(f => /\.(js|ts)$/.test(f)).sort()) {
    try {
      const file = resolve(process.argv[2], name);
      const parsed = run(process.execPath, [join(here, 'ts2ast.ts'), file]);
      if (parsed.status !== 0) {
        counts.unsupported++;
        console.log(`unsupported ${name}: ${parsed.stderr.trim()}`);
        continue;
      }
      const astFile = join(temp, 'ast.json');
      writeFileSync(astFile, parsed.stdout);
      const lean = run(jsrun, [astFile, 'main', fuel]);
      if (lean.status !== 0) throw new Error(`jsrun: ${lean.stderr.trim()}`);
      const actual = lean.stdout.trimEnd();
      if (actual === 'out-of-fuel') {
        counts['out of fuel']++; console.log(`out of fuel ${name}`);
        continue;
      }
      if (actual.startsWith('unsupported:')) {
        counts.unsupported++; console.log(`unsupported ${name}: ${actual.slice(12)}`);
        continue;
      }
      if (actual.startsWith('limit:')) {
        counts.limit++; console.log(`limit ${name}: ${actual.slice(6)}`);
        continue;
      }
      const node = run(process.execPath, [join(here, 'node-run.mjs'), file]);
      if (node.status !== 0) throw new Error(`Node: ${node.stderr.trim()}`);
      const expected = node.stdout.trimEnd();
      if (actual === expected) {
        counts.pass++; console.log(`pass ${name}`);
      } else {
        counts.fail++; console.log(`fail ${name}\n  Node:  ${expected}\n  Lean:  ${actual}`);
      }
    } catch (e) {
      counts.fail++; console.log(`fail ${name}: ${e.message}`);
    }
  }
  console.log(Object.entries(counts).map(([k, v]) => `${k}: ${v}`).join(', '));
  process.exitCode = counts.fail ? 1 : 0;
} catch (e) {
  console.error(e.message); process.exitCode = 1;
} finally {
  rmSync(temp, { recursive: true, force: true });
}
