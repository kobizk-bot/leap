import { readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const here = dirname(fileURLToPath(import.meta.url));
const corpus = resolve(here, '../programs/fuzz-found');
const expectations = JSON.parse(readFileSync(join(corpus, 'expectations.json'), 'utf8'));
const temp = mkdtempSync(join(tmpdir(), 'leap-fuzz-regressions-'));
let failures = 0;
function run(command, args) {
  const result = spawnSync(command, args, { encoding: 'utf8', timeout: 60000 });
  if (result.error || result.status !== 0) throw new Error(result.error?.message ?? result.stderr);
  return result.stdout.trimEnd();
}
try {
  for (const entry of expectations) {
    const file = join(corpus, entry.file), ast = join(temp, 'module.json');
    writeFileSync(ast, run(process.execPath, [resolve(here, '../../../parse/ts2ast.ts'), file]));
    const node = run(process.execPath, [resolve(here, '../../../parse/node-run.mjs'), file]);
    const lean = run(resolve(here, '../../.lake/build/bin/jsrun'), [ast, 'main', '100000']);
    const ok = node === entry.node && lean === entry.specification;
    if (!ok) failures++;
    console.log(`${ok ? 'pass' : 'FAIL'} ${entry.file}\n  Node: ${node}\n  Lean: ${lean}\n  spec: ${entry.specification}${entry.owner === 'node' ? '\n  Node deviation from ECMA-262' : ''}`);
  }
  console.log(`${expectations.length} regressions, ${failures} failures`);
  process.exitCode = failures ? 1 : 0;
} finally { rmSync(temp, { recursive: true, force: true }); }
