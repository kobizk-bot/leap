// Runs the typing tests: every program under accept/ and the sorting examples must type check;
// every program under reject/ must pass TypeScript's checks and be rejected by the typing layer
// with the message on its first line (`// expect: line:column: message`). Needs `npm ci` in
// ../../../parse and `lake build` in ../.. first.
import { spawnSync } from 'node:child_process';
import { readdirSync, readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const frontend = resolve(here, '../../../parse/ts2ast.ts');
const checker = resolve(here, '../../.lake/build/bin/jstypecheck');
const tmp = mkdtempSync(join(tmpdir(), 'leap-types-'));
process.on('exit', () => rmSync(tmp, { recursive: true, force: true }));

const run = (cmd, args) => spawnSync(cmd, args, { encoding: 'utf8' });
function typecheck(file) {
  const typed = run(process.execPath, [frontend, '--typed', file]);
  if (typed.status !== 0) return { ok: false, out: typed.stderr.trim() };
  const json = join(tmp, 'typed.json');
  writeFileSync(json, typed.stdout);
  const result = run(checker, [json]);
  if (result.status === 2) throw new Error(`${file}: ${result.stderr}`);
  return { ok: result.status === 0, out: result.stdout.trim() };
}

const ts = dir => readdirSync(join(here, dir)).filter(f => f.endsWith('.ts')).sort().map(f => join(here, dir, f));
let failures = 0;
for (const file of [...ts('accept'), ...ts('../../../examples/sorting')]) {
  const { ok, out } = typecheck(file);
  if (ok) console.log(`accept ${file}\n  ${out.split('\n').join('\n  ')}`);
  else { failures++; console.log(`FAIL accept ${file}\n  ${out}`); }
}
for (const file of ts('reject')) {
  const expected = /^\/\/ expect: (.*)$/m.exec(readFileSync(file, 'utf8'))?.[1];
  const untyped = run(process.execPath, [frontend, file]);
  if (untyped.status !== 0) { failures++; console.log(`FAIL reject ${file}: TypeScript rejects it\n  ${untyped.stderr.trim()}`); continue; }
  const { ok, out } = typecheck(file);
  const message = out.startsWith(file + ':') ? out.slice(file.length + 1) : out;
  if (!ok && message === expected) console.log(`reject ${file}\n  ${message}`);
  else { failures++; console.log(`FAIL reject ${file}\n  expected: ${expected}\n  got:      ${ok ? 'accepted' : message}`); }
}
console.log(failures ? `${failures} failures` : 'all passed');
process.exitCode = failures ? 1 : 0;
