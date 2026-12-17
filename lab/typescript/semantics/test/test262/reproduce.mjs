import { readdirSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { translate } from '../../../parse/ts2ast.ts';
import { fuel, timeoutMs, memoryBytes, nodeArgs, readable } from './config.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const temp = mkdtempSync(join(tmpdir(), 'leap-test262-repro-'));
const results = [];
try {
  for (const name of readdirSync(join(here, 'repros')).filter(name => name.endsWith('.js')).sort()) {
    const file = join(here, 'repros', name);
    const ast = join(temp, 'ast.json');
    writeFileSync(ast, JSON.stringify(translate(file)));
    function run(command, args) {
      return execFileSync('prlimit', [`--as=${memoryBytes}`, '--core=0', '--', command, ...args], {
        encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL',
        env: { ...process.env, NODE_OPTIONS: nodeArgs.join(' ') },
      }).trimEnd();
    }
    const node = run(process.execPath, [...nodeArgs, resolve(here, '../../../parse/node-run.mjs'), file]);
    let lean;
    try {
      lean = run(resolve(here, '../../.lake/build/bin/jsrun'), [ast, 'main', String(fuel)]);
    } catch (error) {
      lean = `process failure: ${error.signal ?? error.status}: ${String(error.stderr).trim()}`;
    }
    results.push({ file: `repros/${name}`, node, lean, readableNode: readable(node), readableLean: readable(lean) });
    console.log(`${name}\n  Node: ${readable(node)}\n  Lean: ${readable(lean)}`);
  }
  writeFileSync(join(here, 'report/reproductions.json'), JSON.stringify(results, null, 2) + '\n');
} finally {
  rmSync(temp, { recursive: true, force: true });
}
