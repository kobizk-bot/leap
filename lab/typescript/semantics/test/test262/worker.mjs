import { readFileSync, writeFileSync, mkdirSync, rmSync, existsSync } from 'node:fs';
import { basename, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { translate } from '../../../parse/ts2ast.ts';
import { fuel, timeoutMs, matches, readable, asyncPrelude } from './config.mjs';

const here = fileURLToPath(new URL('.', import.meta.url));
const [suite, temp] = process.argv.slice(2);
const jsrun = resolve(here, '../../.lake/build/bin/jsrun');
const harness = new Map();
function include(name) {
  if (!harness.has(name)) harness.set(name, readFileSync(join(suite, 'harness', name), 'utf8'));
  return harness.get(name);
}
function run(command, args) {
  const result = spawnSync(command, args, { encoding: 'utf8', timeout: timeoutMs,
    killSignal: 'SIGKILL', maxBuffer: 2 * 1024 ** 2 });
  if (result.error || result.signal || result.status !== 0) {
    throw new Error(`${command}: ${result.error?.code ?? result.signal ?? `exit ${result.status}`}: ${result.stderr?.slice(0, 2000)}`);
  }
  return result.stdout.trimEnd();
}

// The modules a test imports, transitively, by relative specifier from its directory: the test
// itself is the assembled source, the others are copied unchanged, keeping their names.
const specifier = /(?:\bfrom|\bimport)\s*(['"])(\.\.?\/[^'"]+)\1/g;
function stage(path, combined) {
  const dir = join(temp, 'test');
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir);
  const file = join(dir, basename(path));
  writeFileSync(file, combined);
  const pending = [[combined, dirname(path)]];
  const seen = new Set([basename(path)]);
  while (pending.length) {
    const [text, from] = pending.pop();
    for (const [, , spec] of text.matchAll(specifier)) {
      const target = join(from, spec);
      if (dirname(target) !== dirname(path) || seen.has(basename(target))) continue;
      seen.add(basename(target));
      if (!existsSync(join(suite, target))) continue;
      const fixture = readFileSync(join(suite, target), 'utf8');
      writeFileSync(join(dir, basename(target)), fixture);
      pending.push([fixture, dirname(target)]);
    }
  }
  return file;
}

process.on('message', task => {
  try {
    const { path, includes, negative, async } = task;
    const source = readFileSync(join(suite, path), 'utf8');
    const early = negative?.phase === 'parse';
    const combined = early ? source : (async ? asyncPrelude : '') +
      [...new Set(['assert.js', 'sta.js', ...includes])].map(include).join('\n') + '\n' + source;
    const file = stage(path, combined);
    let ast;
    try {
      ast = translate(file);
    } catch (error) {
      const reason = error.message.replaceAll(dirname(file) + '/', '');
      // A rejection is an early error only for syntax the subset covers, confirmed by Node on the
      // module the diagnostic is about.
      const [, failing, message] = /^([^:]+\.js):\d+:\d+: (.*)/s.exec(reason) ?? [];
      const syntaxRejection = failing && !/unsupported|outside Expr\.assign|requires an identifier|only relative module specifiers|cannot find module/.test(message);
      if (!negative || !['parse', 'resolution'].includes(negative.phase)) {
        process.send({ category: 'frontend-rejected', reason });
        return;
      }
      const check = spawnSync(process.execPath, ['--check', '--input-type=module'], {
        input: failing ? readFileSync(join(dirname(file), failing), 'utf8') : source,
        encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL' });
      if (check.error || check.signal) throw new Error(`early-error oracle: ${check.error?.code ?? check.signal}`);
      process.send({ category: 'early-negative', reason,
        early: check.status !== 0 && syntaxRejection ? 'correctly-rejected' : 'unsupported-or-module-only',
        node: check.status === 0 ? 'syntax accepted' : 'syntax rejected' });
      return;
    }
    const astFile = join(temp, 'ast.json');
    writeFileSync(astFile, JSON.stringify(ast));
    // The semantics decodes a regular expression literal by parsing its pattern and rejects one
    // with an early error, as a parser does.
    const regExpRejection = result => result.status !== 0 && /invalid regular expression/.test(result.stderr) ? result.stderr.trim() : null;
    if (early) {
      // A negative for the Script goal, such as one using `import`, can be a valid module.
      const check = spawnSync(process.execPath, ['--check', '--input-type=module'], { input: source, encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL' });
      if (check.error || check.signal) throw new Error(`early-error oracle: ${check.error?.code ?? check.signal}`);
      // Zero fuel decodes the program without evaluating it.
      const decoded = spawnSync(jsrun, [astFile, '--module', '0'], { encoding: 'utf8', timeout: timeoutMs, killSignal: 'SIGKILL' });
      if (decoded.error || decoded.signal) throw new Error(`jsrun: ${decoded.error?.code ?? decoded.signal}`);
      const rejection = regExpRejection(decoded);
      if (rejection) {
        process.send({ category: 'early-negative', reason: rejection,
          early: check.status !== 0 ? 'correctly-rejected' : 'unsupported-or-module-only',
          node: check.status === 0 ? 'syntax accepted' : 'syntax rejected' });
        return;
      }
      process.send({ category: 'early-negative', early: check.status === 0 ? 'unsupported-or-module-only' : 'missed',
        reason: 'frontend accepted an early negative', expected: `${negative.phase}: ${negative.type}`,
        node: check.status === 0 ? 'syntax accepted' : 'syntax rejected' });
      return;
    }
    const evaluated = spawnSync(jsrun, [astFile, '--module', String(fuel)], { encoding: 'utf8', timeout: timeoutMs,
      killSignal: 'SIGKILL', maxBuffer: 2 * 1024 ** 2 });
    const rejection = regExpRejection(evaluated);
    if (rejection) {
      process.send({ category: 'frontend-rejected', reason: rejection });
      return;
    }
    if (evaluated.error || evaluated.signal || evaluated.status !== 0) {
      throw new Error(`${jsrun}: ${evaluated.error?.code ?? evaluated.signal ?? `exit ${evaluated.status}`}: ${evaluated.stderr?.slice(0, 2000)}`);
    }
    const outcome = JSON.parse(evaluated.stdout.trimEnd());
    if (outcome.status === 'out-of-fuel') {
      process.send({ category: 'out-of-fuel', reason: outcome.status });
      return;
    }
    if (outcome.status === 'unsupported' || outcome.status === 'limit') {
      process.send({ category: outcome.status, reason: outcome.reason });
      return;
    }
    const expected = async ? 'Test262:AsyncTestComplete' : negative ? `throw ${negative.type}` : 'normal completion';
    if (matches(outcome, negative, async)) {
      process.send({ category: 'pass', outcome, expected });
      return;
    }
    // Confirm the expected outcome with the identical module in an isolated Node realm.
    const node = JSON.parse(run(process.execPath, [join(here, 'node-module.mjs'), file]));
    const display = result => (result.status === 'completed' ? 'normal completion'
      : result.status === 'pending' ? 'pending'
      : `throw:${readable(result.value)} (${result.errorType ?? 'non-error'})`) +
      (result.output?.length ? ` output ${JSON.stringify(result.output)}` : '');
    process.send({ category: matches(node, negative, async) ? 'fail' : 'module-incompatible',
      outcome, actual: display(outcome), expected, node: display(node) });
  } catch (error) {
    process.send({ category: 'resource-limit', reason: error.message });
  }
});
