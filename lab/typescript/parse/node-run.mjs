import { resolve } from 'node:path';
import { existsSync, readFileSync } from 'node:fs';
import { registerHooks } from 'node:module';
import { pathToFileURL } from 'node:url';
import { format, types } from 'node:util';
import { serialize, serializeString } from './serialize.mjs';

// The output trace of console.log, and the outcome, serialized once the event loop is empty.
const output = [];
let outcome;
console.log = function log(...args) { output.push(format(...args)); };
function print() {
  process.stdout.write(output.map(line => 'log:' + serializeString(line) + '\n').join('') + (outcome ? outcome() : 'pending') + '\n');
}
// The host does not track unhandled rejections; an uncaught exception ends the run.
process.on('unhandledRejection', () => {});
process.on('uncaughtException', value => {
  outcome = () => 'throw:' + serialize(value);
  process.exit(0);
});
process.on('exit', () => {
  print();
  process.exitCode = 0;
});

// Every module of the program is an ECMAScript module, whatever the surrounding package type;
// TypeScript modules are erased as the frontend erases them without a project, imports unused as
// values included, and a `.js` specifier in one names the `.ts` file when there is no `.js` file.
const ts = (await import('typescript')).default;
registerHooks({
  resolve(specifier, context, next) {
    if (context.parentURL?.endsWith('.ts') && specifier.endsWith('.js') && (specifier.startsWith('./') || specifier.startsWith('../'))) {
      const js = new URL(specifier, context.parentURL);
      if (!existsSync(js)) return next(specifier.slice(0, -3) + '.ts', context);
    }
    return next(specifier, context);
  },
  load(url, context, next) {
    if (!url.startsWith('file:')) return next(url, context);
    let source = readFileSync(new URL(url), 'utf8');
    if (url.endsWith('.ts')) {
      source = ts.transpileModule(source, {
        compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
      }).outputText;
    }
    return { format: 'module', source, shortCircuit: true };
  },
});

let result;
try {
  const module = await import(pathToFileURL(resolve(process.argv[2])).href);
  result = Reflect.apply(module.main, undefined, []);
} catch (value) {
  outcome = () => 'throw:' + serialize(value);
}
if (!outcome) {
  try {
    const value = types.isPromise(result) ? await result : result;
    outcome = () => serialize(value);
  } catch (value) {
    outcome = () => 'throw:' + serialize(value);
  }
}
