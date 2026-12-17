export const roots = [
  'test/language',
  ...['Array', 'Object', 'String', 'Number', 'Math', 'JSON', 'Boolean', 'Error', 'Function',
    'NativeErrors', 'parseInt', 'parseFloat', 'isNaN', 'isFinite', 'Symbol', 'Map', 'Set', 'Iterator',
    'ArrayIteratorPrototype', 'StringIteratorPrototype', 'MapIteratorPrototype',
    'SetIteratorPrototype', 'Promise', 'GeneratorPrototype', 'GeneratorFunction', 'AsyncFunction',
    'AggregateError', 'RegExp', 'RegExpStringIteratorPrototype'].map(name => `test/built-ins/${name}`),
];

// These features can occur in the subset; individual APIs can still abort as unsupported.
export const features = new Set([
  'arrow-function', 'class', 'class-fields-public', 'class-static-fields-public',
  'coalesce-expression', 'computed-property-names', 'const',
  'default-parameters', 'destructuring-assignment', 'destructuring-binding', 'error-cause', 'exponentiation',
  'for-of', 'hashbang', 'json-superset', 'let', 'numeric-separator-literal',
  'object-rest', 'object-spread', 'optional-catch-binding', 'optional-chaining', 'rest-parameters', 'super', 'template',
  'array-find-from-last', 'array-grouping', 'Array.prototype.at', 'Array.prototype.flat',
  'Array.prototype.flatMap', 'Array.prototype.includes', 'Array.prototype.values',
  'change-array-by-copy', 'Error.isError', 'Math.sumPrecise',
  'Object.fromEntries', 'Object.hasOwn', 'Object.is', 'stable-array-sort',
  'string-trimming', 'String.fromCodePoint', 'String.prototype.at',
  'String.prototype.endsWith', 'String.prototype.includes', 'String.prototype.isWellFormed',
  'String.prototype.replaceAll', 'String.prototype.trimEnd', 'String.prototype.trimStart',
  'String.prototype.toWellFormed', 'u180e', 'well-formed-json-stringify',
  'Symbol', 'Symbol.hasInstance', 'Symbol.isConcatSpreadable', 'Symbol.iterator', 'Symbol.match',
  'Symbol.matchAll', 'Symbol.prototype.description', 'Symbol.replace', 'Symbol.search',
  'Symbol.species', 'Symbol.split', 'Symbol.toPrimitive', 'Symbol.toStringTag',
  'Symbol.unscopables', 'Map', 'Set', 'set-methods',
  'generators', 'async-functions', 'top-level-await', 'Promise', 'Promise.prototype.finally',
  'Promise.allSettled', 'Promise.any', 'promise-with-resolvers', 'promise-try', 'AggregateError',
  'export-star-as-namespace-from-module', 'arbitrary-module-namespace-names',
  'regexp-dotall', 'regexp-lookbehind', 'regexp-named-groups', 'regexp-match-indices',
  'regexp-v-flag', 'regexp-modifiers', 'regexp-duplicate-named-groups', 'String.prototype.matchAll',
  'RegExp.escape', 'regexp-unicode-property-escapes',
]);

export const workers = 12;
export const fuel = 10000;
export const timeoutMs = 20000;
export const memoryBytes = 4 * 1024 ** 3;
export const nodeArgs = ['--max-old-space-size=256', '--max-semi-space-size=16', '--disable-wasm-trap-handler'];
export const categories = ['pass', 'fail', 'unsupported', 'limit', 'frontend-rejected', 'out-of-fuel',
  'resource-limit', 'module-incompatible', 'early-negative', 'skipped'];

// Serialized UTF-16 strings are made readable in reports; the raw outcome is retained too.
export function readable(value) {
  return value.replace(/"([0-9a-f]*)"/g, (_, hex) => JSON.stringify(
    Array.from({ length: hex.length / 4 }, (_, i) => String.fromCharCode(parseInt(hex.slice(i * 4, i * 4 + 4), 16))).join('')));
}

// The host's `print` for asynchronous tests, whose $DONE (harness/doneprintHandle.js) prints
// their completion.
export const asyncPrelude = 'function print(message) { console.log(message); }\n';

// An asynchronous test passes when the module completes and its output reports completion.
export function matches(outcome, negative, async = false) {
  if (async) return outcome.status === 'completed' && outcome.output.includes('Test262:AsyncTestComplete') &&
    !outcome.output.some(line => line.startsWith('Test262:AsyncTestFailure'));
  if (!negative) return outcome.status === 'completed';
  return outcome.status === 'threw' && outcome.errorType === negative.type;
}
