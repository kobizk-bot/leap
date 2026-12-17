import assert from 'node:assert/strict';
import { test } from 'node:test';
import { mkdtempSync, readdirSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';
import { translate, translateModule } from './ts2ast.ts';
import { translateTyped } from './typed.ts';
import { serialize, serializeString, numberBits } from './serialize.mjs';

const moduleOf = file => translateModule(file).module;
const units = s => Array.from(s, c => c.charCodeAt(0));

const here = dirname(fileURLToPath(import.meta.url));
const corpus = resolve(here, '../semantics/test/programs');
const runner = resolve(here, '../semantics/.lake/build/bin/jsrun');
function fixture(extension, source, action) {
  const dir = mkdtempSync(join(tmpdir(), 'leap-parser-test-'));
  const file = join(dir, 'fixture.' + extension);
  try { writeFileSync(file, source); return action(file); }
  finally { rmSync(dir, { recursive: true, force: true }); }
}
function tags(value, result) {
  if (!value || typeof value !== 'object') return;
  if (value.tag) result.add(value.tag);
  for (const v of Object.values(value)) tags(v, result);
}

test('corpus covers every syntax constructor and operator, and Lean decodes every module', () => {
  const found = new Set();
  const names = [corpus, join(corpus, 'classes'), join(corpus, 'generators'), join(corpus, 'async'), join(corpus, 'regexp')].flatMap(dir => readdirSync(dir).filter(f => /\.(js|ts)$/.test(f)).map(f => join(dir, f)));
  assert.ok(names.length >= 60);
  for (const name of names) {
    const ast = translate(name);
    tags(ast, found);
    fixture('json', JSON.stringify(ast), file => {
      const result = spawnSync(runner, [file, 'main', '0'], { encoding: 'utf8' });
      assert.equal(result.error, undefined, name);
      assert.equal(result.status, 0, `${name}: ${result.stderr}`);
      assert.equal(result.stdout, 'out-of-fuel\n', name);
    });
  }
  for (const tag of `class classDecl superMember superIndex superCall optionalChain method field get set classConstructor normal arrow num str bool null undefined template ident this array object function unary binary logical cond assign update member index call new seq expr spread hole init lit computed default mk decl funDecl block empty if while doWhile for forOf return break continue throw try labeled switch neg plus not bitNot typeof void add sub mul div rem exp lt gt le ge strictEq strictNe looseEq looseNe bitAnd bitOr bitXor shl sar shr instanceof in and or nullish var let const generator generatorMethod async asyncArrow asyncMethod yield yieldStar await regexp`.split(' ')) {
    assert.ok(found.has(tag), `missing constructor/operator ${tag}`);
  }
});

test('CLI prints JSON and reports failures on stderr', () => {
  const file = join(corpus, 'bool_true.js');
  const result = spawnSync(process.execPath, [join(here, 'ts2ast.ts'), file], { encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(JSON.parse(result.stdout), translate(file));
  fixture('js', 'class X { #x; }', file => {
    const bad = spawnSync(process.execPath, [join(here, 'ts2ast.ts'), file], { encoding: 'utf8' });
    assert.equal(bad.status, 1);
    assert.equal(bad.stdout, '');
    assert.match(bad.stderr, /fixture\.js:1:11: private names are unsupported/);
  });
});

test('binary64 and UTF-16 literals preserve engine values', () => {
  const ast = fixture('js', 'export function main() { return [0.1, 0xFF, 0b10, 1_000, 9007199254740993, "\\ud800😀", `a${true}b`]; }', moduleOf);
  const array = ast.body[0].args[1].args[3][0].args[0];
  const elements = array.args[0];
  assert.deepEqual(elements.slice(0, 5).map(e => e.args[0].args[0]), [0.1, 255, 2, 1000, 9007199254740992].map(numberBits));
  assert.deepEqual(elements[5].args[0].args[0], [0xd800, 0xd83d, 0xde00]);
  assert.deepEqual(elements[6].args[0].args[0], [[97], [98]]);
});

test('regular expression literals keep their source text, and Lean rejects their early errors', () => {
  const ast = fixture('js', 'export function main() { return [/a\\/[/]\\u{61}/giu, /(?<x>)/]; }', moduleOf);
  const [first, second] = ast.body[0].args[1].args[3][0].args[0].args[0].map(e => e.args[0]);
  assert.deepEqual(first, { tag: 'regexp', args: [[...'a\\/[/]\\u{61}'].map(c => c.charCodeAt(0)), [...'giu'].map(c => c.charCodeAt(0))] });
  assert.deepEqual(second.args[1], []);
  // Both frontends reject these literals too: Node's syntax check for JavaScript, TypeScript's for TypeScript.
  for (const [pattern, flags] of [['(', ''], ['a', 'gg'], ['[b-a]', ''], ['(?<x>a)(?<x>b)', ''], ['\\k<y>(?<x>a)', ''], ['a{2,1}', ''], ['\\2(a)', 'u'], ['[\\w-a]', 'u'], ['[^\\p{RGI_Emoji}]', 'v']]) {
    const literal = { tag: 'regexp', args: [units(pattern), units(flags)] };
    const module = { body: [{ tag: 'expr', args: [literal] }], requests: [], imports: [], exports: [], indirectExports: [], starExports: [] };
    fixture('json', JSON.stringify({ modules: [{ file: 'a.js', module, resolved: [] }] }), file => {
      const result = spawnSync(runner, [file, 'main', '0'], { encoding: 'utf8' });
      assert.equal(result.status, 1, pattern);
      assert.match(result.stderr, /invalid regular expression/, pattern);
    });
  }
});

test('undefined is a literal only when it denotes the realm binding', () => {
  const global = moduleOf(join(corpus, 'global_undefined.js'));
  const shadow = moduleOf(join(corpus, 'shadow_undefined.js'));
  assert.equal(global.body[0].args[1].args[3][0].args[0].tag, 'undefined');
  assert.deepEqual(shadow.body[0].args[1].args[3][1].args[0], { tag: 'ident', args: ['undefined'] });
  const assigned = fixture('js', 'export function main() { undefined = true; }', moduleOf);
  assert.deepEqual(assigned.body[0].args[1].args[3][0].args[0].args[1], { tag: 'ident', args: ['undefined'] });
});

test('strict TypeScript checking and type erasure', () => {
  fixture('ts', 'export function main(): boolean { const x: number = "bad"; return true; }', file => {
    assert.throws(() => moduleOf(file), /fixture\.ts:1:\d+: Type 'string' is not assignable to type 'number'/);
  });
  fixture('ts', 'export function main(x) { return x; }', file => {
    assert.throws(() => moduleOf(file), /implicitly has an 'any' type/);
  });
  assert.doesNotThrow(() => fixture('js', 'export function main(x) { return x.missing; }', moduleOf));
  assert.doesNotThrow(() => moduleOf(join(corpus, 'types.ts')));
  assert.doesNotThrow(() => moduleOf(join(corpus, 'assertions.ts')));
});

test('unsupported syntax and ECMAScript early errors have source locations', () => {
  for (const source of [
    'async function* f() {}', 'const o = { async *m() {} };',
    'delete x.a;',
    'import x from "x";', 'export * from "x";', 'export {x} from "x";', 'import "./missing.js";',
    'import x = require("x");', 'for (const x in {}) {}', 'for await (const x of []) {}',
    'let x; x &&= true;', 'let x; x ||= true;', 'let x; x ??= true;',
    'const x = 1n;', 'const x = tag`a`;', 'const x = import("x");',
    'const x = new.target;', 'const x = super.a;', 'debugger;',
    'const x = eval("true");', 'using x = {};',
    'const x = true; const x = false;', 'return true;', 'break missing;',
    'continue;', 'let x: boolean = true;', 'export {missing};',
  ]) fixture('js', source, file => assert.throws(() => moduleOf(file), /fixture\.js:\d+:\d+: /, source));
});

test('serialization matches JS.serialize for supported values', () => {
  assert.equal(serialize([undefined, null, true, false, , -0, NaN, Infinity, '\ud800']), '[u,null,true,false,,n:8000000000000000,n:nan,n:7ff0000000000000,"d800"]');
  assert.equal(serializeString('😀'), '"d83dde00"');
  assert.equal(serialize({z: true, 10: false, 2: null, a: undefined}), '{"0032":null,"00310030":false,"007a":true,"0061":u}');
  assert.equal(serialize(() => true), 'function');
  assert.equal(serialize(new Error('x')), 'error:"004500720072006f0072"');
  const cyclic = {}; cyclic.self = cyclic;
  assert.equal(serialize(cyclic), '{"00730065006c0066":'.repeat(8) + '…' + '}'.repeat(8));
  const nested = []; let outer = nested;
  for (let i = 0; i < 8; i++) outer = [outer];
  assert.equal(serialize(outer), '['.repeat(8) + '…' + ']'.repeat(8));
});

test('Node runner catches thrown values, including module initialization, and erases TypeScript', () => {
  for (const [ext, source, expected] of [
    ['js', 'export function main() { throw true; }', 'throw:true\n'],
    ['js', 'throw null; export function main() {}', 'throw:null\n'],
    ['ts', 'export function main(): boolean { return <boolean>true; }', 'true\n'],
  ]) fixture(ext, source, file => {
    const result = spawnSync(process.execPath, [join(here, 'node-run.mjs'), file], { encoding: 'utf8' });
    assert.equal(result.status, 0, result.stderr);
    assert.equal(result.stdout, expected);
  });
});

test('differential harness reports out of fuel without running an infinite Node program', () => {
  fixture('js', 'export function main() { for (;;) {} }', file => {
    const result = spawnSync(process.execPath, [join(here, 'difftest.mjs'), dirname(file)], { encoding: 'utf8', timeout: 70000 });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, /out of fuel fixture\.js/);
    assert.match(result.stdout, /pass: 0, fail: 0, unsupported: 0, limit: 0, out of fuel: 1/);
  });
});

const astNode = (tag, ...args) => ({ tag, args });
const ident = name => astNode('ident', name);
const prop = name => astNode('lit', Array.from(name, c => c.charCodeAt(0)));
function expression(source) {
  return fixture('js', `export function main() { return ${source}; }`, moduleOf).body[0].args[1].args[3][0].args[0];
}

test('classes preserve heritage, constructor kind, member kinds, names, and element order', () => {
  const ast = fixture('js', `export class Box extends Object {
    constructor(x) { super(); this.value = x; }
    value;
    static count = 0;
    get current() { return this.value; }
    set current(x) { this.value = x; }
    ['read']() { return super.toString(); }
  }`, moduleOf);
  assert.deepEqual(ast.exports, [['Box', 'Box']]);
  const [name, cls] = ast.body[0].args;
  assert.equal(name, 'Box');
  assert.equal(cls.tag, 'mk');
  const [heritage, ctor, members] = cls.args;
  assert.deepEqual(heritage, ident('Object'));
  assert.deepEqual(ctor.args.slice(0, 3), [null, [ident('x')], null]);
  assert.deepEqual(ctor.args[4], astNode('classConstructor'));
  assert.deepEqual(ctor.args[3][0], astNode('expr', astNode('superCall', [])));
  assert.deepEqual(members.slice(0, 2), [astNode('field', false, prop('value'), null), astNode('field', true, prop('count'), astNode('num', numberBits(0)))]);
  assert.deepEqual(members.slice(2).map(m => [m.tag, m.args[0], m.args[1].tag, m.args[3].args[0], m.args[3].args[4].tag]), [
    ['method', false, 'get', null, 'method'], ['method', false, 'set', null, 'method'], ['method', false, 'method', null, 'method'],
  ]);
  assert.deepEqual(members[4].args[2], astNode('computed', astNode('str', [114, 101, 97, 100])));
  assert.deepEqual(expression('class Named {}'), astNode('class', 'Named', astNode('mk', null, null, [])));
  assert.deepEqual(expression('class {}'), astNode('class', null, astNode('mk', null, null, [])));
  const staticCtor = expression('class { static constructor() {} }').args[1];
  assert.equal(staticCtor.args[1], null);
  assert.deepEqual(staticCtor.args[2], [astNode('method', true, astNode('method'), prop('constructor'), astNode('mk', null, [], null, [], astNode('method')))]);
});

test('object accessors and methods have method kind and no function binding name', () => {
  const props = expression('({ get value() { return 1; }, set value(x) {}, read() {} })').args[0];
  assert.deepEqual(props.map(p => [p.tag, p.args[0].tag, p.args[2].args[0], p.args[2].args[4].tag]), [
    ['method', 'get', null, 'method'], ['method', 'set', null, 'method'], ['method', 'method', null, 'method'],
  ]);
  assert.deepEqual(props[0].args[2].args[1], []);
  assert.deepEqual(props[1].args[2].args[1], [ident('x')]);
});

test('optional chains group ordinary links, nest at each question dot, and stop at parentheses', () => {
  const chain = (base, ...links) => astNode('optionalChain', base, links);
  const member = name => astNode('member', name);
  const call = astNode('call', []);
  for (const [source, expected] of [
    ['a?.b.c()', chain(ident('a'), member('b'), member('c'), call)],
    ['a.b?.()', chain(astNode('member', ident('a'), 'b'), call)],
    ['a?.b?.c()', chain(chain(ident('a'), member('b')), member('c'), call)],
    ['a?.[k](...xs)', chain(ident('a'), astNode('index', ident('k')), astNode('call', [astNode('spread', ident('xs'))]))],
    ['(a?.b).c', astNode('member', chain(ident('a'), member('b')), 'c')],
    ['(a?.b)()', astNode('call', chain(ident('a'), member('b')), [])],
    ['a?.b().c?.()', chain(chain(ident('a'), member('b'), call, member('c')), call)],
  ]) assert.deepEqual(expression(source), expected, source);
  fixture('ts', 'export function main(a: {b?: {c: number}} | null) { return a?.b!!.c; }', file => {
    const result = moduleOf(file).body[0].args[1].args[3][0].args[0];
    assert.deepEqual(result, chain(ident('a'), member('b'), member('c')));
  });
});

test('destructuring assignment uses literal targets with defaults, holes, nested patterns and property rest targets', () => {
  const target = expression('([a, , {x: obj.x = 1}, ...rest] = input)').args[1];
  assert.deepEqual(target, astNode('array', [astNode('expr', ident('a')), astNode('hole'),
    astNode('expr', astNode('object', [astNode('init', prop('x'), astNode('assign', null, astNode('member', ident('obj'), 'x'), astNode('num', numberBits(1))))])),
    astNode('spread', ident('rest'))]));
  assert.deepEqual(expression('({a = 1, [k]: [b], ...obj.rest} = input)').args[1], astNode('object', [
    astNode('init', prop('a'), astNode('assign', null, ident('a'), astNode('num', numberBits(1)))),
    astNode('init', astNode('computed', ident('k')), astNode('array', [astNode('expr', ident('b'))])),
    astNode('spread', astNode('member', ident('obj'), 'rest')),
  ]));
  assert.deepEqual(expression('([undefined] = input)').args[1], astNode('array', [astNode('expr', ident('undefined'))]));
});

test('TypeScript class modifiers, generics, optional fields and implements erase', () => {
  const tsSource = `interface Readable<T> { read(): T }
    export class Box<T> implements Readable<T> {
      public readonly value: T;
      private extra?: T;
      protected static count: number = 0;
      public constructor(value: T) { this.value = value; }
      public read(): T { return this.value; }
      protected echo<U>(x: U): U { return x; }
    }`;
  const jsSource = `export class Box {
    value; extra; static count = 0;
    constructor(value) { this.value = value; }
    read() { return this.value; }
    echo(x) { return x; }
  }`;
  assert.deepEqual(fixture('ts', tsSource, moduleOf), fixture('js', jsSource, moduleOf));
});

test('unrepresentable class elements and invalid super uses are rejected at their source locations', () => {
  for (const [ext, source, message] of [
    ['js', 'class X { #x; }', /private names/],
    ['js', 'class X { #x; m() { return this.#x; } }', /private names/],
    ['js', 'class X { static {} }', /unsupported class element/],
    ['ts', 'class X { accessor x = 1; }', /unsupported modifier accessor/],
    ['ts', 'class X { constructor(private x: number) {} }', /unsupported modifier private/],
    ['ts', 'function dec(value: Function) {} @dec class X {}', /decorators/],
    ['js', 'const x = super.a;', /super/],
    ['js', 'class X { m() { function f() { return super.a; } } }', /super/],
    ['js', 'class X { m() { super(); } }', /super/],
    ['js', 'class X { x = super(); }', /super/],
    ['js', 'class X { [super.x]() {} }', /super/],
  ]) fixture(ext, source, file => {
    assert.throws(() => moduleOf(file), error => /fixture\.(ts|js):\d+:\d+: /.test(error.message) && message.test(error.message), source);
  });
  for (const source of [
    'class X extends Object { constructor() { (() => super())(); } }',
    'class X { m() { return () => super.x; } x = super.x; static x = super.x; }',
    'const x = { get a() { return super.a; }, set a(v) { super.a = v; } };',
    'const x = { m() { return class { [super.x]() {} }; } };',
  ]) assert.doesNotThrow(() => fixture('js', source, moduleOf), source);
});

test('arguments identifiers translate and serialization inspects accessor descriptors', () => {
  assert.doesNotThrow(() => fixture('js', 'export function main() { return arguments.length; }', moduleOf));
  const object = {};
  Object.defineProperty(object, 'x', {enumerable: true, get() {throw new Error('getter called');}});
  const array = [];
  Object.defineProperty(array, '0', {get() {throw new Error('getter called');}});
  assert.equal(serialize(object), '{"0078":accessor}');
  assert.equal(serialize(array), '[accessor]');
});

test('typed mode keeps the module and annotates functions, bindings and literals by path', () => {
  const file = resolve(here, '../examples/sorting/insert.ts');
  const typed = translateTyped(file).modules[0];
  assert.deepEqual(typed.module, moduleOf(file));
  assert.deepEqual(typed.resolved, []);
  const at = path => typed.types.find(([p]) => p.join() === path.join())?.[1];
  const numberArray = { tag: 'array', args: [{ tag: 'number', args: [] }, false] };
  assert.deepEqual(at([2, 1]), { tag: 'fn', args: [[], { tag: 'unknown', args: [] }, [{ tag: 'number', args: [] }, numberArray], null, numberArray] });
  assert.deepEqual(at([2, 1, 1, 1]), numberArray);
  assert.ok(typed.positions.length > typed.types.length);
  fixture('ts', 'export function main(x: any): number { return x; }', file => {
    const [fn] = translateTyped(file).modules[0].types;
    const unknown = { tag: 'unknown', args: [] };
    assert.deepEqual(fn, [[0, 1], { tag: 'fn', args: [[], unknown, [unknown], null, { tag: 'number', args: [] }] }]);
  });
});

test('typed mode translates the module graph, with the positions of the requests', () => {
  const typed = translateTyped(resolve(here, '../examples/sorting/sort.ts'));
  assert.equal(typed.modules.length, 2);
  assert.deepEqual(typed.modules[0].resolved, [['./insert.ts', 1]]);
  assert.deepEqual(typed.modules[0].requestPositions, [[1, 1]]);
  assert.deepEqual(typed.modules[1].module, moduleOf(resolve(here, '../examples/sorting/insert.ts')));
});

test('a module graph has its modules, resolved requests and export entries sorted as ParseModule sorts them', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-parser-test-'));
  try {
    writeFileSync(join(dir, 'main.js'), [
      "import d, { a as b } from './lib.js';",
      "import * as ns from './lib.js';",
      "export { b, ns, b as c };",
      "export * from './other.js';",
      "export * as all from './other.js';",
      "export { x as y } from './lib.js';",
      "export default function () {}",
    ].join('\n'));
    writeFileSync(join(dir, 'lib.js'), "export const a = 1, x = 2;\nexport default class {}\n");
    writeFileSync(join(dir, 'other.js'), "import './lib.js';\nexport let o = 1;\nexport default o + 1;\n");
    const program = translate(join(dir, 'main.js'));
    assert.deepEqual(program.modules.map(m => m.file), ['main.js', 'lib.js', 'other.js']);
    assert.deepEqual(program.modules.map(m => m.resolved), [[['./lib.js', 1], ['./other.js', 2]], [], [['./lib.js', 1]]]);
    const name = n => ({ tag: 'name', args: [n] });
    const [main, lib, other] = program.modules.map(m => m.module);
    assert.deepEqual(main.requests, ['./lib.js', './other.js']);
    assert.deepEqual(main.imports, [
      { moduleRequest: './lib.js', importName: name('default'), localName: 'd' },
      { moduleRequest: './lib.js', importName: name('a'), localName: 'b' },
      { moduleRequest: './lib.js', importName: { tag: 'namespaceObject', args: [] }, localName: 'ns' }]);
    assert.deepEqual(main.exports, [['ns', 'ns'], ['default', 'default']]);
    assert.deepEqual(main.indirectExports, [
      { exportName: 'b', moduleRequest: './lib.js', importName: name('a') },
      { exportName: 'c', moduleRequest: './lib.js', importName: name('a') },
      { exportName: 'all', moduleRequest: './other.js', importName: { tag: 'namespaceObject', args: [] } },
      { exportName: 'y', moduleRequest: './lib.js', importName: name('x') }]);
    assert.deepEqual(main.starExports, ['./other.js']);
    assert.deepEqual(main.body.map(s => [s.tag, s.args[0]]), [['funDecl', 'default']]);
    assert.deepEqual(lib.body.map(s => s.tag), ['decl', 'classDecl']);
    assert.deepEqual(lib.body[1].args[0], 'default');
    assert.deepEqual(other.body[1].args[1][0][0], { tag: 'ident', args: ['default'] });
  } finally { rmSync(dir, { recursive: true, force: true }); }
});
