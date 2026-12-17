import assert from 'node:assert/strict';
import { test } from 'node:test';
import { mkdtempSync, mkdirSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import ts from 'typescript';
import { translate, translateModule } from './ts2ast.ts';
import { translateTyped } from './typed.ts';

function projectTest(action) {
  const root = mkdtempSync(join(tmpdir(), 'leap-project-test-'));
  const put = (name, text) => { const file = join(root, name); mkdirSync(join(file, '..'), { recursive: true }); writeFileSync(file, text); return file; };
  try { action(root, put); } finally { rmSync(root, { recursive: true, force: true }); }
}

function checkTyped(root, text, put) {
  const ast = join(root, 'typed.json');
  writeFileSync(ast, JSON.stringify(translateTyped(put('main.ts', text))));
  const result = spawnSync(resolve(import.meta.dirname, '../semantics/.lake/build/bin/jstypecheck'), [ast], { encoding: 'utf8' });
  assert.equal(result.error, undefined);
  return result;
}

test('project discovery resolves extends, paths, .ts imports, module resolution and lib', () => projectTest((root, put) => {
  put('base.json', JSON.stringify({ compilerOptions: { target: 'ESNext', lib: ['ESNext'], strict: true, module: 'ESNext', moduleResolution: 'Bundler', allowImportingTsExtensions: true, baseUrl: '.', paths: { '@api/*': ['src/*'] } } }));
  put('tsconfig.json', '{"extends":"./base.json"}');
  put('src/value.ts', 'export const n = 1; export type Value = number;');
  const file = put('src/main.ts', "import type { Value } from '@api/value.ts'; export function main(x: Value): number { return x + Array.from([1]).length; }");
  const tr = translateModule(file);
  assert.equal(tr.program.getCompilerOptions().moduleResolution, ts.ModuleResolutionKind.Bundler);
  assert.deepEqual(tr.module.exports, [['main', 'main']]);
  assert.doesNotThrow(() => translateTyped(file));
  put('src/main.ts', "import { n } from '@api/value.ts'; export const main = n;");
  const graph = translate(file);
  assert.deepEqual(graph.modules.map(m => [m.file, m.resolved]), [['main.ts', [['@api/value.ts', 1]]], ['value.ts', []]]);
  assert.deepEqual(graph.modules[0].module.imports, [{ moduleRequest: '@api/value.ts', importName: { tag: 'name', args: ['n'] }, localName: 'n' }]);
  put('src/main.ts', 'export const main = document;');
  assert.throws(() => translate(file), /Cannot find name 'document'/);
  put('tsconfig.json', '{"extends":"./base.json","compilerOptions":{"allowJs":true,"checkJs":true}}');
  put('src/broken.js', '/** @type {number} */ export const n = "wrong";');
  put('src/main.ts', "import { n } from './broken.js'; export const value = n;");
  assert.throws(() => translate(file), /broken\.js:1:\d+: Type 'string' is not assignable/);
}));

test('explicit projects and CLI use their settings and report config errors', () => projectTest((root, put) => {
  const config = put('custom.json', '{"compilerOptions":{"strict":false,"target":"ESNext","types":[]}}');
  const file = put('main.ts', 'export function main(x) { return x; }');
  assert.throws(() => translate(file), /implicitly has an 'any' type/);
  assert.doesNotThrow(() => translate(file, config));
  const cli = spawnSync(process.execPath, [join(import.meta.dirname, 'ts2ast.ts'), '--project', config, file], { encoding: 'utf8' });
  assert.equal(cli.status, 0, cli.stderr);
  assert.deepEqual(JSON.parse(cli.stdout), translate(file, config));
  assert.throws(() => translate(file, join(root, 'missing.json')), /Cannot read file/);
  put('custom.json', '{"extends":"missing-package/tsconfig.json"}');
  assert.throws(() => translate(file, config), /not found/);
  put('custom.json', '{"compilerOptions":{"target":"wrong"}}');
  assert.throws(() => translate(file, config), /Argument for '--target'/);
}));

test('erased declarations match TypeScript emission, including exports and abstract members', () => projectTest((root, put) => {
  const source = `export declare const ambient: number;
export declare function external(x: number): number;
declare namespace Ambient { const value: number; }
export abstract class Box {
  declare absent: number;
  abstract value: number;
  abstract method(x: number): number;
  [key: string]: unknown;
  field!: number;
  method2(x: number): number;
  method2(x: number) { return x; }
  constructor(x: number);
  constructor(x: number) { this.field = x; }
}
export function f(x: number): number;
export function f(x: number): number { return x satisfies number; }
type Shape = { value: number };
export { type Shape as OtherShape };
export { Shape };`;
  const file = put('main.ts', source);
  const emitted = ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText;
  assert.deepEqual(translateModule(file).module, translateModule(put('emitted.js', emitted)).module);
  put('tsconfig.json', '{"compilerOptions":{"target":"ES2016","strict":true}}');
  assert.deepEqual(translateModule(put('main.ts', 'export class Box { field!: number; }')).module, translateModule(put('emitted.js', 'export class Box {}')).module);
  assert.throws(() => translate(put('main.ts', 'export class Box { field = 1; }')), /assignment-style class field initialization/);
  assert.throws(() => translate(put('main.ts', 'const obj = { get key(): "field" { return "field"; } }; export class Box { [obj.key]!: number; }')), /assignment-style computed class fields/);
  assert.throws(() => translate(put('main.ts', 'export class Box { #field!: number; }')), /private names/);
  put('tsconfig.json', '{"compilerOptions":{"target":"ES2016","strict":true,"experimentalDecorators":true}}');
  assert.throws(() => translate(put('main.ts', 'function dec(target: object, key: string) {} export class Box { @dec declare field: number; }')), /decorators/);
  assert.equal(translateModule(put('emitted.js', 'export class Box { field; }')).module.body[0].args[1].args[2].length, 1);
}));

test('type imports erase, respecting verbatimModuleSyntax', () => projectTest((root, put) => {
  put('types.ts', 'export type T = number;');
  const file = put('main.ts', "import type { T } from './types'; export type { T } from './types'; export const n: T = 1;");
  assert.equal(translateTyped(file).modules[0].module.body.length, 1);
  put('main.ts', "import { type T } from './types'; export const n: T = 1;");
  assert.equal(translateTyped(file).modules[0].module.body.length, 1);
  put('values.ts', 'export const v = 1;');
  const unused = put('unused.ts', "import { v } from './values'; export const n = 1;");
  assert.deepEqual(translate(unused).modules.map(m => m.file), ['unused.ts']);
  put('tsconfig.json', '{"compilerOptions":{"target":"ESNext","module":"ESNext","verbatimModuleSyntax":true}}');
  assert.deepEqual(translate(unused).modules.map(m => m.file), ['unused.ts', 'values.ts']);
  const kept = translateModule(file).module;
  assert.deepEqual([kept.requests, kept.imports], [['./types'], []]);
  put('main.ts', "export { type T } from './types';");
  const reexport = translateModule(file).module;
  assert.deepEqual([reexport.requests, reexport.indirectExports], [['./types'], []]);
}));

test('predicates return boolean without call-site narrowing, and assertions are checked up-casts', () => projectTest((root, put) => {
  const predicate = 'function isString(x: unknown): x is string { return typeof x === "string"; }';
  const good = checkTyped(root, predicate + '\nexport function main(x: unknown): boolean { return isString(x); }', put);
  assert.equal(good.status, 0, good.stdout + good.stderr);
  const bad = checkTyped(root, predicate + '\nexport function main(x: string | number): number { if (isString(x)) return x.length; return 0; }', put);
  assert.equal(bad.status, 1);
  assert.match(bad.stdout, /property 'length' does not exist/);
  const uninitialized = checkTyped(root, 'export function main(): number { let x!: number; return x; }', put);
  assert.equal(uninitialized.status, 1);
  assert.match(uninitialized.stdout, /undefined.*not assignable/);
  assert.throws(() => translateTyped(put('main.ts', 'export function f(x: unknown): asserts x is string {}')), /unsupported/);
  const upcast = checkTyped(root, 'export const n = 1 as number;\nexport function f(x: any) { return x; }', put);
  assert.equal(upcast.status, 0, upcast.stdout + upcast.stderr);
  assert.match(upcast.stdout, /f: \(this: unknown, unknown\) => unknown/);
  const nonNull = checkTyped(root, 'export function f(x?: number) { return x!; }', put);
  assert.equal(nonNull.status, 1);
  assert.match(nonNull.stdout, /the type assertion to 'number' is not justified/);
}));

test('callable globals and intrinsic statics have sound types and immutable bindings', () => projectTest((root, put) => {
  const good = checkTyped(root, `export function main(x: number): number { return Number(x); }
export function truth(x: unknown): boolean { return Boolean(x); }`, put);
  assert.equal(good.status, 0, good.stdout + good.stderr);
  const bad = checkTyped(root, 'export function main(): void { Number = Number; }', put);
  assert.equal(bad.status, 1);
  assert.match(bad.stdout, /immutable|constant|read.only|readonly/);
  const statics = checkTyped(root, 'export function main(x: number): boolean { return Number.isInteger(x); }', put);
  assert.equal(statics.status, 0, statics.stdout + statics.stderr);
  const other = checkTyped(root, 'export function main(x: string): number { return Number.parseFloat(x); }', put);
  assert.equal(other.status, 1);
  assert.match(other.stdout, /type 'typeof Number' has no method 'parseFloat'/);
}));
