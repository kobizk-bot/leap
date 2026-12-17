import assert from 'node:assert/strict';
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { generate } from './verify.ts';

const semantics = fileURLToPath(new URL('../semantics/', import.meta.url));

test('the emitted Lean file checks independently of verify_ts', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const file = fileURLToPath(new URL('../examples/generated/isEmpty.ts', import.meta.url));
    const output = generate(file, new Map());
    assert.doesNotMatch(output, /\b(sorry|native_decide)\b/);
    const lean = join(dir, 'Verify.lean');
    writeFileSync(lean, output);
    const result = spawnSync('lake', ['env', 'lean', '-j', '1', '-M', '14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('verification rejects unsupported syntax and unsafe heap mutation at their source', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, body, diagnostic] of [
      ['unbounded', 'const ys: number[] = []; while (true) { ys.push(1); } return ys;', /cannot find a measure for this loop/],
      ['mutation', 'const ys = xs; xs.push(1); return ys;', /unsupported object expression/],
      ['alias', 'const ys: number[] = []; const shared = ys; ys.push(1); return shared;', /unsupported object expression/],
      ['assignment', 'const x = 0; x = 1; return xs;', /constant/],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, `export function ${name}(xs: number[]): number[] {\n  ${body}\n}\n`);
      assert.throws(() => generate(file, new Map()), error => {
        assert.match(error.message, new RegExp(`${name}\\.ts:2:\\d+:`));
        assert.match(error.message, diagnostic);
        return true;
      });
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('a model is stuck where the program leaves it: termination stays a residual obligation', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, body, type] of [
      ['index', 'return xs[0];', 'number'],
      ['recursion', 'return recursion(xs);', 'number[]'],
      ['cycle', 'if (xs.length === 0) return true; return partner(xs); } export function partner(xs: number[]): boolean { return cycle(xs);', 'boolean'],
      ['overflow', 'const n = xs.length + 9007199254740991; return n;', 'number'],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, `/** @ensures true */\nexport function ${name}(xs: number[]): ${type} {\n  ${body}\n}\n`);
      const lean = join(dir, 'Reject.lean');
      writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n`);
      const result = spawnSync('lake', ['env', 'lean', '-j', '1', '-M', '14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
      assert.equal(result.error, undefined);
      assert.notEqual(result.status, 0, `${name} must leave an obligation`);
      assert.match(result.stdout + result.stderr, new RegExp(`${name}\\.ts:2:1: termination without leaving the model not proved: prove \`theorem ${name}\\.returns := …\``));
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('tsc checks contract expressions at their positions under spec.d.ts', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, doc, diagnostic] of [
      ['type', '/** @ensures result.length + 1 */', /type\.ts:1:14: @ensures: Type 'number' is not assignable to type 'boolean'/],
      ['unbound', '/** @requires ys.length > 0 */', /unbound\.ts:1:15: @requires: Cannot find name 'ys'/],
      ['vocabulary', '/** @ensures forall(i, i < xs.length, same(xs[i], 1)) && permutation(result, "") */', /vocabulary\.ts:1:\d+: @ensures: Argument of type 'string'/],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, `${doc}\nexport function ${name}(xs: number[]): number[] {\n  return xs;\n}\n`);
      assert.throws(() => generate(file, new Map()), error => {
        assert.match(error.message, diagnostic);
        return true;
      });
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('the frontend emits contracts next to the module', () => {
  const file = fileURLToPath(new URL('../examples/generated/copy.ts', import.meta.url));
  const result = spawnSync(process.execPath, [fileURLToPath(new URL('./contracts.ts', import.meta.url)), file], { encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr);
  const json = JSON.parse(result.stdout);
  assert.equal(json.module.body.length, 1);
  assert.deepEqual(json.contracts, [{ kind: 'ensures', on: 'copy', position: [1, 14], text: 'same(result, xs)', expr: { tag: 'call', args: [{ tag: 'ident', args: ['same'] }, [{ tag: 'expr', args: [{ tag: 'ident', args: ['result'] }] }, { tag: 'expr', args: [{ tag: 'ident', args: ['xs'] }] }]] } }]);
  assert.deepEqual(json.spec, []);
});

test('the automation proves contract obligations; a residual is an error at the contract', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const file = join(dir, 'contract.ts');
    writeFileSync(file, '/** @ensures result === xs.length */\nexport function size(xs: number[]): number {\n  return xs.length;\n}\n\n/** @ensures result === 0 */\nexport function wrong(xs: number[]): number {\n  return xs.length;\n}\n');
    const lean = join(dir, 'Contract.lean');
    writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n#ts_obligations ${JSON.stringify(file)}\n`);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', '-Dts.traceObligations=true', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
    assert.equal(result.error, undefined);
    assert.notEqual(result.status, 0);
    const output = result.stdout + result.stderr;
    assert.match(output, /size\.ensures_1: proved \(/);
    assert.doesNotMatch(output, /size\.ensures_1: residual/);
    assert.match(output, /wrong\.ensures_1: residual.*stage closing/);
    assert.match(output, /theorem wrong\.ensures_1 -- .*contract\.ts:6:14: postcondition `result === 0`/);
    assert.match(output, /contract\.ts:6:14: postcondition `result === 0` not proved: prove `theorem wrong\.ensures_1 := …` in this file/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('@decreases replaces the measure of a recursive function and of a loop', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const file = join(dir, 'measure.ts');
    writeFileSync(file, '/** @decreases xs.length * 2 */\nexport function copy(xs: number[]): number[] {\n  if (xs.length === 0) return [];\n  const [head, ...tail] = xs;\n  return [head, ...copy(tail)];\n}\n\nexport function sum(xs: number[]): number {\n  let i = 0;\n  let total: number = 0;\n  /** @decreases xs.length + 1 - i */\n  while (i < xs.length) {\n    total += xs[i];\n    i += 1;\n  }\n  return total;\n}\n');
    const output = generate(file, new Map());
    assert.match(output, /def measure \(«xs» : Array JS\.Number\) : Nat := \(\(JS\.Shallow\.len «xs» \* \(2 : Int\)\)\)\.toNat/);
    assert.match(output, /SM\.whileLoop \[\] \(fun \(s : State\) => \(\(\(JS\.Shallow\.len s\.«xs» \+ \(1 : Int\)\) - s\.«i»\)\)\.toNat\)/);
    const lean = join(dir, 'Measure.lean');
    writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n`);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('an import of a verified module uses its models, links and contracts; an unverified import is rejected', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const helper = join(dir, 'helper.ts');
    writeFileSync(helper, 'export function twice(x: number): number {\n  return x + x;\n}\n');
    const user = join(dir, 'user.ts');
    writeFileSync(user, "import { twice as double } from './helper.ts';\n\nexport function quadruple(x: number): number {\n  const y = double(x);\n  return double(y);\n}\n");
    assert.throws(() => generate(user, new Map()), error => {
      assert.match(error.message, /user\.ts:1:1: \.\/helper\.ts is not verified/);
      return true;
    });
    const output = generate(user, new Map([[realpathSync(helper), 'Helper']]));
    assert.match(output, /«helper\/env» : Helper\.«helper_Env» s «helper\/menv» realm «helper\/twice_fn»/);
    assert.match(output, /«double_binding» : lookupValue s menv "double" = some \(\.object «helper\/twice_fn»\)/);
    assert.match(output, /Helper\.«twice_link» hcall/);
    assert.match(output, /Helper\.«twice» /);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('nested invariants and guarded loop calls generate checked obligations', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-nested-contracts-'));
  try {
    const file = fileURLToPath(new URL('../examples/generated/nested.ts', import.meta.url));
    const lean = join(dir, 'Nested.lean');
    writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n`);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('iterator invariants use the consumed prefix and reject false contracts', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-iterator-contracts-'));
  try {
    for (const [name, invariant, ensures, succeeds] of [
      ['iteratorCount', 'count === iteration && iteration <= xs.length', 'result === xs.length', true],
      ['badInvariant', 'count === iteration + 1', 'true', false],
      ['badPostcondition', 'count === iteration && iteration <= xs.length', 'result === xs.length + 1', false],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, `/** @ensures ${ensures} */\nexport function ${name}(xs: number[], i: number): number {\nlet count = 0;\nlet x: number = 0;\n/** @invariant ${invariant} */\nfor (x of xs) { count += 1; }\nreturn count;\n}\n`);
      const lean = join(dir, 'Iterator.lean');
      writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n`);
      const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
      assert.equal(result.error, undefined);
      if (succeeds) {
        assert.equal(result.status, 0, result.stdout + result.stderr);
        assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
      } else {
        assert.notEqual(result.status, 0, `${name} must leave an obligation`);
        assert.match(result.stdout + result.stderr, /not proved: prove `theorem/);
      }
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('preconditions in distinct branches have distinct execution prefixes', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-block-contracts-'));
  try {
    const file = join(dir, 'Calls.ts');
    writeFileSync(file, `/** @requires xs.length > 0 */\nexport function nonempty(xs: number[]): number { return xs.length; }\nexport function bad(xs: number[]): number {\nif (xs.length > 0) return nonempty(xs);\nelse return nonempty(xs);\n}\n`);
    const lean = join(dir, 'Calls.lean');
    writeFileSync(lean, `import JS.Verify\nverify_ts ${JSON.stringify(file)}\n`);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], { cwd: semantics, encoding: 'utf8', timeout: 1_200_000 });
    assert.equal(result.error, undefined);
    assert.notEqual(result.status, 0);
    assert.match(result.stdout + result.stderr, /precondition of nonempty not proved: prove `theorem bad\.nonempty_2\.requires/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('a class has a state structure, its invariant, and per member a model over the instance state; unsupported class forms are rejected at their source', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, source, diagnostic] of [
      ['heritage', 'class A {}\nexport class B extends A {}\n', /heritage\.ts:2:\d+: classes do not extend other classes/],
      ['generic', 'export class Box<T> {\n  x: number = 0\n}\n', /generic\.ts:1:\d+: generic classes are unsupported/],
      ['statics', 'export class S {\n  static x = 0\n}\n', /statics\.ts:2:\d+: static members are unsupported/],
      ['opt', '/** @invariant this.x >= 0 */\nexport class C {\n  x = 0\n  /** @noinvariant */\n  m(): void {}\n}\n', /opt\.ts:4:\d+: @noinvariant annotates private and protected methods/],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, source);
      assert.throws(() => generate(file, new Map()), error => {
        assert.match(error.message, diagnostic);
        return true;
      });
    }
    const output = generate(fileURLToPath(new URL('../examples/generated/bag.ts', import.meta.url)), new Map());
    assert.match(output, /structure «Bag» where\n  «items» : Array JS\.Number\n  «count» : Int/);
    assert.match(output, /def «Bag»\.Inv \(«this» : «Bag»\) : Prop :=/);
    assert.match(output, /def «Bag\.add» \(«this» : «Bag»\) \(«x» : JS\.Number\) : Option \(Unit × «Bag»\)/);
    assert.match(output, /ts_obligation «Bag\.add»\.invariant /);
    assert.match(output, /ts_obligation «addTwice»\.invariant_b /);
    assert.match(output, /theorem «Bag\.size»\.eq /);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('a callback parameter is a function of its model with a Callback hypothesis; an arrow argument is its own unit; unsupported function values are rejected at their source', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    for (const [name, source, diagnostic] of [
      ['stored', 'export function stored(xs: number[]): number {\n  const f: (x: number) => boolean = x => x > 0;\n  return xs.length;\n}\n', /stored\.ts:2:\d+: a function value is a parameter or an argument/],
      ['generic', 'export function generic(xs: number[], f: <T>(x: T) => boolean): number {\n  return xs.length;\n}\n', /generic\.ts:1:\d+: callback types are not generic/],
      ['returns', 'export function returns(xs: number[], f: (x: number) => number[]): number {\n  return xs.length;\n}\n', /returns\.ts:1:\d+: a callback returns a number, a Boolean or a string/],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, source);
      assert.throws(() => generate(file, new Map()), error => {
        assert.match(error.message, diagnostic);
        return true;
      });
    }
    const output = generate(fileURLToPath(new URL('../examples/generated/callbacks.ts', import.meta.url)), new Map());
    assert.match(output, /def «countAll» \(«xs» : Array JS\.Number\) \(«pred» : \(JS\.Number → Bool\)\) : Option \(Int\) :=/);
    assert.match(output, /Callback s \[\] «predL» «pred»/);
    assert.match(output, /namespace «countAbove\.arrow_1»/);
    assert.match(output, /structure Captured \(«bound» : JS\.Number\) \(st : JS\.State\) \(E : EnvLoc\) : Prop where/);
    assert.match(output, /simCb_arrow_fresh/);
    assert.match(output, /ts_obligation «countAbove»\.«countAll_1»\.requires /);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('a class invariant can call a specification predicate declared after the class', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-class-predicate-'));
  try {
    const file = join(dir, 'predicate.ts');
    writeFileSync(file, `/** @invariant empty(this.items) */
export class EmptyBag {
  items: number[] = [];
}
/** @spec */
function empty(xs: number[]): boolean { return xs.length === 0; }
`);
    const output = generate(file, new Map());
    assert.equal(output, generate(file, new Map()));
    const lean = join(dir, 'Predicate.lean');
    writeFileSync(lean, output);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], {
      cwd: semantics, encoding: 'utf8', timeout: 1_200_000,
    });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('quantifier ranges provide in-bounds reads and permutation contracts expose result lengths', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-ranges-'));
  try {
    const file = join(dir, 'ranges.ts');
    writeFileSync(file, `/**
 * @ensures permutation(result, xs)
 * @ensures forall(i, i < xs.length, same(result[i], xs[i]))
 * @ensures forall(i, i < xs.length, forall(j, i < j && j < xs.length, same(xs[j], xs[j])))
 */
export function ranges(xs: number[]): number[] { return xs; }
`);
    const output = generate(file, new Map());
    assert.equal(output, generate(file, new Map()));
    assert.match(output, /«xs»\[«i»\]'\(«h_i»\)/);
    assert.match(output, /«xs»\[«j»\]'\(«h_j»\.2\)/);
    assert.match(output, /r\.size = «xs»\.size/);
    const lean = join(dir, 'Ranges.lean');
    writeFileSync(lean, output);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], {
      cwd: semantics, encoding: 'utf8', timeout: 1_200_000,
    });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('loop snapshots, breaking tests and invariant names survive symbolic execution', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-loop-facts-'));
  try {
    const file = join(dir, 'loopFacts.ts');
    writeFileSync(file, `/** @ensures true */
export function loopFacts(xs: number[], target: number): number {
  let i = 0;
  /**
   * @invariant 0 <= i && i <= xs.length
   * @invariant snapshot(i) === 0
   */
  while (i < xs.length) {
    if (xs[i] === target) break;
    i++;
  }
  return i;
}
`);
    const output = generate(file, new Map());
    assert.equal(output, generate(file, new Map()));
    assert.match(output, /\(snapshot : «loopFacts»\.State\)/);
    assert.match(output, /JS.Contract.Tag 2/);
    assert.match(output, /theorem loop_1\.breaks/);
    const lean = join(dir, 'LoopFacts.lean');
    writeFileSync(lean, `${output}\nexample (P Q : Prop) (hinv : JS.Contract.Tag 1 P ∧ JS.Contract.Tag 2 Q) : P ∧ Q := by\n  ts_exec []\n  exact ⟨hinv_1, hinv_2⟩\nexample (P : Prop) (h : False) : P := by\n  ts_exec []\nexample (h : ¬True) : False := by\n  ts_exec []\n`);
    const result = spawnSync('lake', ['env', 'lean', '-j1', '-M14336', lean], {
      cwd: semantics, encoding: 'utf8', timeout: 1_200_000,
    });
    assert.equal(result.error, undefined);
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.doesNotMatch(result.stdout + result.stderr, /warning:/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('a function or method that calls Math.random, directly or through a called function, takes the random stream; Math.random in an arrow function and calls of methods drawing samples are rejected', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const dice = join(dir, 'dice.ts');
    writeFileSync(dice, 'export function roll(n: number): number {\n  return Math.floor(Math.random() * n)\n}\nexport function twice(n: number): number {\n  const a = roll(n)\n  const b = roll(n)\n  return a + b\n}\nexport function double(n: number): number {\n  return n + n\n}\n');
    const output = generate(dice, new Map());
    assert.match(output, /def «roll» \(«n» : JS\.Number\) \(«#rand» : JS\.Shallow\.Rand\)/);
    assert.match(output, /def «twice» \(«n» : JS\.Number\) \(«#rand» : JS\.Shallow\.Rand\)/);
    assert.match(output, /def «double» \(«n» : JS\.Number\) : Option/);
    for (const [name, text, diagnostic] of [
      ['arrow', 'export function below(xs: number[]): number[] {\n  return xs.filter(x => x < Math.random())\n}\n', /arrow\.ts:2:29: unknown variable Math/],
      ['calls', 'class C {\n  x = 0\n  roll(): number {\n    return Math.random()\n  }\n  twice(): number {\n    return this.roll() + this.roll()\n  }\n}\n', /C\.roll draws random samples; calls of methods with randomness are not supported/],
    ]) {
      const file = join(dir, `${name}.ts`);
      writeFileSync(file, text);
      assert.throws(() => generate(file, new Map()), error => {
        assert.match(error.message, diagnostic);
        return true;
      });
    }
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('a class holding an array of pairs and a function constructing it and calling its methods with pairs have links; a loop measure may call a @spec method; calls in loops without invariants have no call obligations', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-verify-'));
  try {
    const file = join(dir, 'pairs.ts');
    writeFileSync(file, `export class Pairs {
  items: [number, number][]

  constructor() {
    this.items = []
  }

  /** @spec */
  size(): number {
    return this.items.length
  }

  /** @requires this.items.length < 4294967295 */
  add(p: [number, number]): void {
    this.items.push(p)
  }

  /** @requires this.items.length > 0 */
  take(): [number, number] {
    const last = this.items[this.items.length - 1]
    this.items.pop()
    return last
  }
}

export function drain(n: number): number {
  const q = new Pairs()
  q.add([n, 0])
  let total = 0
  /** @decreases q.size() */
  while (q.size() > 0) {
    const x = q.take()[0]
    total = total + x
  }
  return total
}
`);
    const output = generate(file, new Map());
    assert.match(output, /structure «Pairs» where\n  «items» : Array \(\(JS\.Number × JS\.Number\)\)/);
    assert.match(output, /def «Pairs\.take» \(«this» : «Pairs»\) : Option \(\(JS\.Number × JS\.Number\) × «Pairs»\)/);
    assert.match(output, /SM\.whileLoop \[\] \(fun \(s : State\) => \(\(\(\(«Pairs\.size» s\.«q»\)\)\.getD default\)\)\.toNat\)/);
    for (const u of ['Pairs\\.constructor', 'Pairs\\.size', 'Pairs\\.add', 'Pairs\\.take', 'drain']) assert.match(output, new RegExp(`theorem «${u}_link»`));
    assert.match(output, /ts_obligation «drain»\.«Pairs\.add_1»\.requires /);
    assert.doesNotMatch(output, /ts_obligation «drain»\.«Pairs\.take_1»\.requires /);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('module arrow contracts are checked at the variable declaration', () => {
  const dir = mkdtempSync(join(tmpdir(), 'leap-arrow-contract-'));
  try {
    const file = join(dir, 'arrow.ts');
    writeFileSync(file, '/** @ensures result.length === 0 */\nexport const arrow = (n: number): number => n;\n');
    assert.throws(() => generate(file, new Map()), /arrow\.ts:1:\d+: @ensures: Property 'length' does not exist on type 'number'/);
    writeFileSync(file, 'export let arrow = (n: number): number => n;\n');
    assert.throws(() => generate(file, new Map()), /module arrows are bound with const/);
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test('constructors of classes whose first fields have literal or [] initializers, explicit or implicit, have links over the initializers\' closures', () => {
  const output = generate(fileURLToPath(new URL('../examples/generated/initializers.ts', import.meta.url)), new Map());
  for (const u of ['Counter\\.constructor', 'Counter\\.tick', 'Edges\\.constructor', 'Edges\\.add', 'Edges\\.size']) assert.match(output, new RegExp(`theorem «${u}_link»`));
  assert.match(output, /CtorFieldsAt realm «Counter_ctor» «Counter_proto» \(\[\("count", «Counter\.count_init», «Counter\.count_initE», \.int \(0 : Int\)\), \("on", «Counter\.on_init», «Counter\.on_initE», \.bool true\)/);
  assert.match(output, /construct_inits /);
  assert.match(output, /\.defaultConstructor «Edges_cenv»/);
  assert.match(output, /construct_default /);
});

test('a class method drawing samples takes the random stream and has a link from a host with its oracle and cursor', () => {
  const output = generate(fileURLToPath(new URL('../examples/generated/randomClass.ts', import.meta.url)), new Map());
  assert.match(output, /def «Dice\.roll» \(«this» : «Dice»\) \(«#rand» : JS\.Shallow\.Rand\) : Option \(\(JS\.Number × «Dice»\) × JS\.Shallow\.Rand\)/);
  assert.match(output, /s\.host\.randomOracle = «#rand»\.oracle → s\.host\.randomCursor = «#rand»\.cursor → Total \(callFunction · \(\.object «Dice\.roll_fn»\)/);
  for (const u of ['Dice\\.constructor', 'Dice\\.roll', 'Dice\\.count', 'pick']) assert.match(output, new RegExp(`theorem «${u}_link»`));
});

test('a function whose only object parameter is an instance it writes through its methods has a link; its callers have models only', () => {
  const output = generate(fileURLToPath(new URL('../examples/generated/bag.ts', import.meta.url)), new Map());
  assert.match(output, /theorem «addTwice_link»/);
  assert.match(output, /InstAt s realm «bL» «Bag_proto» \(«Bag_inst» «b»\) → Total \(callFunction · \(\.object «addTwice_fn»\)/);
  assert.match(output, /callPost_exitO /);
  assert.doesNotMatch(output, /theorem «twoItems_link»/);
});
