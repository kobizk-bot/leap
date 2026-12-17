import ts from 'typescript';
import { resolve } from 'node:path';
import { realpathSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { translateProgram } from './ts2ast.ts';
import { numberBits } from './serialize.mjs';
import { checkContracts, readContracts, type FunctionContract, type Loop, type Tag } from './contracts.ts';

/** The type of a variable: a scalar, an array of primitives, a record, an array of records, or an
array of nested arrays, whose elements are arrays or tuples of primitives or nested arrays. A tuple
is a tuple type of two primitives, `[number, string]`: an array of two elements. */
type Prim = 'num' | 'bool' | 'str';
type Ty =
  | { k: 'int' } | { k: 'num' } | { k: 'bool' } | { k: 'str' }
  | { k: 'arr'; el: Prim }
  | { k: 'nest'; el: Ty }
  | { k: 'tuple'; fst: Prim; snd: Prim }
  | { k: 'rec'; name: string }
  | { k: 'recs'; name: string }
  | { k: 'cls'; name: string }
  /** A function value: a callback of parameters of the given types, whose model is a total
  Lean function of the tuple of its arguments. */
  | { k: 'fn'; params: Ty[]; res: Prim }
  /** A pair of arrays of primitives, as a result: a new two-element array of the arrays. */
  | { k: 'pair'; el: Prim };
/** The kind of a pure expression: a scalar, or an array read, which is an element or `undefined`. */
type Kind = 'int' | 'num' | 'bool' | 'str' | 'numU' | 'boolU' | 'strU';
type Var = { name: string; ty: Ty; param: boolean; node: ts.Node };
type Slot = { v: Var; mutable: boolean; init: boolean };
type Scope = Slot[];
/** An expression with a scalar value: its kind, its shallow value, the proof of its judgment, and
for an operator, the proof that the operator computes it on encoded values (`BinQ`); with effects,
whether they write nothing, its judgment then `SimER`; for a condition, whether its judgment is
`SimC` rather than `SimPure`; for a Boolean with effects that keep the shallow state, its value
without the state. */
type PE = { kind: Kind; model: string; proof: string; bq?: string; ro?: boolean; simCond?: boolean; value?: string };
/** An object-valued expression: its type, its shallow value, the proof of its `SimObj` judgment,
and whether its object may be a live variable's. */
type OE = { ty: Ty; model: string; proof: string; weak: boolean };
/** A statement: its shallow model, the proof of its `Sim` judgment, and the scopes after it
completes normally. */
type SE = { model: string; proof: string; after: Scope[] };

/** A result: its type, whether it may be `null` (a number) or `undefined` (an object), and whether
the function may throw. */
type Result = { ty: Ty | { k: 'unit' }; nullable: boolean; throws: boolean };
/** A function: its signature, as its callers see it, and the emission of its model and link. */
type FnInfo = {
  name: string; params: Var[];
  /** Which parameters are arrays the function writes; their final contents are part of the
  model's result. */
  writes: boolean[];
  result: Result;
  /** The functions of its strongly connected component of the call graph. */
  scc: string[];
  /** The Lean type of the model's result. */
  outType: string;
  /** Whether the function calls `Math.random`, directly or through its callees: its model takes the
  random stream as its last argument and returns it with its result. */
  random: boolean;
  emit: () => string;
};
type RecordType = { name: string; fields: [string, Prim][] };
/** A function, or a constructor, method or getter of a class; a class declaration stands for its implicit constructor. */
type Unit = ts.FunctionDeclaration | ts.MethodDeclaration | ts.ConstructorDeclaration | ts.GetAccessorDeclaration | ts.ClassDeclaration | ts.ArrowFunction;
type FieldInfo = { name: string; ty: Ty; init: ts.Expression | undefined; node: ts.PropertyDeclaration };
/** A class: its fields in order, its units, its constructor and its invariant. */
type ClassInfo = { name: string; node: ts.ClassDeclaration; fields: FieldInfo[]; units: Unit[]; ctor?: ts.ConstructorDeclaration; invariant: Tag[] };
/** The fields of a class with a linked constructor: those with initializers, then those the constructor assigns. */
type CtorFields = { inits: { fl: FieldInfo; idx: number; sval: string; proof: string }[]; assigns: { fl: FieldInfo; rhs: ts.Expression }[] };
type CPart = Part & { contractInfo: { fc: FunctionContract; cspec: (xs: string[], r: string | undefined) => { ok: string[]; req: string[]; post: string[]; sizes: { code: string; index: number }[]; reqNames: string[]; postNames: string[] };
  classInv: boolean;
  loops: { k: number; node: ts.WhileStatement | ts.ForStatement | ts.ForOfStatement; kind: 'while' | 'for' | 'forOf'; tags: Tag[]; init: string[] }[];
  callSites: { g: string; node: ts.Expression; binds: string[]; args: string[] }[];
  route: (node: ts.Node) => { outer?: number; models: string[] };
  init: string; recArgs: string; cbBinders: string; cbNames: string; invariant: (loop: CPart['contractInfo']['loops'][number]) => string } };
type Part = {
  f: Unit; name: string; info: FnInfo; decls: string; declsB: string;
  measure: string; pBinders: string; pNames: string; recArgs: string; proof: string; specArgs: string;
  /** Whether the unit has a link theorem, and the implicit environment and location binders of its link theorem. */
  linked: boolean; linkLocs: string;
};
/** The modules `verify_ts` has verified: the real path of each, with the Lean namespace of its models. */
type Verified = Map<string, string>;
/** An exported function of a verified module, as its importers see it: its name there, its
signature, its contract, and whether it has a `_spec` theorem, is a `@spec` function, or is
recursive. Lean text in its contract names the module's declarations by their full names. */
type ImportedFn = { name: string; info: FnInfo; part: CPart | undefined; spec: boolean; specFn: boolean; recursive: boolean };
/** A verified module as its importers see it: the full name of its environment predicate, the
names of the predicate's location parameters, and its exported functions by export name. */
type ModuleInterface = { env: string; locs: string[]; fns: Map<string, ImportedFn> };

const q = (s: string) => `«${s}»`;
const str = JSON.stringify;
const indent = (s: string, n = 2) => s.split('\n').map(l => l ? ' '.repeat(n) + l : l).join('\n');
const numberLit = (v: number) => `(⟨0x${numberBits(v)}⟩ : JS.Number)`;
const isObj = (t: Ty) => t.k === 'arr' || t.k === 'nest' || t.k === 'tuple' || t.k === 'rec' || t.k === 'recs' || t.k === 'cls';
const isPrim = (t: Ty | undefined): t is { k: Prim } => !!t && (t.k === 'num' || t.k === 'bool' || t.k === 'str');
const isFn = (t: Ty | { k: 'unit' }) => t.k === 'fn';
/** A proof of membership in the `i`-th of `n` lists joined by `++`, from the proof `h` for that list. */
const memAppend = (i: number, n: number, h: string): string =>
  n === 1 ? h : i === 0 ? `List.mem_append_left _ ${h}` : `List.mem_append_right _ ${memAppend(i - 1, n - 1, h)}`;
/** Whether a value of the type holds immutable pairs inside it. */
const hasPairs = (t: Ty): boolean => t.k === 'tuple' || (t.k === 'nest' && hasPairs(t.el));
const primLean: { [k in Prim]: string } = { num: 'JS.Number', bool: 'Bool', str: 'JS.JSString' };
const tyEq = (a: Ty, b: Ty) => JSON.stringify(a) === JSON.stringify(b);
const jsString = (s: string) => `(JS.JSString.ofString ${str(s)})`;

/** Generates the shallow models and link proofs of a module, whose imports are among the
modules `verified` lists. */
export function generate(file: string, verified: Verified): string {
  return analyze(file, verified, '').text;
}

const interfaces = new Map<string, ModuleInterface>();

/** The interface of the verified module `file`, whose models are in the namespace `ns`. */
function moduleInterface(file: string, verified: Verified, ns: string): ModuleInterface {
  const known = interfaces.get(file);
  if (known) return known;
  const { iface } = analyze(file, verified, ns);
  interfaces.set(file, iface);
  return iface;
}

/** The generated commands of a module and its interface; `ns` is the namespace its declarations
are referred to by in the interface's Lean text, empty for the module's own commands. */
function analyze(file: string, verified: Verified, ns: string): { text: string; iface: ModuleInterface } {
  const prog = translateProgram(file);
  const tr = prog.modules[0];
  const { source } = tr;
  const fail: (node: ts.Node, message: string) => never = tr.fail;
  /** The name of a declaration of this module in Lean text. */
  const ref = (n: string) => ns ? `${ns}.${q(n)}` : q(n);
  const position = (n: ts.Node) => {
    const p = source.getLineAndCharacterOfPosition(n.getStart(source));
    return `${tr.file}:${p.line + 1}:${p.character + 1}`;
  };
  const at = (n: ts.Node, code: string) => `ts_source ${str(position(n))} in\n${code}`;
  const out: string[] = [];
  const stem = tr.file.replace(/^.*\//, '').replace(/\.ts$/, '');
  out.push(`import_js ${str(tr.file)}`);
  // Records: interfaces and object type aliases with primitive fields.
  const records = new Map<string, RecordType>();
  const decls: Unit[] = [];
  const classes = new Map<string, ClassInfo>();
  /** The units of the module: its functions and its classes' constructors, methods and getters. */
  const unitNames = new Map<Unit, string>();
  const classOf = new Map<Unit, ClassInfo>();
  /** The runtime statement index of each function, class and module arrow. */
  const bodyIndex = new Map<ts.Node, number>();
  const classDecls: ts.ClassDeclaration[] = [];
  let runtimeIndex = 0;
  for (const s of source.statements) {
    // Imports and local exports belong to the module interface, outside its body.
    if (ts.isImportDeclaration(s) || ts.isExportDeclaration(s) && !s.moduleSpecifier) continue;
    if (ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s) || ts.isVariableStatement(s)) bodyIndex.set(s, runtimeIndex++);
    if (ts.isClassDeclaration(s)) {
      if (!s.name) fail(s, 'a class has a name');
      classDecls.push(s);
      classes.set(s.name!.text, { name: s.name!.text, node: s, fields: [], units: [], invariant: [] });
      continue;
    }
    if (ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s)) {
      const members = ts.isInterfaceDeclaration(s) ? s.members : ts.isTypeLiteralNode(s.type) ? s.type.members : fail(s, 'type aliases declare records');
      if (s.typeParameters || (ts.isInterfaceDeclaration(s) && s.heritageClauses)) fail(s, 'records have fixed fields');
      const fields: [string, Prim][] = members.map(m => {
        if (!ts.isPropertySignature(m) || !m.name || !ts.isIdentifier(m.name) || !m.type || m.questionToken) return fail(m, 'record fields are mandatory primitive properties');
        const k = m.type.kind === ts.SyntaxKind.NumberKeyword ? 'num' : m.type.kind === ts.SyntaxKind.BooleanKeyword ? 'bool' : m.type.kind === ts.SyntaxKind.StringKeyword ? 'str' : fail(m, 'record fields are numbers, Booleans or strings');
        if (m.name.text === '__proto__') fail(m, 'a record field cannot be named __proto__');
        return [m.name.text, k as Prim];
      });
      if (new Set(fields.map(f => f[0])).size !== fields.length) fail(s, 'record fields are distinct');
      records.set(s.name.text, { name: s.name.text, fields });
      continue;
    }
    if (ts.isVariableStatement(s)) {
      if (!(s.declarationList.flags & ts.NodeFlags.Const)) fail(s, 'module arrows are bound with const');
      for (const d of s.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || !d.initializer || !ts.isArrowFunction(d.initializer)) fail(d, 'module constants initialize named arrow functions');
        const f = d.initializer as ts.ArrowFunction;
        decls.push(f);
        unitNames.set(f, (d.name as ts.Identifier).text);
        bodyIndex.set(f, bodyIndex.get(s)!);
      }
      continue;
    }
    if (ts.isExportDeclaration(s) && s.moduleSpecifier) fail(s, 're-exports are unsupported in verified modules');
    if (!ts.isFunctionDeclaration(s) || !s.name || !s.body) fail(s, 'verification requires named function declarations, const arrows, classes, imports, interfaces and type aliases');
    decls.push(s);
    unitNames.set(s, s.name!.text);
  }
  const fnNames = new Set(decls.map(d => nameOf(d)));
  for (const s of classDecls) collectClass(s);
  const contracts = readContracts(source, fail);
  checkContracts(tr.file, source, contracts);
  for (const c of classes.values()) c.invariant = contracts.classes.get(c.node) ?? [];
  const noContract: FunctionContract = { requires: [], ensures: [], decreases: undefined, spec: false, noinvariant: false };
  const contractOf = (f: Unit) => contracts.functions.get(f) ?? noContract;
  /** The functions with `_spec` theorems, those with contracts, and the `@spec` functions. */
  const specNames = new Set<string>(), contractNames = new Set<string>();
  const specFnNames = new Set(decls.filter(d => contractOf(d).spec).map(d => nameOf(d)));
  const partOf = new Map<string, CPart>();
  /** The arrow functions passed as arguments: the function they are in, their captured variables
  with the types they have there, and their generated commands. */
  const arrows = new Map<ts.ArrowFunction, { owner: string; captured: Var[]; cmds?: string }>();
  // Imported functions: each named import of a function a verified module exports. A runtime
  // import binds the function, and this module's environment predicate includes that of its
  // module, under a key naming the module's parameters; an import TypeScript erases, used only
  // in contracts, names its model.
  const imported = new Map<string, { key: string | undefined; fn: ImportedFn; ns: string }>();
  const importedModules: { key: string; iface: ModuleInterface }[] = [];
  for (const decl of source.statements) {
    if (!ts.isImportDeclaration(decl) || !ts.isStringLiteral(decl.moduleSpecifier) || decl.importClause?.isTypeOnly) continue;
    const request = decl.moduleSpecifier.text;
    const clause = decl.importClause;
    if (clause?.namedBindings && ts.isNamespaceImport(clause.namedBindings)) fail(decl, 'namespace imports are unsupported in verified modules');
    const specs: [string, string][] = [...(clause?.name ? [['default', clause.name.text] as [string, string]] : []),
      ...(clause?.namedBindings && ts.isNamedImports(clause.namedBindings) ? clause.namedBindings.elements.filter(e => !e.isTypeOnly).map(e => [(e.propertyName ?? e.name).text, e.name.text] as [string, string]) : [])];
    const resolved = prog.resolved[0].find(([r]) => r === request);
    const runtime = (local: string) => tr.module.imports.some(e => e.localName === local);
    for (const [exportName, local] of specs) {
      // An import that TypeScript erases is not in the program: TypeScript's resolution of its specifier names the module.
      const erasedFile = resolved || runtime(local) ? undefined : ts.resolveModuleName(request, tr.file,
        { allowImportingTsExtensions: true, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler }, ts.sys).resolvedModule?.resolvedFileName;
      const erased = erasedFile && realpathSync(erasedFile);
      const target = resolved ? prog.modules[resolved[1]].file : erased && verified.has(erased) ? erased : undefined;
      if (!target && runtime(local)) fail(decl, `${request} does not resolve to a module`);
      if (!target) continue;
      const targetNs = verified.get(target);
      if (!targetNs) {
        if (runtime(local)) fail(decl, `${request} is not verified: verify it in a Lean module that this one imports, before this module`);
        continue;
      }
      const iface = moduleInterface(target, verified, targetNs);
      const fn = iface.fns.get(exportName);
      if (!fn) {
        if (runtime(local)) fail(decl, `${request} exports no function declaration ${exportName}`);
        continue;
      }
      let key: string | undefined;
      if (runtime(local)) {
        let m = importedModules.find(x => x.iface === iface);
        if (!m) {
          const base = target.replace(/^.*\//, '').replace(/\.ts$/, '');
          m = { key: importedModules.some(x => x.key === base) ? `${base}${importedModules.length}` : base, iface };
          importedModules.push(m);
        }
        key = m.key;
      }
      imported.set(local, { key, fn, ns: targetNs });
    }
  }
  for (const entry of tr.module.imports) if (!imported.has(entry.localName)) fail(source, `the import ${entry.localName} from ${entry.moduleRequest} is not a function of a verified module`);
  for (const [g, { fn }] of imported) {
    fnNames.add(g);
    if (fn.spec) { specNames.add(g); contractNames.add(g); }
    if (fn.specFn) specFnNames.add(g);
    if (fn.part) partOf.set(g, fn.part);
  }
  /** The names of a module function's model and of its link and contract theorems. */
  const modelOf = (g: string) => { const i = imported.get(g); return i ? `${i.ns}.${q(i.fn.name)}` : ref(g); };
  const linkOf = (g: string) => { const i = imported.get(g); return i ? `${i.ns}.${q(i.fn.name + '_link')}` : q(g + '_link'); };
  const specOf = (g: string) => { const i = imported.get(g); return i ? `${i.ns}.${q(i.fn.name + '_spec')}` : q(g + '_spec'); };
  /** The environment predicate a function's closure satisfies, as a projection of this module's,
  and the function's closure in it. */
  const envOf = (g: string) => { const i = imported.get(g); return i ? `.${q(i.key + '/env')}` : ''; };
  const closureOf = (g: string) => { const i = imported.get(g); return `${envOf(g)}.${q((i ? i.fn.name : g) + '_closure')}`; };
  // Strongly connected components of the call graph, callees first.
  const calls = new Map(decls.map(d => [nameOf(d), callees(d, false)]));
  const contractCalls = new Map(decls.map(d => [nameOf(d), callees(d, true)]));
  const sccs = contractOrder(tarjan());
  const sccOf = new Map<string, string[]>();
  for (const c of sccs) for (const n of c) sccOf.set(n, c);
  let moduleMath = false;
  const findMath = (n: ts.Node) => {
    if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === 'Math') moduleMath = true;
    ts.forEachChild(n, findMath);
  };
  findMath(source);
  // The numeric globals and constructors the module reads.
  const moduleGlobals = new Set<string>();
  const findGlobals = (n: ts.Node) => {
    if (ts.isIdentifier(n) && ['Infinity', 'NaN'].includes(n.text) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) moduleGlobals.add(n.text);
    if ((ts.isCallExpression(n) || ts.isNewExpression(n)) && ts.isIdentifier(n.expression) && (n.expression.text === 'Array' || n.expression.text === 'Error')) moduleGlobals.add(n.expression.text);
    ts.forEachChild(n, findGlobals);
  };
  for (const st of source.statements) if (!ts.isImportDeclaration(st)) findGlobals(st);
  const ctorGlobals = ['Array', 'Error'].filter(g => moduleGlobals.has(g));
  const order = sccs.flat().map(n => decls.find(d => nameOf(d) === n)!);
  const fnLoc = (n: string) => { const i = imported.get(n); return q(i ? `${i.key}/${i.fn.name}_fn` : n + '_fn'); };
  const env = q(stem + '_Env');
  /** The location parameters of the environment predicate: of the module's functions, `Math`,
  and for each imported module its environment record and its predicate's parameters. */
  const fnDecls = order.filter((d): d is ts.FunctionDeclaration | ts.ArrowFunction => ts.isFunctionDeclaration(d) || ts.isArrowFunction(d));
  /** The methods and getters of a class, on its prototype. */
  const methodsOf = (c: ClassInfo) => c.units.filter(u => ts.isMethodDeclaration(u) || ts.isGetAccessorDeclaration(u));
  /** A field initializer that `ClosedInit` covers, with the field's value as the instance holds it
  and the proof: `[]` for a field holding an array of primitives or of pairs, a number literal for a
  number field, a Boolean literal. */
  const closedInit = (fl: FieldInfo): { sval: string; proof: string } | undefined => {
    const e = fl.init && strip(fl.init);
    if (!e) return undefined;
    if (ts.isArrayLiteralExpression(e) && e.elements.length === 0) {
      if (fl.ty.k === 'arr') return { sval: sval(fl.ty, `(#[] : ${leanType(fl.ty)})`), proof: 'ClosedInit.emptyArr' };
      if (fl.ty.k === 'nest' && fl.ty.el.k === 'tuple') return { sval: sval(fl.ty, `(#[] : ${leanType(fl.ty)})`), proof: 'ClosedInit.emptyNest' };
      return undefined;
    }
    if (ts.isNumericLiteral(e)) {
      const v = Number(e.text);
      if (fl.ty.k === 'num') return { sval: sval(fl.ty, numberLit(v)), proof: 'ClosedInit.num _' };
      if (fl.ty.k === 'int' && Number.isInteger(v) && v <= 2 ** 53) return { sval: sval(fl.ty, `(${v} : Int)`), proof: `ClosedInit.int _ ${v} (by decide) (by decide)` };
      return undefined;
    }
    if (fl.ty.k === 'bool' && (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword))
      return { sval: sval(fl.ty, e.kind === ts.SyntaxKind.TrueKeyword ? 'true' : 'false'), proof: 'ClosedInit.bool _' };
    return undefined;
  };
  /** The fields of a class whose constructor `construct_inits` or `construct_default` covers: first
  the fields with initializers that `closedInit` covers, with their indices among the class's
  elements, then the fields that a constructor with parameters of primitive types assigns once
  each, in order, a primitive, a new array of primitives or, to a field of pairs, `[]`, from the
  parameters. A class without a constructor has only fields with initializers. */
  const ctorAssigns = (c: ClassInfo): CtorFields | undefined => {
    const nInit = c.fields.findIndex(fl => !fl.init) < 0 ? c.fields.length : c.fields.findIndex(fl => !fl.init);
    const rest = c.fields.slice(nInit);
    if (rest.some(fl => fl.init)) return undefined;
    const elems = c.node.members.filter(m => !ts.isConstructorDeclaration(m) && !ts.isSemicolonClassElement(m));
    const inits: CtorFields['inits'] = [];
    for (const fl of c.fields.slice(0, nInit)) {
      const ci = closedInit(fl);
      if (!ci) return undefined;
      inits.push({ fl, idx: elems.indexOf(fl.node), ...ci });
    }
    if (!c.ctor) return rest.length ? undefined : { inits, assigns: [] };
    const prims = [ts.SyntaxKind.NumberKeyword, ts.SyntaxKind.BooleanKeyword, ts.SyntaxKind.StringKeyword];
    if (!c.ctor.parameters.every(p => p.type && prims.includes(p.type.kind) && ts.isIdentifier(p.name))) return undefined;
    // An expression of the parameters: no receiver, and calls only of `Array` and `fill`.
    const ofParams = (n: ts.Node): boolean => n.kind !== ts.SyntaxKind.ThisKeyword &&
      (!ts.isCallExpression(n) || (ts.isIdentifier(n.expression) && n.expression.text === 'Array') ||
        (ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === 'fill')) &&
      (!ts.isNewExpression(n) || (ts.isIdentifier(n.expression) && n.expression.text === 'Array')) &&
      !ts.forEachChild(n, x => !ofParams(x) || undefined);
    const st = c.ctor.body!.statements;
    if (st.length !== rest.length) return undefined;
    const assigns: CtorFields['assigns'] = [];
    for (let i = 0; i < st.length; i++) {
      const fl = rest[i], t = st[i];
      if (!ts.isExpressionStatement(t)) return undefined;
      const e = strip(t.expression);
      if (!ts.isBinaryExpression(e) || e.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return undefined;
      const l = strip(e.left), r = strip(e.right);
      if (!ts.isPropertyAccessExpression(l) || strip(l.expression).kind !== ts.SyntaxKind.ThisKeyword || l.name.text !== fl.name) return undefined;
      if (!ofParams(r)) return undefined;
      const ok = fl.ty.k === 'nest' ? fl.ty.el.k === 'tuple' && ts.isArrayLiteralExpression(r) && r.elements.length === 0
        : fl.ty.k === 'arr' || fl.ty.k === 'num' || fl.ty.k === 'int' || fl.ty.k === 'bool' || fl.ty.k === 'str';
      if (!ok) return undefined;
      assigns.push({ fl, rhs: e.right });
    }
    return { inits, assigns };
  };
  /** The locations of the initializers of a class's fields that `ctorAssigns` covers. */
  const initLocs = (c: ClassInfo) => (ctorAssigns(c)?.inits ?? []).map(i => `${c.name}.${i.fl.name}_init`);
  /** The constructor of a class that `ctorAssigns` covers, as its environment predicate states it. */
  const ctorFieldsAt = (c: ClassInfo, ca: CtorFields) => `CtorFieldsAt realm ${q(c.name + '_ctor')} ${q(c.name + '_proto')} ` +
    `([${ca.inits.map(i => `(${str(i.fl.name)}, ${q(`${c.name}.${i.fl.name}_init`)}, ${q(`${c.name}.${i.fl.name}_initE`)}, ${i.sval})`).join(', ')}] : List (String × Loc × Expr × SVal)) ` +
    `[${ca.assigns.map(({ fl }) => `.string ${jsString(fl.name)}`).join(', ')}] ${c.ctor ? `(.function ${q(c.name + '.constructor')}.fn)` : '.defaultConstructor'} ${q(c.name + '_cenv')}`;
  /** The name of a method's or getter's fact in its class's environment predicate. */
  const memberFact = (c: ClassInfo, u: Unit) => q(nameOf(u).slice(c.name.length + 1) + (ts.isGetAccessorDeclaration(u) ? '_getter' : '_method'));
  /** The location parameters of a class's environment predicate: its prototype, its methods,
  `Math` and the global constructors. */
  const classLocRaw = (c: ClassInfo) => [`${c.name}_proto`, ...methodsOf(c).map(u => nameOf(u) + '_fn'), ...(moduleMath ? ['mo'] : []),
    ...ctorGlobals.map(g => `${g}_ctor`)];
  const locRaw = [...fnDecls.map(d => nameOf(d) + '_fn'), ...(moduleMath ? ['mo'] : []), ...ctorGlobals.map(g => `${g}_ctor`),
    ...importedModules.flatMap(m => [`${m.key}/menv`, ...m.iface.locs.map(l => `${m.key}/${l}`)]),
    ...[...classes.values()].flatMap(c => [`${c.name}_ctor`, `${c.name}_cenv`, ...initLocs(c), ...classLocRaw(c).filter(l => l !== 'mo' && !ctorGlobals.some(g => l === `${g}_ctor`))])];
  const locNames = locRaw.map(q);
  const locs = locNames.map(l => `(${l} : Loc)`).join(' ');
  const locsImplicit = locNames.map(l => `{${l} : Loc}`).join(' ');
  const locArgs = locNames.join(' ');
  const infos = new Map<string, FnInfo>();
  /** The argument types and names of a function's model: its parameters, then the random stream
  of a function with randomness. */
  const argTypes = (gi: FnInfo) => [...gi.params.map(p => leanType(p.ty)), ...(gi.random ? ['JS.Shallow.Rand'] : [])];
  const argNames = (gi: FnInfo, suffix = '') => [...gi.params.map(p => q(p.name + suffix)), ...(gi.random ? [q('#rand' + suffix)] : [])];
  for (const [g, { fn }] of imported) infos.set(g, { ...fn.info, name: g, scc: [] });
  for (const r of records.values()) {
    out.push(`structure ${q(r.name)} where\n${r.fields.map(([f, k]) => `  ${q(f)} : ${primLean[k]}`).join('\n')}\n  deriving DecidableEq, Inhabited`);
    out.push(`/-- The data properties of a \`${r.name}\` record. -/\ndef ${q(r.name + '_fields')} (r : ${q(r.name)}) : Fields :=\n  [${r.fields.map(([f]) => `(.string ${jsString(f)}, .data (Enc.enc r.${q(f)}))`).join(', ')}]\n\ninstance : JS.Shallow.Record ${q(r.name)} := ⟨${q(r.name + '_fields')}⟩`);
  }
  for (const c of classes.values()) {
    out.push(at(c.node, `/-- The state of a \`${c.name}\` instance: its fields. -/\nstructure ${q(c.name)} where\n${c.fields.map(fl => `  ${q(fl.name)} : ${leanType(fl.ty)}`).join('\n')}\n  deriving DecidableEq, Inhabited\n\n/-- The keys of the fields of a \`${c.name}\` instance, in order. -/\ndef ${q(c.name + '_keys')} : List JS.JSString := [${c.fields.map(fl => jsString(fl.name)).join(', ')}]`));
    for (const t of c.invariant) { const w = (n: ts.Node) => { if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && strip(n.expression.expression).kind === ts.SyntaxKind.ThisKeyword) fail(n, 'a class invariant reads fields and calls no methods'); ts.forEachChild(n, w); }; w(t.expr); }
    out.push(at(c.node, `/-- The fields of a \`${c.name}\` instance as its object holds them. -/\ndef ${q(c.name + '_inst')} (x : ${q(c.name)}) : List (PropertyKey × SVal) :=\n  [${c.fields.map(fl => `(.string ${jsString(fl.name)}, ${sval(fl.ty, `x.${q(fl.name)}`)})`).join(', ')}]\n\ntheorem ${q(c.name + '_inst_keys')} (x : ${q(c.name)}) : (${q(c.name + '_inst')} x).map Prod.fst = [${c.fields.map(fl => `.string ${jsString(fl.name)}`).join(', ')}] := rfl`));
  }
  // The initializers of the fields of classes with linked constructors.
  for (const c of classes.values()) for (const i of ctorAssigns(c)?.inits ?? [])
    out.push(`def ${q(`${c.name}.${i.fl.name}_initE`)} : Expr := match ${q(stem)}.module.body[${bodyIndex.get(c.node)}]? with\n  | some (JS.Stmt.classDecl _ (.mk _ _ es)) => match es[${i.idx}]? with\n    | some (JS.ClassElem.field _ _ (some e)) => e\n    | _ => default\n  | _ => default`);
  // The declarations of every function come first; the module environment refers to them.
  for (const d of decls.filter(d => !ts.isFunctionDeclaration(d) && !ts.isClassDeclaration(d) && !ts.isArrowFunction(d)) as (ts.MethodDeclaration | ts.ConstructorDeclaration | ts.GetAccessorDeclaration)[]) {
    const n = nameOf(d);
    const c = classOf.get(d)!;
    const ps = d.parameters.map(p => p.name.getText(source));
    const elems = c.node.members.filter(m => !ts.isConstructorDeclaration(m) && !ts.isSemicolonClassElement(m));
    const pick = ts.isConstructorDeclaration(d) ? `.mk _ (some f) _)) => f` : `.mk _ _ es)) => match es[${elems.indexOf(d)}]? with\n    | some (JS.ClassElem.method _ _ _ f) => f\n    | _ => default`;
    out.push(`namespace ${q(n)}\n\ndef «fn» : JS.Function := match ${q(stem)}.module.body[${bodyIndex.get(c.node)}]? with\n  | some (JS.Stmt.classDecl _ (${pick}\n  | _ => default\n\ndef stmts : List Stmt := match «fn» with | .mk _ _ _ b _ => b\n\ntheorem fn_eq : «fn» = .mk none [${ps.map(x => `.ident ${str(x)}`).join(', ')}] none stmts .${ts.isConstructorDeclaration(d) ? 'classConstructor' : 'method'} := rfl\n\nend ${q(n)}`);
  }
  for (const d of fnDecls) {
    const n = nameOf(d);
    const ps = d.parameters.map(p => p.name.getText(source));
    const arrow = ts.isArrowFunction(d);
    const extract = arrow
      ? `some (JS.Stmt.decl _ ds) => match (ds[${(d.parent.parent as ts.VariableDeclarationList).declarations.indexOf(d.parent as ts.VariableDeclaration)}]? : Option (JS.Pattern × Option JS.Expr)) with\n    | some (_, some (JS.Expr.function f)) => f\n    | _ => default`
      : 'some (JS.Stmt.funDecl _ f) => f';
    out.push(`namespace ${q(n)}\n\ndef «fn» : JS.Function := match ${q(stem)}.module.body[${bodyIndex.get(d)}]? with\n  | ${extract}\n  | _ => default\n\ndef stmts : List Stmt := match «fn» with | .mk _ _ _ b _ => b\n\ntheorem fn_eq : «fn» = .mk ${arrow ? 'none' : `(some ${str(n)})`} [${ps.map(x => `.ident ${str(x)}`).join(', ')}] none stmts .${arrow ? 'arrow' : 'normal'} := rfl\n\nend ${q(n)}`);
  }
  for (const c of classes.values()) {
    const cl = classLocRaw(c).map(q);
    const cenvName = q(c.name + '_Env');
    const fields: [string, string, string][] = methodsOf(c).map(u => [memberFact(c, u), `${ts.isGetAccessorDeclaration(u) ? 'GetterAt' : 'MethodAt'} realm ${q(c.name + '_proto')} ${str(nameOf(u).slice(c.name.length + 1))} ${q(nameOf(u) + '_fn')} ${q(nameOf(u))}.fn menv`, `h.${memberFact(c, u)}`]);
    if (moduleMath) fields.push(['math', 'MathEnv s menv realm mo', 'MathEnv.keepsBut h.math hk hm']);
    for (const g of ctorGlobals) fields.push([q(`${g}_env`), `${g}Env s menv realm ${q(`${g}_ctor`)}`, `${g}Env.keepsBut h.${q(`${g}_env`)} hk hm`]);
    out.push(`/-- The methods of \`${c.name}\` on its prototype \`${c.name}_proto\`, closures over the class environment \`menv\`, and the realm values they read. -/\nstructure ${cenvName} (s : State) (menv : EnvLoc) (realm : State) ${cl.map(l => `(${l} : Loc)`).join(' ')} : Prop where\n${fields.map(([n, t]) => `  ${n} : ${t}`).join('\n')}`);
    out.push(`theorem ${cenvName}.keepsBut {s s' : State} {owned : List Loc} {menv : EnvLoc} {realm : State} ${cl.map(l => `{${l} : Loc}`).join(' ')}
    (h : ${cenvName} s menv realm ${cl.join(' ')}) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) :
    ${cenvName} s' menv realm ${cl.join(' ')} :=
  ⟨${fields.map(f => f[2]).join(',\n    ')}⟩`);
    out.push(`theorem ${cenvName}.of_rep {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ} {st : State} ${cl.map(l => `{${l} : Loc}`).join(' ')}
    (h : ${cenvName} Δ.s₀ Δ.menv Δ.realm ${cl.join(' ')}) (hr : RepL Δ L Es scs s st) :
    ${cenvName} st Δ.menv Δ.realm ${cl.join(' ')} :=
  h.keepsBut hr.keeps hr.menv`);
  }
  const envFields: [string, string, string][] = fnDecls.flatMap(d => {
    const n = nameOf(d);
    const closure = ts.isArrowFunction(d) ? 'ArrowAt' : 'ClosureAt';
    return [[q(n + '_binding'), `lookupValue s menv ${str(n)} = some (.object ${fnLoc(n)})`, `(lookupValue_envs_eq hk.env hm _).trans h.${q(n + '_binding')}`] as [string, string, string],
      [q(n + '_closure'), `${closure} s ${fnLoc(n)} ${q(n)}.fn menv`, `${closure}.keepsBut h.${q(n + '_closure')} hk hown`] as [string, string, string]];
  });
  if (moduleMath) envFields.push(['math', 'MathEnv s menv realm mo', 'MathEnv.keepsBut h.math hk hm']);
  if (moduleGlobals.has('Infinity')) envFields.push([q('Infinity_env'), 'InfinityEnv s menv', `InfinityEnv.keepsBut h.${q('Infinity_env')} hk hm`]);
  if (moduleGlobals.has('NaN')) envFields.push([q('NaN_env'), 'NaNEnv s menv', `NaNEnv.keepsBut h.${q('NaN_env')} hk hm`]);
  for (const g of ctorGlobals) envFields.push([q(`${g}_env`), `${g}Env s menv realm ${q(`${g}_ctor`)}`, `${g}Env.keepsBut h.${q(`${g}_env`)} hk hm`]);
  for (const m of importedModules) {
    const older = q(m.key + '/older'), menvB = q(m.key + '/menv');
    envFields.push([older, `${menvB} < menv`, `h.${older}`]);
    envFields.push([q(m.key + '/env'), `${m.iface.env} s ${menvB} realm ${m.iface.locs.map(l => q(`${m.key}/${l}`)).join(' ')}`, `h.${q(m.key + '/env')}.keepsBut hk (Nat.lt_trans h.${older} hm) hown`]);
  }
  for (const [g, i] of imported) if (i.key) envFields.push([q(g + '_binding'), `lookupValue s menv ${str(g)} = some (.object ${fnLoc(g)})`, `(lookupValue_envs_eq hk.env hm _).trans h.${q(g + '_binding')}`]);
  for (const c of classes.values()) {
    const b = q(c.name + '_binding'), lt = q(c.name + '_cenv_lt'), k = q(c.name + '_class');
    envFields.push([b, `lookupValue s menv ${str(c.name)} = some (.object ${q(c.name + '_ctor')})`, `(lookupValue_envs_eq hk.env hm _).trans h.${b}`]);
    envFields.push([lt, `${q(c.name + '_cenv')} < s.envs.size`, `Nat.lt_of_lt_of_le h.${lt} hk.envs_size`]);
    envFields.push([k, `${q(c.name + '_Env')} s ${q(c.name + '_cenv')} realm ${classLocRaw(c).map(q).join(' ')}`, `h.${k}.keepsBut hk h.${lt}`]);
    const ca = ctorAssigns(c);
    if (ca) envFields.push([q(c.name + '_ctor_at'), ctorFieldsAt(c, ca), `h.${q(c.name + '_ctor_at')}`]);
  }
  out.push(`/-- The module's functions, the realm values they read, and the imported functions with the environments of their modules, from the closures' environment \`menv\`. -/\nstructure ${env} (s : State) (menv : EnvLoc) (realm : State) ${locs} : Prop where\n${envFields.map(([n, t]) => `  ${n} : ${t}`).join('\n')}`);
  out.push(`/-- The environment is kept by a state that keeps its records and every object other than \`owned\`, which holds no closure. -/
theorem ${env}.keepsBut {s s' : State} {owned : List Loc} {menv : EnvLoc} {realm : State} ${locsImplicit}
    (h : ${env} s menv realm ${locArgs}) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size)
    (hown : ∀ l' ∈ owned, ∀ o, s.obj? l' = some o → ∀ c, o.kind ≠ .closure c) :
    ${env} s' menv realm ${locArgs} :=
  ⟨${envFields.map(f => f[2]).join(',\n    ')}⟩`);
  out.push(`theorem ${env}.of_rep {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ} {st : State} ${locsImplicit}
    (h : ${env} Δ.s₀ Δ.menv Δ.realm ${locArgs}) (hr : RepL Δ L Es scs s st)
    (hown : ∀ l' ∈ Δ.owned, ∀ o, Δ.s₀.obj? l' = some o → ∀ c, o.kind ≠ .closure c) :
    ${env} st Δ.menv Δ.realm ${locArgs} :=
  h.keepsBut hr.keeps hr.menv hown`);
  // The units without links, which have models only: constructors other than those
  // `construct_inits` and `construct_default` cover, units with instance parameters or creating instances of classes
  // with other constructors, the units of classes with a field holding an array of arrays, and the
  // units calling them.
  const unlinkedUnits = new Set<string>();
  /** The instance parameters of a unit. */
  const instParamsOf = (d: Unit) => unitParams(d).filter(p => p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName) && classes.has(p.type.typeName.text));
  /** The functions with an instance parameter that `callPost_exitO` covers: their other parameters
  are primitives, and the instance's fields hold primitives and arrays of primitives. */
  const instParamFns = new Set(decls.filter(d => ts.isFunctionDeclaration(d) && instParamsOf(d).length === 1 &&
    unitParams(d).every(p => instParamsOf(d).includes(p) || (p.type && [ts.SyntaxKind.NumberKeyword, ts.SyntaxKind.BooleanKeyword, ts.SyntaxKind.StringKeyword].includes(p.type.kind))) &&
    instParamsOf(d).every(p => classes.get(((p.type as ts.TypeReferenceNode).typeName as ts.Identifier).text)!.fields.every(fl => ['arr', 'num', 'int', 'bool', 'str'].includes(fl.ty.k)))).map(nameOf));
  for (const d of decls) {
    const c = classOf.get(d);
    let over = (instParamsOf(d).length > 0 && !instParamFns.has(nameOf(d))) ||
      (!!c && c.fields.some(fl => fl.ty.k === 'nest' && fl.ty.el.k !== 'tuple'));
    // A field of a record field of the receiver.
    const recField = (n: ts.Node) => c && ts.isPropertyAccessExpression(n) && ts.isPropertyAccessExpression(strip(n.expression)) &&
      strip((strip(n.expression) as ts.PropertyAccessExpression).expression).kind === ts.SyntaxKind.ThisKeyword &&
      c.fields.find(fl => fl.name === (strip(n.expression) as ts.PropertyAccessExpression).name.text)?.ty.k === 'rec';
    const scan = (n: ts.Node) => {
      if ((ts.isNewExpression(n) && ts.isIdentifier(n.expression) && classes.has(n.expression.text) &&
        !ctorAssigns(classes.get(n.expression.text)!)) || recField(n) ||
        (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && instParamFns.has(n.expression.text))) over = true;
      ts.forEachChild(n, scan);
    };
    unitRoots(d).forEach(scan);
    if (over || (c && isCtor(d) && !ctorAssigns(c))) unlinkedUnits.add(nameOf(d));
  }
  for (let changed = true; changed;) {
    changed = false;
    for (const d of decls) if (!unlinkedUnits.has(nameOf(d)) && [...calls.get(nameOf(d))!].some(g => unlinkedUnits.has(g))) { unlinkedUnits.add(nameOf(d)); changed = true; }
  }
  const emittedInvariants = new Set<string>();
  for (const componentNames of sccs) {
    const units = componentNames.map(n => decls.find(d => nameOf(d) === n)!);
    for (const u of units) {
      const c = classOf.get(u);
      if (!c || !c.invariant.length || emittedInvariants.has(c.name)) continue;
      const env = new Map<string, CV>([['this', vOf('«this»', { k: 'cls', name: c.name })]]);
      out.push(at(c.node, `/-- The invariant of \`${c.name}\`. -/\n@[ts_model, ts_simp] def ${q(c.name)}.Inv («this» : ${q(c.name)}) : Prop :=\n  ${c.invariant.map(t => asProp(logic(t.expr, env, undefined), t.expr)).join(' ∧ ')}`));
      emittedInvariants.add(c.name);
    }
    out.push(...component(units));
  }
  // The models' operations with short names are qualified, so that the namespaces open around
  // `verify_ts` do not make them ambiguous.
  const qualified = out.join('\n\n').split('\n').map(l => l.includes('/--') ? l : l.replace(/(?<![.\w«'])(lt|gt|le|ge|eq|eqU|read|idx|upd|len)(?= )/g, 'JS.Shallow.$1')).join('\n');
  const text = `import JS.Verify\n\nverify_commands\nsection\n\nset_option linter.unusedVariables false\n\nopen JS JS.Logic JS.Shallow\n\n${qualified}\nend\nend_verify\n`;
  const fns = new Map<string, ImportedFn>();
  for (const [e, l] of tr.module.exports) {
    const info = infos.get(l);
    if (!info || imported.has(l)) continue;
    fns.set(e, { name: l, info, part: partOf.get(l), spec: specNames.has(l), specFn: specFnNames.has(l), recursive: sccOf.get(l)!.length > 1 || calls.get(l)!.has(l) });
  }
  return { text, iface: { env: ref(stem + '_Env'), locs: locRaw, fns } };

  // The translation of contract expressions over Lean values.
  type CT = 'prop' | 'nat' | Ty;
  /** A contract value: its Lean code and type, whether it is a call of a model, and for a result of `T | null` the `Option` it reads. */
  type CV = { code: string; ty: CT; call?: boolean; opt?: string };
  function isNat(t: CT) { return t === 'nat'; }
  function isIntish(t: CT) { return t === 'nat' || (typeof t === 'object' && t.k === 'int'); }
  function tk(t: CT) { return typeof t === 'object' ? t.k : t; }
  function vOf(code: string, t: Ty): CV { return { code, ty: t }; }
  function asProp(v: CV, n: ts.Node): string {
    if (v.ty === 'prop') return v.code;
    if (tk(v.ty) === 'bool') return v.call ? `(${v.code} = some true)` : `(${v.code} = true)`;
    return fail(n, 'expected a Boolean');
  }
  function asVal(v: CV): string { return v.call ? `((${v.code}).getD default)` : v.code; }
  function cInt(v: CV): string { return isNat(v.ty) ? `((${asVal(v)} : Nat) : Int)` : asVal(v); }
  function asNumber(v: CV, n: ts.Node): string {
    if (isNat(v.ty)) return `(JS.Number.ofNat ${asVal(v)})`;
    if (tk(v.ty) === 'int') return `(JS.Number.ofInt ${asVal(v)})`;
    if (tk(v.ty) === 'num') return asVal(v);
    return fail(n, 'expected a number');
  }
  /** A callback of an array method in a contract: an arrow function of the element and,
  optionally, the index (a natural) and the array, or a callback parameter, as the binders of a
  Lean function and its body. */
  function lambda(fnE: ts.Expression, el: Ty, arr: CV, env: Map<string, CV>, old: Map<string, CV> | undefined): { binders: string[]; body: CV } {
    fnE = strip(fnE);
    if (ts.isArrowFunction(fnE)) {
      if (!ts.isExpression(fnE.body)) fail(fnE, 'a callback in a contract returns an expression');
      const names = fnE.parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : fail(p, 'callback parameters are identifiers'));
      if (names.length < 1 || names.length > 3) fail(fnE, 'a callback takes the element, the index and the array');
      const inner = new Map(env);
      inner.set(names[0], { code: q(names[0]), ty: el });
      if (names[1]) inner.set(names[1], { code: q(names[1]), ty: 'nat' });
      if (names[2]) inner.set(names[2], arr);
      return { binders: names.slice(0, 2).map(q), body: logic(fnE.body as ts.Expression, inner, old) };
    }
    if (ts.isIdentifier(fnE)) {
      const cb = env.get(fnE.text);
      if (cb && typeof cb.ty === 'object' && cb.ty.k === 'fn') {
        const n = cb.ty.params.length;
        const args = ['«x»', '(JS.Number.ofNat «i»)', asVal(arr)].slice(0, n);
        return { binders: n > 1 ? ['«x»', '«i»'] : ['«x»'], body: { code: `(${cb.code} (${args.join(', ')}))`, ty: { k: cb.ty.res } } };
      }
    }
    return fail(fnE, 'a callback in a contract is an arrow function or a callback parameter');
  }
  function logic(e: ts.Expression, env: Map<string, CV>, old: Map<string, CV> | undefined): CV {
    e = strip(e);
    const L = (x: ts.Expression) => logic(x, env, old);
    if (ts.isIdentifier(e) && e.text === 'Infinity' && !env.has('Infinity')) return { code: numberLit(Infinity), ty: { k: 'num' } };
    if (ts.isIdentifier(e) && e.text === 'NaN' && !env.has('NaN')) return { code: numberLit(NaN), ty: { k: 'num' } };
    if (ts.isIdentifier(e)) {
      const v = env.get(e.text);
      if (!v) fail(e, `unknown name ${e.text} in a contract`);
      return v!;
    }
    if (e.kind === ts.SyntaxKind.ThisKeyword) return env.get('this') ?? fail(e, 'this in a contract of a method or constructor');
    // A getter of a class instance, or a method call on one.
    const member = ts.isPropertyAccessExpression(e) ? e : ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) ? e.expression : undefined;
    if (member && (strip(member.expression).kind === ts.SyntaxKind.ThisKeyword || (ts.isIdentifier(strip(member.expression)) && env.has((strip(member.expression) as ts.Identifier).text)))) {
      const recv = L(member.expression);
      const cname = typeof recv.ty === 'object' && recv.ty.k === 'cls' ? recv.ty.name : undefined;
      const u = cname ? classes.get(cname)!.units.find(u => !isCtor(u) && nameOf(u) === `${cname}.${member.name.text}`) : undefined;
      if (u) {
        if (ts.isGetAccessorDeclaration(u) !== (e === member)) fail(e, ts.isGetAccessorDeclaration(u) ? `${member.name.text} is a getter` : `the method ${member.name.text} is called`);
        const gi = infos.get(nameOf(u)) ?? fail(e, `a contract calls ${nameOf(u)} before its definition`);
        if (gi.writes.some(w => w)) fail(e, 'a contract calls methods that write no arguments');
        const args = e === member ? [] : (e as ts.CallExpression).arguments;
        const as = args.map((x, i) => { const v = L(x); const pt = gi.params[i + 1].ty; return pt.k === 'int' ? cInt(v) : pt.k === 'num' ? asNumber(v, x) : asVal(v); });
        return { code: `(${q(nameOf(u))} ${[asVal(recv), ...as].join(' ')})`, ty: gi.result.ty as Ty, call: true };
      }
    }
    if (ts.isNumericLiteral(e)) {
      const v = Number(e.text);
      if (Number.isSafeInteger(v) && v >= 0) return { code: `(${v} : Nat)`, ty: 'nat' };
      return { code: numberLit(v), ty: { k: 'num' } };
    }
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand)) {
      const v = -Number(e.operand.text);
      if (Number.isSafeInteger(v)) return { code: `(${v} : Int)`, ty: { k: 'int' } };
      return { code: numberLit(v), ty: { k: 'num' } };
    }
    if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return { code: String(e.kind === ts.SyntaxKind.TrueKeyword), ty: { k: 'bool' } };
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return { code: jsString(e.text), ty: { k: 'str' } };
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
      const a = L(e.operand);
      if (a.ty === 'prop' || a.call) return { code: `(¬ ${asProp(a, e.operand)})`, ty: 'prop' };
      if (tk(a.ty) !== 'bool') fail(e, '! of a non-Boolean');
      return { code: `(!${a.code})`, ty: { k: 'bool' } };
    }
    if (ts.isParenthesizedExpression(e)) return L(e.expression);
    if (ts.isConditionalExpression(e)) {
      const c = asProp(L(e.condition), e.condition), a = L(e.whenTrue), b = L(e.whenFalse);
      if (a.ty === 'prop' || b.ty === 'prop') return { code: `(if ${c} then ${asProp(a, e.whenTrue)} else ${asProp(b, e.whenFalse)})`, ty: 'prop' };
      return { code: `(if ${c} then ${asVal(a)} else ${asVal(b)})`, ty: a.ty };
    }
    if (ts.isPropertyAccessExpression(e)) {
      const a = L(e.expression);
      const t = a.ty;
      if (e.name.text === 'length') {
        if (typeof t === 'object' && (t.k === 'arr' || t.k === 'recs' || t.k === 'nest')) return { code: `${asVal(a)}.size`, ty: 'nat' };
        if (tk(t) === 'str') return { code: `${asVal(a)}.length`, ty: 'nat' };
      }
      if (typeof t === 'object' && t.k === 'rec') {
        const fld = records.get(t.name)!.fields.find(([n]) => n === e.name.text) ?? fail(e.name, `no field ${e.name.text}`);
        return { code: `${asVal(a)}.${q(fld[0])}`, ty: { k: fld[1] } };
      }
      if (typeof t === 'object' && t.k === 'cls') {
        const fld = classes.get(t.name)!.fields.find(fl => fl.name === e.name.text) ?? fail(e.name, `no field ${e.name.text}`);
        return { code: `${asVal(a)}.${q(fld.name)}`, ty: fld.ty };
      }
      return fail(e, 'unsupported property in a contract');
    }
    if (ts.isElementAccessExpression(e)) {
      const a = L(e.expression), i = L(e.argumentExpression);
      const t = a.ty;
      const idx = isNat(i.ty) ? asVal(i) : tk(i.ty) === 'int' ? `(${asVal(i)}).toNat` : fail(e.argumentExpression, 'an index is an integer');
      if (typeof t === 'object' && (t.k === 'pair' || t.k === 'tuple')) {
        const k = strip(e.argumentExpression);
        if (!ts.isNumericLiteral(k) || !['0', '1'].includes(k.text)) fail(e.argumentExpression, 'a component of a pair is 0 or 1');
        return { code: `${asVal(a)}.${k.text === '0' ? '1' : '2'}`, ty: t.k === 'pair' ? { k: 'arr', el: t.el } : { k: k.text === '0' ? t.fst : t.snd } };
      }
      const bound = env.get(`@bound:${asVal(a)}:${idx}`);
      const read = bound ? `(${asVal(a)}[${idx}]'(${bound.code}))` : `${asVal(a)}[${idx}]!`;
      if (typeof t === 'object' && t.k === 'arr') return { code: read, ty: { k: t.el } };
      if (typeof t === 'object' && t.k === 'recs') return { code: read, ty: { k: 'rec', name: t.name } };
      if (typeof t === 'object' && t.k === 'nest') return { code: read, ty: t.el };
      return fail(e, 'indexing in a contract reads arrays');
    }
    if (ts.isArrayLiteralExpression(e)) {
      let elTy: Ty | undefined;
      const parts = e.elements.map(x => {
        if (ts.isSpreadElement(x)) { const a = L(x.expression); if (typeof a.ty === 'object') elTy = elTy ?? (a.ty.k === 'arr' ? { k: a.ty.el } : undefined); return asVal(a); }
        const v = L(x);
        if (typeof v.ty === 'object') elTy = elTy ?? v.ty;
        return `#[${tk(v.ty) === 'num' ? asNumber(v, x) : asVal(v)}]`;
      });
      const at: Ty = elTy && (elTy.k === 'num' || elTy.k === 'bool' || elTy.k === 'str') ? { k: 'arr', el: elTy.k } : elTy?.k === 'int' ? { k: 'arr', el: 'num' } : { k: 'arr', el: 'num' };
      return { code: parts.length ? `(${parts.join(' ++ ')})` : '#[]', ty: at };
    }
    if (ts.isCallExpression(e)) {
      const c = e.expression, args = e.arguments;
      if (ts.isIdentifier(c) && !fnNames.has(c.text)) {
        if (c.text === 'forall' || c.text === 'exists') {
          const i = args[0];
          if (!ts.isIdentifier(i)) fail(i, 'a quantified variable is an identifier');
          const inner = new Map(env);
          for (const key of inner.keys()) if (key.startsWith('@bound:') && key.includes(q(i.text))) inner.delete(key);
          inner.set(i.text, { code: q(i.text), ty: 'nat' });
          const range = asProp(logic(args[1], inner, old), args[1]);
          let witnessName = `h_${i.text}`;
          while (inner.has(`@witness:${witnessName}`)) witnessName += '_range';
          inner.set(`@witness:${witnessName}`, { code: witnessName, ty: 'prop' });
          const witness = q(witnessName);
          const bounds = (n: ts.Expression, proof: string) => {
            n = strip(n);
            if (!ts.isBinaryExpression(n)) return;
            if (n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
              bounds(n.left, `${proof}.1`);
              bounds(n.right, `${proof}.2`);
            } else if (n.operatorToken.kind === ts.SyntaxKind.LessThanToken) {
              const rhs = strip(n.right);
              if (!ts.isPropertyAccessExpression(rhs) || rhs.name.text !== 'length') return;
              const a = logic(rhs.expression, inner, old), index = logic(n.left, inner, old);
              if (!isNat(index.ty)) return;
              inner.set(`@bound:${asVal(a)}:${asVal(index)}`, { code: proof, ty: 'prop' });
            }
          };
          bounds(args[1], witness);
          const body = asProp(logic(args[2], inner, old), args[2]);
          return { code: c.text === 'forall' ? `(∀ ${q(i.text)} : Nat, ∀ (${witness} : ${range}), ${body})` : `(∃ ${q(i.text)} : Nat, ∃ (${witness} : ${range}), ${body})`, ty: 'prop' };
        }
        if (c.text === 'same') {
          const a = L(args[0]), b = L(args[1]);
          if (a.call) return { code: `(${a.code} = some ${asVal(b)})`, ty: 'prop' };
          if (b.call) return { code: `(${b.code} = some ${asVal(a)})`, ty: 'prop' };
          if (isIntish(a.ty) && isIntish(b.ty) && a.ty !== b.ty) return { code: `(${cInt(a)} = ${cInt(b)})`, ty: 'prop' };
          if (tk(a.ty) === 'num' || tk(b.ty) === 'num') return { code: `(${asNumber(a, args[0])} = ${asNumber(b, args[1])})`, ty: 'prop' };
          return { code: `(${asVal(a)} = ${asVal(b)})`, ty: 'prop' };
        }
        if (c.text === 'permutation') return { code: `(${asVal(L(args[0]))}.toList.Perm ${asVal(L(args[1]))}.toList)`, ty: 'prop' };
        if (c.text === 'subsequence') return { code: `(${asVal(L(args[0]))}.toList.Sublist ${asVal(L(args[1]))}.toList)`, ty: 'prop' };
        const cb = env.get(c.text);
        if (cb && typeof cb.ty === 'object' && cb.ty.k === 'fn') {
          const ft = cb.ty;
          if (args.length !== ft.params.length) fail(e, `the callback takes ${ft.params.length} arguments`);
          const as = args.map((x, i) => ft.params[i].k === 'num' ? asNumber(L(x), x) : asVal(L(x)));
          return { code: `(${cb.code} (${as.join(', ')}))`, ty: { k: ft.res } };
        }
        if (c.text === 'snapshot') {
          const frozen = new Map<string, CV>();
          for (const [name, value] of env) if (name.startsWith('@snapshot:')) frozen.set(name.slice(10), value);
          if (!frozen.size) fail(e, 'snapshot(e) is available in loop invariants');
          return logic(args[0], frozen, old);
        }
        if (c.text === 'old') { if (!old) fail(e, 'old(e) is available in @ensures'); return logic(args[0], old!, undefined); }
        if (c.text === 'String') return { code: `(${asNumber(L(args[0]), args[0])}).toJSString`, ty: { k: 'str' } };
      }
      if (ts.isPropertyAccessExpression(c) && ts.isIdentifier(c.expression) && c.expression.text === 'Number' && c.name.text === 'isNaN') return { code: `(${asNumber(L(args[0]), args[0])}).isNaN`, ty: { k: 'bool' } };
      if (ts.isPropertyAccessExpression(c) && ts.isIdentifier(c.expression) && c.expression.text === 'Number' && c.name.text === 'isSafeInteger') return { code: `(JS.Shallow.isSafeInteger ${asNumber(L(args[0]), args[0])})`, ty: { k: 'bool' } };
      if (ts.isPropertyAccessExpression(c) && c.name.text === 'toReversed') { const a = L(c.expression); return { code: `${asVal(a)}.reverse`, ty: a.ty }; }
      if (ts.isPropertyAccessExpression(c) && c.name.text === 'reduce') {
        const a = L(c.expression);
        if (typeof a.ty !== 'object' || a.ty.k !== 'arr' || a.ty.el !== 'num') fail(c.expression, 'reduce of an array of numbers in a contract');
        const fnE = strip(args[0]);
        if (args.length !== 2 || !ts.isArrowFunction(fnE) || fnE.parameters.length !== 2 || !ts.isExpression(fnE.body)) fail(e, 'reduce takes an arrow function of the accumulator and the element, and an initial value');
        const [acc, x] = (fnE as ts.ArrowFunction).parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : fail(p, 'callback parameters are identifiers'));
        const inner = new Map(env);
        inner.set(acc, { code: q(acc), ty: { k: 'num' } });
        inner.set(x, { code: q(x), ty: { k: 'num' } });
        const body = asNumber(logic((fnE as ts.ArrowFunction).body as ts.Expression, inner, old), fnE);
        return { code: `(${asVal(a)}.foldl (fun (${q(acc)} ${q(x)} : JS.Number) => ${body}) ${asNumber(L(args[1]), args[1])})`, ty: { k: 'num' } };
      }
      if (ts.isPropertyAccessExpression(c) && ['includes', 'indexOf', 'filter', 'map', 'some', 'every'].includes(c.name.text)) {
        const a = L(c.expression);
        if (typeof a.ty !== 'object' || a.ty.k !== 'arr') fail(c.expression, `${c.name.text} of an array in a contract`);
        const el: Ty = { k: (a.ty as { el: Prim }).el };
        const m = c.name.text;
        if (m === 'includes' || m === 'indexOf') {
          const v = L(args[0]);
          const x = el.k === 'num' ? asNumber(v, args[0]) : asVal(v);
          return m === 'includes' ? { code: `(includesA ${asVal(a)} ${x})`, ty: { k: 'bool' } } : { code: `(indexOfA ${asVal(a)} ${x})`, ty: { k: 'int' } };
        }
        const f = lambda(args[0], el, a, env, old);
        const asBool = (v: CV, n: ts.Node) => v.ty === 'prop' ? `(decide ${v.code})` : tk(v.ty) === 'bool' ? asVal(v) : fail(n, 'the callback returns a Boolean');
        const indexed = f.binders.length > 1;
        const lam = (body: string) => `(fun (${f.binders[0]} : ${leanType(el)})${indexed ? ` (${f.binders[1]} : Nat)` : ''} => ${body})`;
        if (m === 'map') {
          const rt = tk(f.body.ty) === 'nat' || tk(f.body.ty) === 'int' ? 'num' : tk(f.body.ty);
          if (rt !== 'num' && rt !== 'bool' && rt !== 'str') fail(args[0], 'the callback of map returns a primitive');
          const b = rt === 'num' ? asNumber(f.body, args[0]) : asVal(f.body);
          return { code: indexed ? `(mapI ${asVal(a)} ${lam(b)})` : `(${asVal(a)}.map ${lam(b)})`, ty: { k: 'arr', el: rt as Prim } };
        }
        const b = asBool(f.body, args[0]);
        if (m === 'filter') return { code: indexed ? `(filterI ${asVal(a)} ${lam(b)})` : `(${asVal(a)}.filter ${lam(b)})`, ty: a.ty };
        if (m === 'some') return { code: indexed ? `(someI ${asVal(a)} ${lam(b)})` : `(${asVal(a)}.any ${lam(b)})`, ty: { k: 'bool' } };
        return { code: indexed ? `(everyI ${asVal(a)} ${lam(b)})` : `(${asVal(a)}.all ${lam(b)})`, ty: { k: 'bool' } };
      }
      if (ts.isPropertyAccessExpression(c) && c.name.text === 'slice') {
        const a = L(c.expression);
        const n = (x: ts.Expression) => { const v = L(x); return isNat(v.ty) ? asVal(v) : tk(v.ty) === 'int' ? `(${asVal(v)}).toNat` : fail(x, 'a slice bound is an integer'); };
        return { code: `(${asVal(a)}.extract ${n(args[0])} ${args[1] ? n(args[1]) : `${asVal(a)}.size`})`, ty: a.ty };
      }
      if (ts.isIdentifier(c) && fnNames.has(c.text)) {
        const gi = infos.get(c.text)!;
        if (gi.writes.some(w => w)) fail(e, 'a contract calls functions that write no arguments');
        const as = args.map((x, i) => { const v = L(x); const pt = gi.params[i].ty; return pt.k === 'int' ? cInt(v) : pt.k === 'num' ? asNumber(v, x) : asVal(v); });
        return { code: `(${modelOf(c.text)} ${as.join(' ')})`, ty: gi.result.ty as Ty, call: true };
      }
      return fail(e, 'unsupported call in a contract');
    }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.getText(source);
      if (op === '&&' || op === '||') {
        if (op === '||' && ts.isPrefixUnaryExpression(strip(e.left)) && (strip(e.left) as ts.PrefixUnaryExpression).operator === ts.SyntaxKind.ExclamationToken) {
          const a = asProp(L((strip(e.left) as ts.PrefixUnaryExpression).operand), e.left), b = asProp(L(e.right), e.right);
          return { code: `(${a} → ${b})`, ty: 'prop' };
        }
        const a = asProp(L(e.left), e.left), b = asProp(L(e.right), e.right);
        return { code: `(${a} ${op === '&&' ? '∧' : '∨'} ${b})`, ty: 'prop' };
      }
      const isNull = (x: ts.Expression) => strip(x).kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(strip(x)) && (strip(x) as ts.Identifier).text === 'undefined');
      if (['===', '!==', '==', '!='].includes(op) && (isNull(e.left) || isNull(e.right))) {
        const v = L(isNull(e.left) ? e.right : e.left);
        if (!v.opt) fail(e, 'null and undefined are compared with a result of type T | null or T | undefined');
        return { code: `(${v.opt} ${op === '===' || op === '==' ? '=' : '≠'} none)`, ty: 'prop' };
      }
      const a = L(e.left), b = L(e.right);
      const numeric = (v: CV) => isIntish(v.ty) || tk(v.ty) === 'num';
      if (['===', '!==', '==', '!='].includes(op)) {
        const eq = op === '===' || op === '==';
        const logical = (v: CV) => v.ty === 'prop' || tk(v.ty) === 'bool';
        if (logical(a) && logical(b)) return { code: eq ? `(${asProp(a, e.left)} ↔ ${asProp(b, e.right)})` : `¬(${asProp(a, e.left)} ↔ ${asProp(b, e.right)})`, ty: 'prop' };
        if (isIntish(a.ty) && isIntish(b.ty)) {
          const [x, y] = a.ty === b.ty ? [asVal(a), asVal(b)] : [cInt(a), cInt(b)];
          return { code: `(${x} ${eq ? '=' : '≠'} ${y})`, ty: 'prop' };
        }
        if (numeric(a) && numeric(b)) return { code: `(JS.Number.equal ${asNumber(a, e.left)} ${asNumber(b, e.right)} = ${eq})`, ty: 'prop' };
        if (a.call && !b.call) return { code: eq ? `(${a.code} = some ${asVal(b)})` : `(${a.code} ≠ some ${asVal(b)})`, ty: 'prop' };
        return { code: `(${asVal(a)} ${eq ? '=' : '≠'} ${asVal(b)})`, ty: 'prop' };
      }
      if (['<', '<=', '>', '>='].includes(op)) {
        if (isIntish(a.ty) && isIntish(b.ty)) {
          const [x, y] = a.ty === b.ty ? [asVal(a), asVal(b)] : [cInt(a), cInt(b)];
          return { code: `(${x} ${{ '<': '<', '<=': '≤', '>': '>', '>=': '≥' }[op]} ${y})`, ty: 'prop' };
        }
        const x = asNumber(a, e.left), y = asNumber(b, e.right);
        const code = { '<': `JS.Number.lessThan ${x} ${y} = some true`, '<=': `JS.Number.lessThan ${y} ${x} = some false`, '>': `JS.Number.lessThan ${y} ${x} = some true`, '>=': `JS.Number.lessThan ${x} ${y} = some false` }[op]!;
        return { code: `(${code})`, ty: 'prop' };
      }
      if (op === '+' && tk(a.ty) === 'str' && tk(b.ty) === 'str') return { code: `(${asVal(a)} ++ ${asVal(b)})`, ty: { k: 'str' } };
      if (op === '/') return { code: `(JS.Number.div ${asNumber(a, e.left)} ${asNumber(b, e.right)})`, ty: { k: 'num' } };
      if (['+', '-', '*'].includes(op)) {
        if (isNat(a.ty) && isNat(b.ty) && op !== '-') return { code: `(${asVal(a)} ${op} ${asVal(b)})`, ty: 'nat' };
        if (isIntish(a.ty) && isIntish(b.ty)) return { code: `(${cInt(a)} ${op} ${cInt(b)})`, ty: { k: 'int' } };
        const g = { '+': 'JS.Number.add', '-': 'JS.Number.sub', '*': 'JS.Number.mul' }[op]!;
        return { code: `(${g} ${asNumber(a, e.left)} ${asNumber(b, e.right)})`, ty: { k: 'num' } };
      }
    }
    return fail(e, `unsupported contract expression ${ts.SyntaxKind[e.kind]}`);
  }

  /** Whether a contract expression reads `old` values. */
  function usesOld(e: ts.Node): boolean {
    let r = false;
    const w = (n: ts.Node) => { if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === 'old') r = true; ts.forEachChild(n, w); };
    w(e);
    return r;
  }

  /** The name of a unit: a function's, or `C.m` for the method or getter `m` of the class `C` and `C.constructor` for its constructor. */
  function nameOf(u: Unit): string {
    return unitNames.get(u)!;
  }

  /** A class's fields, constructor, methods and getters. */
  function collectClass(s: ts.ClassDeclaration) {
    const c = classes.get(s.name!.text)!;
    if (s.typeParameters) fail(s, 'generic classes are unsupported');
    for (const h of s.heritageClauses ?? []) if (h.token === ts.SyntaxKind.ExtendsKeyword) fail(h, 'classes do not extend other classes');
    const isStatic = (m: ts.ClassElement) => ts.getCombinedModifierFlags(m as ts.Declaration) & ts.ModifierFlags.Static;
    const memberName = (m: ts.ClassElement) => m.name && ts.isIdentifier(m.name) ? m.name.text : fail(m, 'class members have identifier names');
    for (const m of s.members) {
      if (isStatic(m)) fail(m, 'static members are unsupported');
      if (ts.isPropertyDeclaration(m)) {
        const n = memberName(m);
        if (m.questionToken) fail(m, 'class fields are mandatory');
        const ty = m.type ? typeOf(m.type, m)! : checkedType(tr.checker.getTypeAtLocation(m), m);
        if (ty.k === 'cls') fail(m, 'class fields are not class instances');
        c.fields.push({ name: n, ty, init: m.initializer, node: m });
        continue;
      }
      if (ts.isConstructorDeclaration(m)) {
        if (!m.body) fail(m, 'a constructor has a body');
        c.ctor = m;
        unitNames.set(m, `${c.name}.constructor`);
      } else if (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m)) {
        if (!m.body || m.asteriskToken || ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Async) fail(m, 'methods are ordinary methods with bodies');
        if (ts.isGetAccessorDeclaration(m) && m.parameters.length) fail(m, 'a getter takes no parameters');
        unitNames.set(m, `${c.name}.${memberName(m)}`);
      } else if (!ts.isSemicolonClassElement(m)) fail(m, 'class members are fields, a constructor, methods and getters');
      if (!ts.isSemicolonClassElement(m)) {
        c.units.push(m as Unit);
        decls.push(m as Unit);
        classOf.set(m as Unit, c);
      }
    }
    const names = [...c.fields.map(f => f.name), ...c.units.filter(u => !ts.isConstructorDeclaration(u)).map(u => nameOf(u).slice(c.name.length + 1))];
    if (new Set(names).size !== names.length) fail(s, 'the fields and methods of a class have distinct names');
    if (names.includes('constructor')) fail(s, 'a method is not named constructor');
    // A number field is an integer when its initializer and every value the class assigns it are
    // integers: literals, lengths, and sums, differences and products of these and integer fields.
    const ints = new Set(c.fields.filter(fl => fl.ty.k === 'num').map(fl => fl.name));
    const thisName = (e: ts.Expression) => { e = strip(e); return ts.isPropertyAccessExpression(e) && strip(e.expression).kind === ts.SyntaxKind.ThisKeyword ? e.name.text : undefined; };
    const intLike = (e: ts.Expression): boolean => {
      e = strip(e);
      if (ts.isNumericLiteral(e)) return Number.isInteger(Number(e.text));
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken) return intLike(e.operand);
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length') return true;
      if (thisName(e)) return ints.has(thisName(e)!);
      if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) return intLike(e.left) && intLike(e.right);
      if (ts.isConditionalExpression(e)) return intLike(e.whenTrue) && intLike(e.whenFalse);
      return false;
    };
    for (let changed = true; changed;) {
      changed = false;
      const drop = (n: string | undefined) => { if (n && ints.delete(n)) changed = true; };
      for (const fl of c.fields) if (ints.has(fl.name) && fl.init && !intLike(fl.init)) drop(fl.name);
      const scan = (n: ts.Node) => {
        if (ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind) && thisName(n.left) && ints.has(thisName(n.left)!) && !intLike(n.right)) drop(thisName(n.left));
        ts.forEachChild(n, scan);
      };
      scan(s);
    }
    for (const fl of c.fields) if (ints.has(fl.name)) fl.ty = { k: 'int' };
    // A class without a constructor has the implicit one, whose unit is the class declaration.
    if (!c.ctor) {
      unitNames.set(s, `${c.name}.constructor`);
      c.units.unshift(s);
      decls.push(s);
      classOf.set(s, c);
    }
  }

  /** The class whose instances a TypeScript expression denotes, if any. */
  function classOfExpr(e: ts.Expression): ClassInfo | undefined {
    const sym = tr.checker.getTypeAtLocation(e).getSymbol();
    return sym ? classes.get(sym.name) : undefined;
  }

  /** The constructor of a class. */
  function ctorOf(c: ClassInfo): Unit {
    return c.ctor ?? c.node;
  }

  /** The unit a node calls: a method call `x.m(...)`, a getter read `x.g` or a construction `new C(...)`. */
  function memberUnit(n: ts.Node): string | undefined {
    if (ts.isNewExpression(n) && ts.isIdentifier(n.expression) && classes.has(n.expression.text)) return nameOf(ctorOf(classes.get(n.expression.text)!));
    if (!ts.isPropertyAccessExpression(n)) return undefined;
    const c = classOfExpr(n.expression);
    if (!c) return undefined;
    const u = c.units.find(u => !ts.isConstructorDeclaration(u) && !ts.isClassDeclaration(u) && nameOf(u) === `${c.name}.${n.name.text}`);
    if (!u) return undefined;
    const called = ts.isCallExpression(n.parent) && n.parent.expression === n;
    if (ts.isGetAccessorDeclaration(u) === called) fail(n, ts.isGetAccessorDeclaration(u) ? `${n.name.text} is a getter` : `the method ${n.name.text} is called`);
    return nameOf(u);
  }

  function isCtor(u: Unit): boolean {
    return ts.isConstructorDeclaration(u) || ts.isClassDeclaration(u);
  }

  /** A call of a unit: a module function, a method or getter of an instance, or a constructor;
  `recv` is the instance, which a method gets as its first parameter. */
  function unitCall(e: ts.Expression): { g: string; recv?: ts.Expression; args: readonly ts.Expression[]; node: ts.Expression } | undefined {
    if (ts.isCallExpression(e) && ts.isIdentifier(e.expression) && fnNames.has(e.expression.text)) return { g: e.expression.text, args: e.arguments, node: e };
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
      const g = memberUnit(e.expression);
      return g ? { g, recv: e.expression.expression, args: e.arguments, node: e } : undefined;
    }
    if (ts.isPropertyAccessExpression(e) && !(ts.isCallExpression(e.parent) && e.parent.expression === e)) {
      const g = memberUnit(e);
      return g ? { g, recv: e.expression, args: [], node: e } : undefined;
    }
    if (ts.isNewExpression(e)) {
      const g = memberUnit(e);
      return g ? { g, args: e.arguments ?? [], node: e } : undefined;
    }
    return undefined;
  }

  /** The variable an object expression belongs to: a variable, `this`, or a field of `this`. */
  function rootName(e: ts.Expression): string | undefined {
    e = strip(e);
    if (ts.isIdentifier(e)) return e.text;
    if (e.kind === ts.SyntaxKind.ThisKeyword) return 'this';
    if (ts.isPropertyAccessExpression(e) && strip(e.expression).kind === ts.SyntaxKind.ThisKeyword) return 'this';
    return undefined;
  }

  /** `Math.random()`. */
  function isMathRandom(n: ts.Node): boolean {
    return ts.isCallExpression(n) && n.arguments.length === 0 && ts.isPropertyAccessExpression(n.expression) &&
      ts.isIdentifier(n.expression.expression) && n.expression.expression.text === 'Math' && n.expression.name.text === 'random';
  }
  /** Whether `n` draws a sample of `Math.random`. */
  function drawsRandom(n: ts.Node): boolean {
    return isMathRandom(n) || !!ts.forEachChild(n, c => drawsRandom(c) || undefined);
  }

  function unitParams(u: Unit): readonly ts.ParameterDeclaration[] {
    return ts.isClassDeclaration(u) ? [] : u.parameters;
  }

  /** The nodes a unit runs: a constructor's field initializers, then its body's statements. */
  function unitRoots(u: Unit): readonly ts.Node[] {
    if (ts.isArrowFunction(u)) return [u.body];
    const inits = isCtor(u) ? classOf.get(u)!.fields.flatMap(f => f.init ? [f.init] : []) : [];
    return [...inits, ...unitStmts(u)];
  }

  function unitStmts(u: Unit): readonly ts.Statement[] {
    if (ts.isArrowFunction(u)) return ts.isBlock(u.body) ? u.body.statements : [];
    return ts.isClassDeclaration(u) ? [] : u.body!.statements;
  }

  /** The module functions a declaration calls in its body, or with `inContracts` in its contract tags. */
  function callees(d: Unit, inContracts: boolean): Set<string> {
    const r = new Set<string>();
    const walk = (n: ts.Node) => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && fnNames.has(n.expression.text)) r.add(n.expression.text);
      const m = memberUnit(n);
      if (m) r.add(m);
      ts.forEachChild(n, walk);
    };
    const c = classOf.get(d);
    if (!inContracts) {
      if (c && (ts.isConstructorDeclaration(d) || ts.isClassDeclaration(d))) for (const fl of c.fields) if (fl.init) walk(fl.init);
      if (!ts.isClassDeclaration(d)) walk(d.body!);
      return r;
    }
    // Contract expressions are parsed apart from the module: their receivers' classes come from
    // the unit's class and its parameters' annotations.
    const paramClass = new Map(unitParams(d).flatMap(p => ts.isIdentifier(p.name) && p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName) && classes.has(p.type.typeName.text) ? [[p.name.text, classes.get(p.type.typeName.text)!] as const] : []));
    const walkContract = (n: ts.Node) => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && fnNames.has(n.expression.text)) r.add(n.expression.text);
      if (ts.isPropertyAccessExpression(n)) {
        const recv = strip(n.expression);
        const k = recv.kind === ts.SyntaxKind.ThisKeyword ? c : ts.isIdentifier(recv) ? paramClass.get(recv.text) : undefined;
        const u = k?.units.find(u => !isCtor(u) && nameOf(u) === `${k.name}.${n.name.text}`);
        if (u) r.add(nameOf(u));
      }
      ts.forEachChild(n, walkContract);
    };
    const fc = contractOf(d);
    for (const t of [...fc.requires, ...fc.ensures]) walkContract(t.expr);
    if (c) for (const t of c.invariant) walkContract(t.expr);
    if (!ts.isClassDeclaration(d)) for (const [st, lc] of contracts.loops) if (d.body!.pos <= st.pos && st.end <= d.body!.end) for (const t of lc.invariant) walkContract(t.expr);
    return r;
  }

  /** The components in an order where each comes after the components its functions call in their bodies or contracts. */
  function contractOrder(sccs: string[][]): string[][] {
    const sccOf = new Map(sccs.flatMap(c => c.map(n => [n, c] as const)));
    const res: string[][] = [], state = new Map<string[], 'active' | 'done'>();
    const visit = (c: string[]) => {
      if (state.get(c) === 'done') return;
      if (state.get(c) === 'active') fail(decls.find(d => nameOf(d) === c[0])!, `the contracts of ${c.join(', ')} call a function that calls ${c.length > 1 ? 'them' : 'it'}`);
      state.set(c, 'active');
      for (const n of c) for (const g of [...calls.get(n)!, ...contractCalls.get(n)!]) if (!imported.has(g) && sccOf.get(g) !== c) visit(sccOf.get(g)!);
      state.set(c, 'done');
      res.push(c);
    };
    for (const c of sccs) visit(c);
    return res;
  }

  /** The strongly connected components of the call graph, each after the ones it calls. */
  function tarjan(): string[][] {
    let index = 0;
    const idx = new Map<string, number>(), low = new Map<string, number>(), stack: string[] = [], on = new Set<string>(), res: string[][] = [];
    const visit = (v: string) => {
      idx.set(v, index); low.set(v, index); index++; stack.push(v); on.add(v);
      for (const w of calls.get(v)!) {
        if (imported.has(w)) continue;
        if (!idx.has(w)) { visit(w); low.set(v, Math.min(low.get(v)!, low.get(w)!)); }
        else if (on.has(w)) low.set(v, Math.min(low.get(v)!, idx.get(w)!));
      }
      if (low.get(v) === idx.get(v)) {
        const c: string[] = [];
        for (let w = stack.pop()!; ; w = stack.pop()!) { on.delete(w); c.push(w); if (w === v) break; }
        res.push(decls.map(d => nameOf(d)).filter(n => c.includes(n)));
      }
    };
    for (const d of decls) if (!idx.has(nameOf(d))) visit(nameOf(d));
    return res;
  }

  /** The type of a TypeScript type annotation. */
  function typeOf(t: ts.TypeNode | undefined, node: ts.Node): Ty | undefined {
    if (!t) return undefined;
    if (t.kind === ts.SyntaxKind.NumberKeyword) return { k: 'num' };
    if (t.kind === ts.SyntaxKind.BooleanKeyword) return { k: 'bool' };
    if (t.kind === ts.SyntaxKind.StringKeyword) return { k: 'str' };
    if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && records.has(t.typeName.text)) return { k: 'rec', name: t.typeName.text };
    if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && classes.has(t.typeName.text)) return { k: 'cls', name: t.typeName.text };
    if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword && ts.isArrayTypeNode(t.type)) return typeOf(t.type, node);
    if (ts.isTupleTypeNode(t) && t.elements.length === 2 && t.elements.every(x => ts.isNamedTupleMember(x) ? !x.questionToken && !x.dotDotDotToken : !ts.isOptionalTypeNode(x) && !ts.isRestTypeNode(x))) {
      const [a, b] = t.elements.map(x => typeOf(ts.isNamedTupleMember(x) ? x.type : x, node));
      if (isPrim(a) && isPrim(b)) return { k: 'tuple', fst: a.k, snd: b.k };
      if (a?.k === 'arr' && b?.k === 'arr' && a.el === b.el) return { k: 'pair', el: a.el };
    }
    if (ts.isFunctionTypeNode(t)) {
      if (t.typeParameters) fail(t, 'callback types are not generic');
      const ps = t.parameters.map(p => {
        if (p.dotDotDotToken || p.questionToken || !p.type) fail(p, 'callback parameters have explicit types');
        const pt = typeOf(p.type, p)!;
        if (!['num', 'bool', 'str', 'arr'].includes(pt.k)) fail(p, 'callback parameters are numbers, Booleans, strings or arrays of these');
        return pt;
      });
      if (!ps.length) fail(t, 'a callback takes parameters');
      if (ps.slice(0, -1).some(pt => pt.k === 'arr')) fail(t, 'an array parameter of a callback is its last');
      const r = typeOf(t.type, t)!;
      if (r.k !== 'num' && r.k !== 'bool' && r.k !== 'str') fail(t.type, 'a callback returns a number, a Boolean or a string');
      return { k: 'fn', params: ps, res: r.k };
    }
    const el = ts.isArrayTypeNode(t) ? t.elementType : ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && t.typeName.text === 'Array' && t.typeArguments?.length === 1 ? t.typeArguments[0] : undefined;
    if (el) {
      const e = typeOf(el, node);
      if (e && (e.k === 'num' || e.k === 'bool' || e.k === 'str')) return { k: 'arr', el: e.k };
      if (e && e.k === 'rec') return { k: 'recs', name: e.name };
      if (e && (e.k === 'arr' || e.k === 'nest' || e.k === 'tuple')) return { k: 'nest', el: e };
    }
    return fail(node, 'verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays');
  }
  /** The type of a TypeScript type the checker infers. */
  function checkedType(ty: ts.Type, node: ts.Node): Ty {
    if (ty.flags & ts.TypeFlags.NumberLike) return { k: 'num' };
    if (ty.flags & ts.TypeFlags.BooleanLike) return { k: 'bool' };
    if (ty.flags & ts.TypeFlags.StringLike) return { k: 'str' };
    const sym = ty.aliasSymbol ?? ty.getSymbol();
    if (sym && records.has(sym.name)) return { k: 'rec', name: sym.name };
    if (sym && classes.has(sym.name)) return { k: 'cls', name: sym.name };
    if (tr.checker.isTupleType(ty)) {
      const target = (ty as ts.TypeReference).target as ts.TupleType;
      const els = tr.checker.getTypeArguments(ty as ts.TypeReference).map(x => checkedType(x, node));
      if (els.length === 2 && target.elementFlags.every(fl => fl === ts.ElementFlags.Required) && isPrim(els[0]) && isPrim(els[1])) return { k: 'tuple', fst: els[0].k, snd: els[1].k };
    }
    if (tr.checker.isArrayType(ty)) {
      const [el] = tr.checker.getTypeArguments(ty as ts.TypeReference);
      const e = el && checkedType(el, node);
      if (e && (e.k === 'num' || e.k === 'bool' || e.k === 'str')) return { k: 'arr', el: e.k };
      if (e && e.k === 'rec') return { k: 'recs', name: e.name };
      if (e && (e.k === 'arr' || e.k === 'nest' || e.k === 'tuple')) return { k: 'nest', el: e };
    }
    return fail(node, `verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays, not ${tr.checker.typeToString(ty)}`);
  }
  function leanType(t: Ty): string {
    switch (t.k) {
      case 'int': return 'Int';
      case 'num': return 'JS.Number';
      case 'bool': return 'Bool';
      case 'str': return 'JS.JSString';
      case 'arr': return `Array ${primLean[t.el]}`;
      case 'nest': return `Array (${leanType(t.el)})`;
      case 'tuple': return `(${primLean[t.fst]} × ${primLean[t.snd]})`;
      case 'rec': case 'cls': return ref(t.name);
      case 'recs': return `Array ${ref(t.name)}`;
      case 'fn': return `(${t.params.map(leanType).join(' × ')} → ${primLean[t.res]})`;
      case 'pair': return `(Array ${primLean[t.el]} × Array ${primLean[t.el]})`;
    }
  }
  /** The shallow value of a variable `x` of the state `s`. */
  function sval(t: Ty, x: string): string {
    switch (t.k) {
      case 'int': return `.int ${x}`;
      case 'num': return `.num ${x}`;
      case 'bool': return `.bool ${x}`;
      case 'str': return `.str ${x}`;
      case 'arr': return `.arr (${x}.toList.map Enc.enc)`;
      case 'rec': return `.record (JS.Shallow.Record.fields ${x})`;
      case 'recs': return `.records (${x}.toList.map JS.Shallow.Record.fields)`;
      case 'nest': return `SVal.nest (Nest.of ${x})`;
      case 'tuple': return `.arr [Enc.enc ${x}.1, Enc.enc ${x}.2]`;
      case 'cls': return `.inst (${q(t.name + '_inst')} ${x})`;
      case 'fn': return '.fn';
      case 'pair': return fail(source, 'a pair of arrays is a result');
    }
  }
  function zero(t: Ty): string {
    switch (t.k) {
      case 'int': return '0';
      case 'num': return 'JS.Number.posZero';
      case 'bool': return 'false';
      case 'str': return '(JS.JSString.ofString "")';
      case 'arr': case 'recs': case 'nest': return '#[]';
      case 'tuple': return `(${zero({ k: t.fst })}, ${zero({ k: t.snd })})`;
      case 'rec': case 'cls': case 'fn': case 'pair': return 'default';
    }
  }

  /** The commands of a strongly connected component of functions. */
  function component(fs: Unit[]): string[] {
    const names = fs.map(f => nameOf(f));
    const recursive = fs.length > 1 || calls.get(names[0])!.has(names[0]);
    const random = fs.some(f => {
      let r = false;
      const w = (n: ts.Node) => {
        if (isMathRandom(n)) r = true;
        const g = ts.isCallExpression(n) && ts.isIdentifier(n.expression) ? n.expression.text : undefined;
        if (g && !names.includes(g) && infos.get(g)?.random) r = true;
        ts.forEachChild(n, w);
      };
      unitRoots(f).forEach(w);
      return r;
    });

    for (const f of fs) infos.set(nameOf(f), { ...signature(f, names), random });
    if (recursive) for (let pass = 0; pass < 3; pass++) fs.forEach(f => fn(f, names, recursive, pass === 0, true));
    const parts = fs.map(f => fn(f, names, recursive));
    const opaque = recursive ? [] : parts.filter(p => !specFnNames.has(p.name)).map(p => at(p.f, `attribute [irreducible] ${q(p.name)}`));
    // The automation unfolds the `@spec` methods and getters that contracts read.
    const transparent = recursive ? [] : (parts as (Part & { specEq?: string })[]).filter(p => p.specEq).map(p => at(p.f, p.specEq!));
    return [...parts.map(p => p.decls), ...parts.map(p => p.declsB), ...linkCommands(parts, recursive), ...parts.filter(p => specFnNames.has(p.name)).map(p => `ts_spec_equations ${q(p.name)}`), ...contractCommands(parts as CPart[], recursive), ...opaque, ...transparent];
  }

  /** The signature of a function, from its declaration and its body's writes; a method's first parameter is its receiver `this`. */
  function signature(f: Unit, scc: string[]): FnInfo {
    const name = nameOf(f);
    const c = classOf.get(f);
    const receiver: Var[] = c && !isCtor(f) ? [{ name: 'this', ty: { k: 'cls', name: c.name }, param: true, node: f }] : [];
    const params: Var[] = [...receiver, ...unitParams(f).map(p => {
      if (!ts.isIdentifier(p.name) || !p.type || p.initializer || p.questionToken || p.dotDotDotToken) fail(p, 'verification requires identifier parameters with explicit types');
      return { name: p.name.text, ty: typeOf(p.type, p)!, param: true, node: p };
    })];
    const result = resultOf(f);
    return { name, params, writes: params.map(() => false), result, scc, outType: '', random: false, emit: () => '' };
  }

  function resultOf(f: Unit): Result {
    const throws = !classOf.has(f) && mayThrow(f);
    if (isCtor(f)) return { ty: { k: 'cls', name: classOf.get(f)!.name }, nullable: false, throws };
    if (ts.isClassDeclaration(f) || ts.isConstructorDeclaration(f)) return fail(f, 'unreachable');
    const resultType = f.type;
    if (resultType?.kind === ts.SyntaxKind.VoidKeyword) return { ty: { k: 'unit' }, nullable: false, throws };
    // `T | null` for a number, `T | undefined` for an object.
    const absent = (t: ts.TypeNode) => (ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword) || t.kind === ts.SyntaxKind.UndefinedKeyword;
    if (!resultType) {
      const ty = tr.checker.getSignatureFromDeclaration(f)!.getReturnType();
      if (ty.flags & ts.TypeFlags.Void) return { ty: { k: 'unit' }, nullable: false, throws };
      if (ty.isUnion() && !(ty.flags & ts.TypeFlags.BooleanLike)) {
        const parts = ty.types.filter(u => !(u.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)));
        if (parts.length !== 1 || parts.length === ty.types.length) fail(f, 'unions other than T | null and T | undefined are not supported');
        return nullableOf(checkedType(parts[0], f), ty.types.some(u => u.flags & ts.TypeFlags.Undefined) ? 'undefined' : 'null', f, throws);
      }
      return { ty: checkedType(ty, f), nullable: false, throws };
    }
    if (ts.isUnionTypeNode(resultType)) {
      const parts = resultType.types.filter(t => !absent(t));
      if (parts.length !== 1 || parts.length === resultType.types.length) fail(resultType, 'unions other than T | null and T | undefined are not supported');
      return nullableOf(typeOf(parts[0], resultType)!, resultType.types.some(t => t.kind === ts.SyntaxKind.UndefinedKeyword) ? 'undefined' : 'null', resultType, throws);
    }
    return { ty: typeOf(resultType, f)!, nullable: false, throws };
  }
  /** A result that may be absent: a number or `null`, or an object or `undefined`. */
  function nullableOf(ty: Ty, absent: 'null' | 'undefined', n: ts.Node, throws: boolean): Result {
    if (isObj(ty) !== (absent === 'undefined')) fail(n, 'a result is a number or null, or an object or undefined');
    return { ty, nullable: true, throws };
  }
  /** Whether a function's body has a `throw` statement. */
  /** The literal message of `throw new Error(message)`; other thrown values leave the model. */
  function thrownMessage(st: ts.ThrowStatement): string | undefined {
    const x = st.expression && strip(st.expression);
    if (!x || !ts.isNewExpression(x) || !ts.isIdentifier(x.expression) || x.expression.text !== 'Error' || x.arguments?.length !== 1) return undefined;
    const m = x.arguments[0];
    return ts.isStringLiteral(m) || ts.isNoSubstitutionTemplateLiteral(m) ? m.text : undefined;
  }

  function mayThrow(f: Unit): boolean {
    let r = false;
    const w = (n: ts.Node) => { if (ts.isThrowStatement(n) && thrownMessage(n) !== undefined) r = true; if (!ts.isFunctionLike(n) || n === f) ts.forEachChild(n, w); };
    w(f);
    return r;
  }

  function fn(f: Unit, scc: string[], recursive: boolean, firstPass = false, inferOnly = false): Part {
    const name = nameOf(f);
    const info = infos.get(name)!;
    if (firstPass) info.result = resultOf(f);
    const vars = new Map<string, Var>();
    const declare = (n: ts.Identifier, ty: Ty, param: boolean) => {
      const prior = vars.get(n.text);
      if (prior && (prior.param || param || !tyEq(prior.ty, ty))) fail(n, `the variable ${n.text} is declared twice with different types`);
      if (n.text === 'arguments') fail(n, 'the name arguments is reserved');
      if (fnNames.has(n.text)) fail(n, `the variable ${n.text} shadows a function`);
      if (!prior) vars.set(n.text, { name: n.text, ty, param, node: n });
    };
    const cls = classOf.get(f);
    for (const p of info.params) {
      if (p.name === 'this') vars.set('this', { ...p });
      else declare(p.node.getChildAt(0) as ts.Identifier, p.ty, true);
    }
    // A constructor's receiver is a variable of its state, initialized by the field initializers.
    if (cls && isCtor(f)) vars.set('this', { name: 'this', ty: { k: 'cls', name: cls.name }, param: false, node: f });
    // Locals, and the kinds of numeric variables: an integer when it is used as an integer (an
    // index, an operand of a shift, or a definition of such a variable) or when all its
    // definitions are integers. Definitions of an integer that are not integers are converted.
    const defs = new Map<string, ts.Expression[]>();
    const intDemand = new Set<string>();
    /** Variables whose types are their elements', from destructuring. */
    const fixed = new Set<string>();
    const selfArgs: [string, number, ts.Expression][] = [];
    const walk = (n: ts.Node) => {
      if (ts.isVariableDeclarationList(n)) {
        if (!(n.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const))) fail(n, 'verification requires let or const declarations');
        // The head `const [x, y]` of a `for-of` loop over pairs: the names have the pair's element types.
        if (ts.isForOfStatement(n.parent) && n.parent.initializer === n) {
          const d = n.declarations[0];
          if (!(n.flags & ts.NodeFlags.Const) || n.declarations.length !== 1 || !ts.isArrayBindingPattern(d.name)) fail(n, 'a for-of declaration is const [x, y] of pairs');
          const els = d.name.elements;
          if (els.length !== 2 || !els.every(x => ts.isBindingElement(x) && !x.dotDotDotToken && !x.initializer && ts.isIdentifier(x.name))) fail(d, 'a for-of declaration is const [x, y] of pairs');
          const pt = checkedType(tr.checker.getTypeAtLocation(n.parent.expression), n.parent.expression);
          if (pt.k !== 'nest' || pt.el.k !== 'tuple') fail(n.parent.expression, 'a for-of declaration const [x, y] iterates an array of pairs');
          const pair = pt.el as { fst: Prim; snd: Prim };
          [pair.fst, pair.snd].forEach((k, i) => {
            const x = (els[i] as ts.BindingElement).name as ts.Identifier;
            declare(x, { k }, false);
            fixed.add(x.text);
          });
          return;
        }
        for (const d of n.declarations) {
          if (ts.isArrayBindingPattern(d.name)) {
            if (!d.initializer) fail(d, 'a destructuring declaration has an initializer');
            const els = d.name.elements;
            if (els.length !== 2 || !ts.isBindingElement(els[0]) || !ts.isBindingElement(els[1]) || els[0].dotDotDotToken ||
                !ts.isIdentifier(els[0].name) || !ts.isIdentifier(els[1].name) || els[0].initializer || els[1].initializer) fail(d, 'destructuring declarations have the form [head, ...tail] or [x, y]');
            const at = checkedType(tr.checker.getTypeAtLocation(d.initializer!), d.initializer!);
            if (!els[1].dotDotDotToken) {
              if (at.k !== 'tuple') fail(d.initializer!, 'a destructured [x, y] is a pair');
              const pt = at as { fst: Prim; snd: Prim };
              [pt.fst, pt.snd].forEach((k, i) => {
                declare((els[i] as ts.BindingElement).name as ts.Identifier, { k }, false);
                fixed.add(((els[i] as ts.BindingElement).name as ts.Identifier).text);
              });
              continue;
            }
            if (at.k !== 'arr') fail(d.initializer!, 'a destructured array is an array of primitives');
            declare(els[0].name as ts.Identifier, { k: at.el }, false);
            fixed.add((els[0].name as ts.Identifier).text);
            declare(els[1].name as ts.Identifier, at, false);
            continue;
          }
          if (!ts.isIdentifier(d.name) || !d.initializer) fail(d, 'verification requires initialized identifier declarations');
          const filled = fillOf(d.initializer);
          const k = typeOf(d.type, d) ?? (filled && !filled.map ? { k: 'arr', el: checkedType(tr.checker.getTypeAtLocation(filled.value), filled.value).k as Prim } as Ty : declaredType(d));
          declare(d.name, k, false);
          defs.set(d.name.text, [...(defs.get(d.name.text) ?? []), d.initializer]);
        }
      }
      if (ts.isBinaryExpression(n) && ts.isIdentifier(n.left) && isAssign(n.operatorToken.kind)) {
        defs.set(n.left.text, [...(defs.get(n.left.text) ?? []), n.right]);
      }
      if (ts.isForOfStatement(n) && ts.isIdentifier(strip(n.initializer as ts.Expression))) fixed.add((strip(n.initializer as ts.Expression) as ts.Identifier).text);
      if (ts.isElementAccessExpression(n)) demandInt(n.argumentExpression);
      if (ts.isBinaryExpression(n) && (n.operatorToken.kind === ts.SyntaxKind.GreaterThanGreaterThanToken || n.operatorToken.kind === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken)) demandInt(n.left);
      if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && ts.isIdentifier(n.operand) &&
          (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) intDemand.add(n.operand.text);
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === 'slice' &&
          !(tr.checker.getTypeAtLocation(n.expression.expression).flags & ts.TypeFlags.StringLike)) n.arguments.forEach(demandInt);
      const uc = ts.isExpression(n) ? unitCall(n) : undefined;
      if (uc) {
        const g = uc.g, off = uc.recv ? 1 : 0;
        if (scc.includes(g)) uc.args.forEach((a, i) => selfArgs.push([g, i + off, a]));
        else uc.args.forEach((a, i) => { if (infos.get(g)!.params[i + off]?.ty.k === 'int') demandInt(a); });
      }
      ts.forEachChild(n, walk);
    };
    /** The type of an unannotated declaration: TypeScript's, or for an initializer TypeScript types
    as `any`, the type of its reads of the variables declared before it. */
    const declaredType = (d: ts.VariableDeclaration): Ty => {
      const t = tr.checker.getTypeAtLocation(d.name);
      if (!(t.flags & ts.TypeFlags.Any)) return checkedType(t, d);
      const of = (e: ts.Expression): Ty | undefined => {
        e = strip(e);
        if (ts.isNumericLiteral(e)) return { k: 'num' };
        if (ts.isIdentifier(e)) { const v = vars.get(e.text); return v && (v.ty.k === 'int' ? { k: 'num' } : v.ty); }
        if (ts.isElementAccessExpression(e)) { const a = of(e.expression); return a?.k === 'arr' ? { k: a.el } : a?.k === 'nest' ? a.el : undefined; }
        if (ts.isBinaryExpression(e) && ['+', '-', '*', '/'].includes(e.operatorToken.getText(source))) {
          const [a, b] = [of(e.left), of(e.right)];
          return a?.k === 'num' && b?.k === 'num' ? { k: 'num' } : undefined;
        }
        return undefined;
      };
      return of(d.initializer!) ?? checkedType(t, d);
    };
    const demandInt = (e: ts.Expression): void => {
      e = strip(e);
      if (ts.isIdentifier(e)) intDemand.add(e.text);
      else if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) { demandInt(e.left); demandInt(e.right); }
      else if (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) { if (ts.isIdentifier(e.operand)) intDemand.add(e.operand.text); }
    };
    unitRoots(f).forEach(walk);
    // The variables of `@decreases` measures are integers.
    const tagged = (n: ts.Node) => {
      const tag = contracts.functions.get(n)?.decreases ?? contracts.loops.get(n as Loop)?.decreases;
      if (tag) {
        const ids = (m: ts.Node) => { if (ts.isIdentifier(m) && !(ts.isPropertyAccessExpression(m.parent) && m.parent.name === m)) intDemand.add(m.text); ts.forEachChild(m, ids); };
        ids(tag.expr);
      }
      ts.forEachChild(n, tagged);
    };
    tagged(f);
    for (let size = -1; size !== intDemand.size;) {
      size = intDemand.size;
      for (const n of [...intDemand]) for (const d of defs.get(n) ?? []) demandInt(d);
      for (const [g, i, a] of selfArgs) if (g === name ? intDemand.has(info.params[i]?.name) : infos.get(g)!.params[i]?.ty.k === 'int') demandInt(a);
    }
    for (const v of vars.values()) if (v.ty.k === 'num' && !fixed.has(v.name) && (!v.param || intDemand.has(v.name))) v.ty = { k: 'int' };
    for (let changed = true; changed;) {
      changed = false;
      for (const v of vars.values()) {
        if (v.ty.k !== 'int' || v.param || intDemand.has(v.name)) continue;
        if ((defs.get(v.name) ?? []).some(d => !intExpr(d))) { v.ty = { k: 'num' }; changed = true; }
      }
    }
    // Parameters keep the types callers see; a parameter used as an integer is an integer.
    info.params.forEach((p, i) => { p.ty = vars.get(p.name)!.ty; });
    if (ts.isArrowFunction(f) && arrows.has(f)) for (const p of info.params) if (p.ty.k === 'int') fail(p.node, 'a parameter of an arrow function is a number, not an index');
    function intExpr(e: ts.Expression): boolean {
      e = strip(e);
      if (ts.isNumericLiteral(e)) return Number.isInteger(Number(e.text));
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand)) return Number.isInteger(Number(e.operand.text)) && Number(e.operand.text) !== 0 && Number(e.operand.text) <= 2 ** 53;
      if (ts.isIdentifier(e)) return vars.get(e.text)?.ty.k === 'int';
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length') return true;
      const uc = unitCall(e);
      if (uc) return (scc.includes(uc.g) && firstPass) || infos.get(uc.g)!.result.ty.k === 'int';
      if (ts.isConditionalExpression(e)) return intExpr(e.whenTrue) && intExpr(e.whenFalse);
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.getText(source);
        if (['+', '-', '*'].includes(op)) return intExpr(e.left) && intExpr(e.right);
        if (op === '>>' || op === '>>>') return true;
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ts.isIdentifier(e.expression.expression) && e.expression.expression.text === 'Math' && e.expression.name.text === 'floor') return true;
      return false;
    }
    const all = [...vars.values()];
    const V = (n: string) => vars.get(n);
    const varLit = (v: Var) => `.${q(v.name)}`;
    const slotLit = (sl: Slot) => `⟨${varLit(sl.v)}, ${sl.mutable}, ${sl.init}⟩`;
    // The receiver `this` is not a binding of the scopes.
    const scopeLit = (sc: Scope) => `[${sc.filter(sl => sl.v.name !== 'this').map(slotLit).join(', ')}]`;
    // Scope lists are shared: each distinct one is an abbreviation.
    const scopeDefs = new Map<string, string>();
    const scsLit = (scs: Scope[]) => {
      const text = `[${scs.map(scopeLit).join(', ')}]`;
      if (!scopeDefs.has(text)) scopeDefs.set(text, `scs${scopeDefs.size}`);
      return scopeDefs.get(text)!;
    };
    const SCS = (scs: Scope[]) => `(σ := State) (scs := ${scsLit(scs)})`;
    const find = (scs: Scope[], n: ts.Identifier | ts.Expression): Slot => {
      const text = ts.isIdentifier(n) ? n.text : n.kind === ts.SyntaxKind.ThisKeyword ? 'this' : fail(n, 'expected a variable');
      for (const sc of scs) for (const sl of sc) if (sl.v.name === text) {
        if (!sl.init) fail(n, `${text} is read before its initialization`);
        return sl;
      }
      return fail(n, `unknown variable ${text}`);
    };
    const findName = (scs: Scope[], text: string): Slot => {
      for (const sc of scs) for (const sl of sc) if (sl.v.name === text && sl.init) return sl;
      return fail(f, `${text} is not initialized where the arrow function is`);
    };
    /** In an arrow function, the variables it captures, read from its closure's environment. */
    const arrowInfo = ts.isArrowFunction(f) ? arrows.get(f)! : undefined;
    /** The captured variable a name of an arrow function's body denotes. */
    const captured = (n: ts.Expression, scs: Scope[]): Var | undefined => {
      const x = strip(n);
      if (!arrowInfo || !ts.isIdentifier(x)) return undefined;
      if (scs.some(sc => sc.some(sl => sl.v.name === x.text))) return undefined;
      return arrowInfo.captured.find(v => v.name === x.text);
    };
    /** The field of the receiver that `this.f` denotes. */
    const thisField = (e: ts.Expression): FieldInfo | undefined => {
      e = strip(e);
      if (!cls || !ts.isPropertyAccessExpression(e) || strip(e.expression).kind !== ts.SyntaxKind.ThisKeyword) return undefined;
      return cls.fields.find(fl => fl.name === (e as ts.PropertyAccessExpression).name.text);
    };
    /** An array variable or an array field of the receiver: its element type, its value in the state `s`, and its setter. */
    type ARef = { el: Prim; get: string; setter: string; sl: Slot; field?: FieldInfo };
    const arrRef = (e: ts.Expression, scs: Scope[]): ARef | undefined => {
      e = strip(e);
      if (ts.isIdentifier(e) && V(e.text)?.ty.k === 'arr') {
        const sl = find(scs, e);
        return { el: (sl.v.ty as { el: Prim }).el, get: `s.${q(sl.v.name)}`, setter: setter(sl.v), sl };
      }
      const fl = thisField(e);
      if (fl && fl.ty.k === 'arr') return { el: fl.ty.el, get: `s.«this».${q(fl.name)}`, setter: `set_this_${fl.name}`, sl: find(scs, (e as ts.PropertyAccessExpression).expression), field: fl };
      return undefined;
    };
    /** An array-of-pairs field of the receiver. */
    const pairsField = (e: ts.Expression): FieldInfo | undefined => {
      const fl = thisField(e);
      return fl && fl.ty.k === 'nest' && fl.ty.el.k === 'tuple' ? fl : undefined;
    };
    /** The `ArrR` and `ArrW` judgments of an array variable or field. */
    const arrR = (r: ARef) => r.field ? `(this_${r.field.name}_R hrecv)` : `(ArrR.var (sl := ${slotLit(r.sl)}) (by decide) rfl ${getter(r.sl.v)} ${hget})`;
    const arrW = (r: ARef) => r.field ? `(this_${r.field.name}_W hrecv (by rw [hwr]; decide))` : `(ArrW.var (sl := ${slotLit(r.sl)}) (by decide) rfl (by rw [hwr]; decide) ${getter(r.sl.v)} ${hget} ${r.setter} (fun _ _ => rfl) ${r.setter}_other (fun _ _ => rfl))`;
    /** `a[i]` of a variable holding an array of arrays: its slot and the integer key. */
    const nestRow = (e: ts.Expression, scs: Scope[]): { sl: Slot; key: PE } | undefined => {
      e = strip(e);
      if (!ts.isElementAccessExpression(e) || !ts.isIdentifier(strip(e.expression)) || V((strip(e.expression) as ts.Identifier).text)?.ty.k !== 'nest') return undefined;
      return { sl: find(scs, strip(e.expression) as ts.Identifier), key: asInt(pure(e.argumentExpression, scs), e.argumentExpression) };
    };
    let fresh = 0;
    const nm = () => `x${fresh++}`;
    /** A pair a variable or an element `a[i]` of an array of pairs holds; its element types, its
    shallow value as a Lean term of type `Option (α × β)`, and the proof of its judgment: `SimPair`
    without effects, `SimPairR` (`eff`) for an element of a field at a key whose effects write
    nothing. */
    const pairExpr = (e: ts.Expression, scs: Scope[]): { fst: Prim; snd: Prim; model: string; proof: string; eff: boolean } | undefined => {
      e = strip(e);
      const S = SCS(scs);
      if (ts.isIdentifier(e) && V(e.text)?.ty.k === 'tuple') {
        const sl = find(scs, e);
        const t = sl.v.ty as { fst: Prim; snd: Prim };
        return { fst: t.fst, snd: t.snd, eff: false, model: `some s.${q(sl.v.name)}`, proof: `(pair_var ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} (by rw [hwr]; decide))` };
      }
      if (ts.isElementAccessExpression(e) && pairsField(e.expression)) {
        const fl = pairsField(e.expression)!;
        const t = (fl.ty as { el: Ty }).el as { fst: Prim; snd: Prim };
        if (hasEffects(e.argumentExpression)) {
          const k = effStored(e.argumentExpression, scs, { k: 'int' }, true);
          return { fst: t.fst, snd: t.snd, eff: true, model: `(${k.model}).bind fun p => idx p.2.«this».${q(fl.name)} p.1`,
            proof: `(pair_elemPR (this_${fl.name}_PR (scs := ${scsLit(scs)}) hrecv) ${k.proof})` };
        }
        const k = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm();
        return { fst: t.fst, snd: t.snd, eff: false, model: `(${k.model}).bind fun ${x} => idx s.«this».${q(fl.name)} ${x}`, proof: `(pair_elemP (this_${fl.name}_PR (scs := ${scsLit(scs)}) hrecv) ${k.proof})` };
      }
      if (ts.isElementAccessExpression(e) && ts.isIdentifier(strip(e.expression))) {
        const v = V((strip(e.expression) as ts.Identifier).text);
        if (v?.ty.k !== 'nest' || v.ty.el.k !== 'tuple') return undefined;
        const sl = find(scs, strip(e.expression));
        const t = v.ty.el as { fst: Prim; snd: Prim };
        const k = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm();
        return { fst: t.fst, snd: t.snd, eff: false, model: `(${k.model}).bind fun ${x} => idx s.${q(sl.v.name)} ${x}`, proof: `(pair_elem ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${k.proof})` };
      }
      return undefined;
    };
    /** A pair without effects, as `pairExpr` gives it. */
    const pairExprP = (e: ts.Expression, scs: Scope[]) => {
      const pe = pairExpr(e, scs);
      if (pe?.eff) unlinkedOnly(e, 'a pair read at a key with effects, other than as an argument of a method or an assigned element,');
      return pe;
    };
    const getter = (v: Var) => `(fun (s : State) => s.${q(v.name)})`;
    const hget = '(fun _ => rfl)';
    /** Constructs without link lemmas, in units that have models only and in constructors, whose
    links do not simulate their bodies. */
    const unlinkedOnly = (n: ts.Node, what: string) => { if (!unlinkedUnits.has(name) && !isCtor(f)) fail(n, `${what} is unsupported in a linked unit`); };
    const inScope = '(by decide)';

    // Which variables the body writes: arrays it writes in place or passes to a function that
    // writes them, and records whose fields it assigns.
    const written = new Set<string>();
    const sccCalls: [string, number, string][] = [];
    const scanW = (n: ts.Node) => {
      if (ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind)) {
        const l = strip(n.left);
        const targets = ts.isArrayLiteralExpression(l) ? l.elements.map(x => strip(x as ts.Expression)) : [l];
        for (const x of targets) {
          if (ts.isElementAccessExpression(x) || ts.isPropertyAccessExpression(x)) {
            let y = strip(x.expression);
            while (ts.isElementAccessExpression(y)) y = strip(y.expression);
            const r = rootName(y); if (r) written.add(r);
          }
        }
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ['push', 'pop', 'shift'].includes(n.expression.name.text)) { const r = rootName(n.expression.expression); if (r) written.add(r); }
      const uc = ts.isExpression(n) ? unitCall(n) : undefined;
      if (uc) {
        const g = uc.g;
        [...(uc.recv ? [uc.recv] : []), ...uc.args].forEach((a, i) => {
          const r = rootName(a);
          if (!r || rootName(strip(a)) !== r || !(ts.isIdentifier(strip(a)) || strip(a).kind === ts.SyntaxKind.ThisKeyword)) return;
          if (scc.includes(g)) sccCalls.push([g, i, r]);
          else if (infos.get(g)!.writes[i]) written.add(r);
        });
      }
      ts.forEachChild(n, scanW);
    };
    unitRoots(f).forEach(scanW);
    info.writes = info.params.map(v => isObj(v.ty) && written.has(v.name));
    const result = info.result;
    const params: Scope = info.params.map(v => ({ v: V(v.name)!, mutable: true, init: true }));
    const writable = all.filter(v => isObj(v.ty) && written.has(v.name));
    // The pair variables that share a pair of another value: those declared from an element of an
    // array of pairs or another pair variable.
    const sharedPairs = new Set<string>();
    const scanShared = (n: ts.Node) => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && !ts.isArrayLiteralExpression(strip(n.initializer)) &&
          V(n.name.text)?.ty.k === 'tuple') sharedPairs.add(n.name.text);
      ts.forEachChild(n, scanShared);
    };
    unitRoots(f).forEach(scanShared);
    const fvLit = `[${all.filter(v => sharedPairs.has(v.name)).map(varLit).join(', ')}]`;
    /** The prototypes of a function's instance variables, by their classes. */
    /** The instance variables of a function, with their classes' prototypes in its context. */
    const instLocals = all.filter(v => v.ty.k === 'cls' && v.name !== 'this');
    /** The environment facts of the body of a \`for-of\` loop, whose context \`ctx\` has the function's. */
    const isMethodUnit = !!cls && (ts.isMethodDeclaration(f) || ts.isGetAccessorDeclaration(f));
    const ctxEnv = (ctx: string) => isMethodUnit
      ? `    have henv := (show ${q(cls!.name + '_Env')} ${ctx}.s₀ ${ctx}.menv ${ctx}.realm ${classLocRaw(cls!).map(q).join(' ')} from henv)\n    have hprotos := (show ${ctx}.protos = _ from hprotos)\n`
      : cls ? '' : `    have henv := (show ${env} ${ctx}.s₀ ${ctx}.menv ${ctx}.realm ${locArgs} from henv)\n    have hown := (show ∀ l' ∈ ${ctx}.owned, ∀ o, ${ctx}.s₀.obj? l' = some o → ∀ c, o.kind ≠ .closure c from hown)\n    have hprotos := (show ${ctx}.protos = _ from hprotos)\n`;
    const protosOf = (Var: string) => `([${all.filter(v => v.ty.k === 'cls' && v.name !== 'this').map(v => `(${varLit(v)}, ${q((v.ty as { name: string }).name + '_proto')})`).join(', ')}] : List (${Var} × Loc))`;
    // Function-typed parameters: the callbacks, whose models are parameters of the body's model
    // rather than fields of the state, as their closures implement them for the whole call.
    const fnParams = params.filter(sl => isFn(sl.v.ty));
    const stateVars = all.filter(v => !isFn(v.ty));
    for (const v of all) if (isFn(v.ty) && !v.param) fail(v.node, 'a function value is a parameter or an argument');
    for (const v of all) if (isFn(v.ty) && defs.get(v.name)?.length) fail(v.node, 'a callback parameter is not assigned');
    const cbBinders = arrowInfo ? arrowInfo.captured.map(v => ` (${q(v.name)} : ${leanType(v.ty)})`).join('') : fnParams.map(sl => ` (${q(sl.v.name)} : ${leanType(sl.v.ty)})`).join('');
    const cbNames = arrowInfo ? arrowInfo.captured.map(v => ` ${q(v.name)}`).join('') : fnParams.map(sl => ` ${q(sl.v.name)}`).join('');
    const hasRecs = all.some(v => v.ty.k === 'recs');
    if (writable.some(v => v.ty.k === 'rec') && hasRecs) fail(f, 'a function writing a record has no arrays of records');
    for (const v of writable) if (v.ty.k === 'recs') fail(v.node, 'arrays of records are not written');
    for (const v of writable) if (v.ty.k === 'rec' && v.param) fail(v.node, 'record parameters are not written');

    // Pure expressions.
    function pure(e: ts.Expression, scs: Scope[]): PE {
      e = strip(e);
      const S = SCS(scs);
      if (ts.isNumericLiteral(e) || (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand) && Number.isInteger(Number(e.operand.text)) && Number(e.operand.text) !== 0 && Number(e.operand.text) <= 2 ** 53)) {
        const v = ts.isNumericLiteral(e) ? Number(e.text) : -Number((e.operand as ts.NumericLiteral).text);
        if (ts.isPrefixUnaryExpression(e)) {
          return { kind: 'int', model: `some (${v} : Int)`, proof: `(pure_int_neg ${S} (${v}) (n := ${numberLit(-v)}) (by decide) (by decide))` };
        }
        if (Number.isInteger(v) && Math.abs(v) <= 2 ** 53) return { kind: 'int', model: `some (${v} : Int)`, proof: `(pure_int ${S} ${v} (n := ${numberLit(v)}) (by decide) (by decide))` };
        return { kind: 'num', model: `some ${numberLit(v)}`, proof: `(pure_num ${S} ${numberLit(v)})` };
      }
      if (ts.isPrefixUnaryExpression(e) && (e.operator === ts.SyntaxKind.MinusToken || e.operator === ts.SyntaxKind.PlusToken)) {
        const v = pure(e.operand, scs);
        numeric(v, e.operand);
        const negative = e.operator === ts.SyntaxKind.MinusToken;
        return { kind: 'num', model: `(${v.model}).map fun a => ${negative ? 'Number.neg ' : ''}(Numeric.toNum a)`, proof: `(pure_nunary ${v.proof} ${negative})` };
      }
      if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) {
        const b = e.kind === ts.SyntaxKind.TrueKeyword;
        return { kind: 'bool', model: `some ${b}`, proof: `(pure_bool ${S} ${b})` };
      }
      if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) {
        return { kind: 'str', model: `some ${jsString(e.text)}`, proof: `(pure_str ${S} ${jsString(e.text)})` };
      }
      if (ts.isIdentifier(e) && captured(e, scs)) {
        const c = captured(e, scs)!;
        if (isObj(c.ty) || isFn(c.ty)) fail(e, 'an object is used as a value');
        return { kind: c.ty.k as Kind, model: `some ${q(c.name)}`, proof: `(pure_outer ${S} (Δ := Δ) (x := ${str(c.name)}) (by decide) (by decide) hcap.${q(c.name + '_var')} hcap.${q(c.name + '_ok')})` };
      }
      if (ts.isIdentifier(e) && e.text === 'Infinity' && !V('Infinity')) {
        return { kind: 'num', model: `some ${numberLit(Infinity)}`, proof: `(pure_infinity ${S} henv.${q('Infinity_env')} (by decide))` };
      }
      if (ts.isIdentifier(e) && e.text === 'NaN' && !V('NaN')) {
        return { kind: 'num', model: `some ${numberLit(NaN)}`, proof: `(pure_nan ${S} henv.${q('NaN_env')} (by decide))` };
      }
      if (ts.isIdentifier(e)) {
        const sl = find(scs, e);
        if (isObj(sl.v.ty)) fail(e, 'an object is used as a value');
        return { kind: sl.v.ty.k as Kind, model: `some s.${q(sl.v.name)}`, proof: `(pure_var ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget})` };
      }
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && arrRef(e.expression, scs)?.field) {
        const r = arrRef(e.expression, scs)!;
        return { kind: 'int', model: `some (len ${r.get})`, proof: `(pure_lengthA ${S} ${arrR(r)})` };
      }
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && pairsField(e.expression)) {
        const fl = pairsField(e.expression)!;
        return { kind: 'int', model: `some (len s.«this».${q(fl.name)})`, proof: `(pure_lengthP (this_${fl.name}_PR (scs := ${scsLit(scs)}) hrecv))` };
      }
      if (thisField(e)) {
        const fl = thisField(e)!;
        if (isObj(fl.ty)) fail(e, 'an object is used as a value');
        return { kind: fl.ty.k as Kind, model: `some s.«this».${q(fl.name)}`, proof: `(this_${fl.name}_P (scs := ${scsLit(scs)}) hrecv)` };
      }
      if (ts.isPropertyAccessExpression(e) && thisField(e.expression)?.ty.k === 'rec') {
        const fl = thisField(e.expression)!;
        const rec = records.get((fl.ty as { name: string }).name)!;
        const k = rec.fields.find(([n]) => n === e.name.text) ?? fail(e.name, `${rec.name} has no field ${e.name.text}`);
        unlinkedOnly(e, 'a field of a record field');
        return { kind: k[1], model: `some s.«this».${q(fl.name)}.${q(k[0])}`, proof: '_' };
      }
      if (ts.isPropertyAccessExpression(e) && e.name.text === 'length') {
        if (ts.isIdentifier(e.expression)) {
          const v = V(e.expression.text);
          if (v && (v.ty.k === 'arr' || v.ty.k === 'recs' || v.ty.k === 'nest')) {
            const sl = find(scs, e.expression);
            return { kind: 'int', model: `some (len s.${q(sl.v.name)})`, proof: `(${v.ty.k === 'arr' ? 'pure_length' : v.ty.k === 'nest' ? 'pure_lengthNest' : 'pure_lengthRecords'} ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget})` };
          }
        }
        const row = nestRow(e.expression, scs);
        if (row) {
          if (row.sl.v.ty.k !== 'nest' || row.sl.v.ty.el.k !== 'arr') fail(e, 'the length of a row of an array of arrays');
          const x = nm();
          return { kind: 'int', model: `(${row.key.model}).bind fun ${x} => len2 s.${q(row.sl.v.name)} ${x}`, proof: `(pure_length2 ${S} (sl := ${slotLit(row.sl)}) ${inScope} rfl ${getter(row.sl.v)} ${hget} ${row.key.proof})` };
        }
        const t = pure(e.expression, scs);
        if (t.kind !== 'str') fail(e, 'length of a string or an array variable');
        return { kind: 'int', model: `(${t.model}).bind slen`, proof: `(pure_slength ${t.proof})` };
      }
      if (ts.isPropertyAccessExpression(e)) {
        const fieldOf = (rname: string) => {
          const fld = records.get(rname)!.fields.find(([n]) => n === e.name.text);
          if (!fld) fail(e.name, `${rname} has no field ${e.name.text}`);
          return fld![1];
        };
        const field = `(fun r => r.${q(e.name.text)}) (by intro r; rfl) (fun _ => trivial)`;
        if (ts.isIdentifier(e.expression)) {
          const sl = find(scs, e.expression);
          if (sl.v.ty.k !== 'rec') fail(e, 'a field of a record variable');
          const k = fieldOf((sl.v.ty as { name: string }).name);
          return { kind: k, model: `some (s.${q(sl.v.name)}).${q(e.name.text)}`, proof: `(pure_field ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${str(e.name.text)} ${field})` };
        }
        const x = strip(e.expression);
        if (ts.isElementAccessExpression(x) && ts.isIdentifier(x.expression)) {
          const sl = find(scs, x.expression);
          if (sl.v.ty.k !== 'recs') fail(e, 'a field of an element of an array of records');
          const k = fieldOf(sl.v.ty.name);
          const key = asInt(pure(x.argumentExpression, scs), x.argumentExpression);
          const y = nm();
          return { kind: k, model: `(${key.model}).bind fun ${y} => (idx s.${q(sl.v.name)} ${y}).map fun r => r.${q(e.name.text)}`, proof: `(pure_elemField ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${key.proof} ${str(e.name.text)} ${field})` };
        }
        fail(e, 'unsupported property access');
      }
      if (ts.isElementAccessExpression(e) && arrRef(e.expression, scs)?.field) {
        const r = arrRef(e.expression, scs)!;
        const k = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm();
        return { kind: `${r.el}U` as Kind, model: `(${k.model}).bind fun ${x} => read ${r.get} ${x}`, proof: `(pure_indexA ${S} ${arrR(r)} ${k.proof})` };
      }
      if (ts.isElementAccessExpression(e) && pairExpr(e.expression, scs)) {
        const pe = pairExprP(e.expression, scs)!;
        const c = strip(e.argumentExpression);
        if (!ts.isNumericLiteral(c) || (c.text !== '0' && c.text !== '1')) fail(e.argumentExpression, 'an element of a pair is read at 0 or 1');
        const k = pure(c, scs);
        return c.text === '0'
          ? { kind: pe.fst, model: `(${pe.model}).map Prod.fst`, proof: `(pure_fst ${pe.proof} ${k.proof})` }
          : { kind: pe.snd, model: `(${pe.model}).map Prod.snd`, proof: `(pure_snd ${pe.proof} ${k.proof})` };
      }
      if (ts.isElementAccessExpression(e) && nestRow(e.expression, scs)) {
        const row = nestRow(e.expression, scs)!;
        const nt = row.sl.v.ty as { el: Ty };
        if (nt.el.k !== 'arr') fail(e, 'an element of a row of an array of arrays of primitives');
        const kj = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm(), y = nm();
        return { kind: `${(nt.el as { el: Prim }).el}U` as Kind, model: `(${row.key.model}).bind fun ${x} => (${kj.model}).bind fun ${y} => read2 s.${q(row.sl.v.name)} ${x} ${y}`, proof: `(pure_index2 ${S} (sl := ${slotLit(row.sl)}) ${inScope} rfl ${getter(row.sl.v)} ${hget} ${row.key.proof} ${kj.proof})` };
      }
      if (ts.isElementAccessExpression(e) && ts.isIdentifier(e.expression) && V(e.expression.text)?.ty.k === 'arr') {
        const sl = find(scs, e.expression);
        const k = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm();
        const el = (sl.v.ty as { el: Prim }).el;
        return { kind: `${el}U` as Kind, model: `(${k.model}).bind fun ${x} => read s.${q(sl.v.name)} ${x}`, proof: `(pure_index ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${k.proof})` };
      }
      if (ts.isElementAccessExpression(e)) {
        const t = pure(e.expression, scs);
        if (t.kind !== 'str') fail(e, 'indexing a string or an array variable');
        const k = asInt(pure(e.argumentExpression, scs), e.argumentExpression);
        const x = nm(), y = nm();
        return { kind: 'str', model: `(${t.model}).bind fun ${x} => (${k.model}).bind fun ${y} => sidx ${x} ${y}`, proof: `(pure_sindex ${t.proof} ${k.proof})` };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ts.isIdentifier(e.expression.expression) &&
          e.expression.expression.text === 'Math') {
        const m = e.expression.name.text;
        const g1: { [m: string]: [string, string] } = { floor: ['JS.Number.floor', 'mathP_floor'], round: ['JS.Number.round', 'mathP_round'], sqrt: ['JS.Number.sqrt', 'mathP_sqrt'] };
        if (m in g1 && e.arguments.length === 1) {
          const a = asNum(pure(e.arguments[0], scs), e.arguments[0]);
          const [g, h] = g1[m];
          const x = nm();
          return { kind: 'num', model: `(${a.model}).bind fun ${x} => some (${g} ${x})`, proof: `(pure_math1 henv.math ${inScope} ${str(m)} (by decide) ${g} ${h} ${a.proof})` };
        }
        if ((m === 'max' || m === 'min') && e.arguments.length === 2) {
          const a = asNum(pure(e.arguments[0], scs), e.arguments[0]), b = asNum(pure(e.arguments[1], scs), e.arguments[1]);
          const x = nm(), y = nm();
          return { kind: 'num', model: `(${a.model}).bind fun ${x} => (${b.model}).bind fun ${y} => some (${m}P ${x} ${y})`, proof: `(pure_math2 henv.math ${inScope} "${m}" (by decide) ${m}P mathP_${m} ${a.proof} ${b.proof})` };
        }
        fail(e, `unsupported Math.${m}`);
      }
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
        const a = pure(e.operand, scs);
        if (a.kind !== 'bool') fail(e, 'negation of a non-Boolean');
        return { kind: 'bool', model: `(${a.model}).map (!·)`, proof: `(pure_not ${a.proof})` };
      }
      if (ts.isConditionalExpression(e)) {
        const c = cond(e.condition, scs);
        if (c.kind !== 'bool' || c.simCond) fail(e.condition, 'the condition of a conditional expression is a Boolean');
        const a = pure(e.whenTrue, scs), b = pure(e.whenFalse, scs);
        const numeric = (x: PE) => x.kind === 'int' || x.kind === 'num' || x.kind === 'numU';
        const k = a.kind === b.kind ? a.kind : numeric(a) && numeric(b) ? 'num' : fail(e, 'the branches of a conditional have one type');
        const ca = k === 'num' && a.kind !== 'num' ? asNum(a, e.whenTrue) : a, cb = k === 'num' && b.kind !== 'num' ? asNum(b, e.whenFalse) : b;
        const x = nm();
        return { kind: k, model: `(${c.model}).bind fun ${x} => if ${x} then ${ca.model} else ${cb.model}`, proof: `(pure_cond ${c.proof} ${ca.proof} ${cb.proof})` };
      }
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.getText(source);
        if (op === '&&' || op === '||') {
          const a = pure(e.left, scs), b = pure(e.right, scs);
          if (a.kind !== 'bool' || b.kind !== 'bool') fail(e, `${op} of non-Booleans`);
          const x = nm();
          return op === '&&'
            ? { kind: 'bool', model: `(${a.model}).bind fun ${x} => if ${x} then ${b.model} else some false`, proof: `(pure_and ${a.proof} ${b.proof})` }
            : { kind: 'bool', model: `(${a.model}).bind fun ${x} => if ${x} then some true else ${b.model}`, proof: `(pure_or ${a.proof} ${b.proof})` };
        }
        if (op === '>>' || op === '>>>') {
          if (!ts.isNumericLiteral(e.right) || e.right.text !== '1') fail(e, 'only shifts by 1 are supported');
          const a = asInt(pure(e.left, scs), e.left);
          const g = op === '>>>' ? 'iushr1' : 'isar1';
          return { kind: 'int', model: `(${a.model}).bind ${g}`, proof: `(pure_${g} ${a.proof} (n := ${numberLit(1)}) (by decide))` };
        }
        return binaryOf(e, op, pure(e.left, scs), pure(e.right, scs));
      }
      return fail(e, `unsupported expression ${ts.SyntaxKind[e.kind]}`);
    }
    /** A binary operator on the values of its operands. */
    function binaryOf(e: ts.BinaryExpression, op: string, a: PE, b: PE): PE {
      const x = nm(), y = nm();
      const both = (r: string, l = a, m = b) => `(${l.model}).bind fun ${x} => (${m.model}).bind fun ${y} => ${r}`;
      if (a.kind === 'str' || b.kind === 'str') {
        if (a.kind !== 'str' || b.kind !== 'str') fail(e, `${op} of a string and a non-string`);
        if (op === '+') return { kind: 'str', model: `(${a.model}).bind fun ${x} => (${b.model}).map fun ${y} => ${x} ++ ${y}`, proof: `(pure_sconcat ${a.proof} ${b.proof})`, bq: `binQ_sconcat` };
        if (op === '===' || op === '!==') return { kind: 'bool', model: both(`some (decide (${x} = ${y}) != ${op === '!=='})`), proof: `(pure_seq ${a.proof} ${b.proof} ${op === '!=='})`, bq: `(binQ_seq ${op === '!=='})` };
        fail(e, `unsupported string operator ${op}`);
      }
      if (['+', '-', '*'].includes(op) && a.kind === 'int' && b.kind === 'int') {
        const g = { '+': 'iadd', '-': 'isub', '*': 'imul' }[op]!;
        return { kind: 'int', model: both(`${g} ${x} ${y}`), proof: `(pure_${g} ${a.proof} ${b.proof})`, bq: `binQ_${g}` };
      }
      if (['+', '-', '*', '/'].includes(op)) {
        numeric(a, e.left); numeric(b, e.right);
        const g = { '+': 'Number.add', '-': 'Number.sub', '*': 'Number.mul', '/': 'Number.div' }[op]!;
        const h = { '+': 'binaryQ_add', '-': 'binaryQ_sub', '*': 'binaryQ_mul', '/': 'binaryQ_div' }[op]!;
        const tag = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' }[op]!;
        return { kind: 'num', model: both(`some (${g} (Numeric.toNum ${x}) (Numeric.toNum ${y}))`), proof: `(pure_narith ${a.proof} ${b.proof} .${tag} ${g} ${h} (by simp))` };
      }
      const cmp: { [op: string]: [string, string, string, string] } = {
        '<': ['lt', 'decide (X < Y)', 'binaryQ_lt_int', 'lt'], '>': ['gt', 'decide (Y < X)', 'binaryQ_gt_int', 'gt'],
        '<=': ['le', 'decide (X ≤ Y)', 'binaryQ_le_int', 'le'], '>=': ['ge', 'decide (Y ≤ X)', 'binaryQ_ge_int', 'ge'],
        '===': ['strictEq', 'decide (X = Y)', 'binaryQ_eq_int', ''], '!==': ['strictNe', 'decide (X ≠ Y)', 'binaryQ_ne_int', ''],
        '==': ['looseEq', 'decide (X = Y)', 'binaryQ_looseEq_int', ''], '!=': ['looseNe', 'decide (X ≠ Y)', 'binaryQ_looseNe_int', ''],
      };
      if (op in cmp) {
        const [tag, r, h, nop] = cmp[op];
        if (a.kind === 'int' && b.kind === 'int') {
          const rr = r.replace('X', 'a').replace('Y', 'b');
          return { kind: 'bool', model: both(`some (${r.replace('X', x).replace('Y', y)})`), proof: `(pure_icmp ${a.proof} ${b.proof} .${tag} (fun a b => ${rr}) ${h} (by simp))`, bq: `(binQ_icmp .${tag} (fun a b => ${rr}) ${h})` };
        }
        if (a.kind === 'bool' && b.kind === 'bool' && (op === '===' || op === '!==')) fail(e, 'comparison of Booleans');
        if (nop) {
          numeric(a, e.left); numeric(b, e.right);
          const lhs = a.kind === 'int' ? toNum(a) : a, rhs = b.kind === 'int' ? toNum(b) : b;
          const nc = (p: PE) => p.kind === 'int' ? 'numConv_ofInt' : 'numConv_num';
          return { kind: 'bool', model: both(`some (${nop} (Numeric.toNum ${x}) (Numeric.toNum ${y}))`, lhs, rhs), proof: `(pure_ncmp ${lhs.proof} ${rhs.proof} .${tag} ${nop} binaryQ_${nop} (by simp))`, bq: `(binQ_ncmp ${nc(a)} ${nc(b)} .${tag} ${nop} binaryQ_${nop})` };
        }
        const neg = op === '!==';
        if (op === '===' || op === '!==') {
          const lhs = a.kind === 'int' ? toNum(a) : a, rhs = b.kind === 'int' ? toNum(b) : b;
          if (lhs.kind === 'num' && rhs.kind === 'num') return { kind: 'bool', model: both(`some (eq ${x} ${y} != ${neg})`, lhs, rhs), proof: `(pure_neq ${lhs.proof} ${rhs.proof} ${neg})` };
          if (lhs.kind === 'numU' && rhs.kind === 'num') return { kind: 'bool', model: both(`some (eqU ${x} ${y} != ${neg})`, lhs, rhs), proof: `(pure_ueq ${lhs.proof} ${rhs.proof} ${neg})` };
        }
        if (op === '==' || op === '!=') {
          const rhs = b.kind === 'int' ? toNum(b) : b;
          if (a.kind === 'numU' && rhs.kind === 'num') return { kind: 'bool', model: both(`some (eqU ${x} ${y} != ${op === '!='})`, a, rhs), proof: `(pure_looseU ${a.proof} ${rhs.proof} ${op === '!='})` };
        }
        fail(e, `unsupported operand kinds ${a.kind} and ${b.kind} of ${op}`);
      }
      return fail(e, `unsupported operator ${op}`);
    }
    /** A condition: without effects, or with calls of functions and methods that write nothing,
    whose model is a value of the state. */
    function condOf(e: ts.Expression, scs: Scope[]): PE {
      if (!hasEffects(e)) return cond(e, scs);
      if (callsCallbacks(e, scs)) return condC(e, scs);
      const u = strip(e);
      if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
        const a = condOf(u.operand, scs);
        return { kind: 'bool', model: `(${a.model}).map (!·)`, proof: `(cond_not ${asCond(a).proof})`, simCond: true };
      }
      if (!readOnly(e)) fail(e, 'a condition calls only functions and methods that write nothing');
      const v = effV(e, scs, true);
      if (v.kind === 'bool') return { kind: 'bool', model: `(${v.model}).map Prod.fst`, proof: `(cond_readOnly ${v.proof})`, simCond: true };
      if (v.kind === 'numU') return { kind: 'bool', model: `(${v.model}).map fun p => truthyU p.1`, proof: `(cond_readOnlyU ${v.proof})`, simCond: true };
      return fail(e, 'a condition must be a Boolean');
    }
    /** Whether an expression calls a callback or a method of an array variable. */
    function callsCallbacks(e: ts.Node, scs: Scope[]): boolean {
      if (isCbCall(e)) return true;
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ['some', 'every', 'find', 'findIndex', 'includes', 'indexOf', 'reduce'].includes(e.expression.name.text) &&
        arrRecv(e.expression.expression, scs)) return true;
      return !!ts.forEachChild(e, m => callsCallbacks(m, scs) || undefined);
    }
    /** A condition that calls callbacks or the methods of arrays: a `SimC` judgment whose shallow
    condition is a value of the state. */
    function condC(e: ts.Expression, scs: Scope[]): PE {
      e = strip(e);
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
        const a = hasEffects(e.operand) ? condC(e.operand, scs) : asCond(cond(e.operand, scs));
        return { kind: 'bool', model: `(${a.model}).map (!·)`, proof: `(cond_not ${a.proof})`, simCond: true };
      }
      const v = effV(e, scs, false);
      if (v.kind !== 'bool' || v.value === undefined) fail(e, 'a condition is a Boolean');
      return { kind: 'bool', model: v.value!, proof: `(cond_eff ${v.proof})`, simCond: true };
    }
    /** A condition as a `SimC` judgment. */
    function asCond(c: PE): PE {
      return c.simCond ? c : { ...c, proof: `(cond_pure ${c.proof})`, simCond: true };
    }
    /** The callback a name denotes in the scopes: a callback parameter, with its type and the proof of its `CbName` judgment. */
    function cbName(x: ts.Identifier, scs: Scope[]): { ty: Extract<Ty, { k: 'fn' }>; model: string; proof: string } | undefined {
      const c = captured(x, scs);
      if (c && isFn(c.ty)) return { ty: c.ty as Extract<Ty, { k: 'fn' }>, model: q(c.name), proof: `(cbName_outer ${SCS(scs)} (Δ := Δ) (x := ${str(c.name)}) (by decide) (by decide) hcap.${q(c.name)}.choose_spec.1 (by rw [howned]; exact hcap.${q(c.name)}.choose_spec.2))` };
      const v = V(x.text);
      if (!v || !isFn(v.ty)) return undefined;
      const sl = find(scs, x);
      return { ty: v.ty as Extract<Ty, { k: 'fn' }>, model: q(v.name), proof: `(cbName_var ${SCS(scs)} (Δ := Δ) (sl := ${slotLit(sl)}) ${inScope} rfl (fun _ => rfl) ${q('hpin_' + v.name)} ${q('hcb_' + v.name)})` };
    }
    /** The arguments of a callback call: the model of their tuple and the proof of its `SimArgs` judgment. */
    function cbArgs(args: readonly ts.Expression[], ps: Ty[], scs: Scope[]): { model: string; proof: string } {
      const one = (a: ts.Expression, t: Ty): { model: string; proof: string; arr: boolean } => {
        if (t.k === 'arr') {
          const r = arrRecv(a, scs) ?? fail(a, 'an array argument of a callback is an array variable');
          if (r.el !== t.el) fail(a, 'the array argument has the element type of the callback parameter');
          return { model: r.model, proof: r.proof, arr: true };
        }
        if (!pureSyntaxTs(a)) fail(a, 'an argument of a callback is a variable, a literal or an element of an array variable');
        const v = t.k === 'num' ? asNum(pure(a, scs), a) : pure(a, scs);
        if (v.kind !== t.k) fail(a, `the argument is not a ${t.k}`);
        return { model: v.model, proof: v.proof, arr: false };
      };
      if (args.length !== ps.length) fail(args[0] ?? strip(args as unknown as ts.Expression), `the callback takes ${ps.length} arguments`);
      const parts = args.map((a, i) => one(a, ps[i]));
      const last = parts[parts.length - 1];
      let acc = { model: last.model, proof: last.arr ? `(simArgs_arr ${last.proof})` : `(simArgs_one ${last.proof} rfl)` };
      for (let i = parts.length - 2; i >= 0; i--) {
        const x = nm();
        acc = { model: `(${parts[i].model}).bind fun ${x} => (${acc.model}).map (${x}, ·)`, proof: `(simArgs_cons ${parts[i].proof} rfl ${acc.proof})` };
      }
      return acc;
    }
    /** A call of a callback with arguments without effects: a `SimE` judgment that keeps the state. */
    function cbCall(e: ts.CallExpression, scs: Scope[]): PE {
      const c = cbName(e.expression as ts.Identifier, scs)!;
      const a = cbArgs(e.arguments, c.ty.params, scs);
      const x = nm();
      const value = `(${a.model}).map fun ${x} => ${c.model} ${x}`;
      return { kind: c.ty.res as Kind, model: `(${value}).map fun b => (b, s)`, value, proof: `(simE_callback ${c.proof} ${a.proof})` };
    }
    /** Whether an expression is a call of a callback parameter. */
    function isCbCall(e: ts.Node): e is ts.CallExpression {
      if (!ts.isCallExpression(e) || !ts.isIdentifier(e.expression)) return false;
      const x = e.expression.text;
      return (!!V(x) && isFn(V(x)!.ty)) || !!arrowInfo?.captured.some(v => v.name === x && isFn(v.ty));
    }
    /** An array without effects that a method or a callback reads: an array variable, or one an
    arrow function captures; its element type, model and the proof of its `SimArr` judgment. */
    function arrRecv(e: ts.Expression, scs: Scope[]): { el: Prim; model: string; proof: string } | undefined {
      e = strip(e);
      if (!ts.isIdentifier(e)) return undefined;
      const c = captured(e, scs);
      if (c) return c.ty.k === 'arr' ? { el: c.ty.el, model: `some ${q(c.name)}`, proof: `(simArr_outer ${SCS(scs)} (Δ := Δ) (x := ${str(c.name)}) (by decide) (by decide) hcap.${q(c.name)}.choose_spec.1 (by rw [howned]; simp) hcap.${q(c.name)}.choose_spec.2)` } : undefined;
      const v = V(e.text);
      if (!v || v.ty.k !== 'arr') return undefined;
      const sl = find(scs, e);
      return { el: v.ty.el, model: `some s.${q(v.name)}`, proof: `(simArr_var ${SCS(scs)} (Δ := Δ) (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget})` };
    }
    /** A callback argument of an array method, as the method calls it with the element and the
    index: the model of the callback of the state and the proof of its `SimElemCb` judgment. */
    function elemCb(cbE: ts.Expression, scs: Scope[], el: Prim, res: Prim): { fc: string; proof: string } {
      cbE = strip(cbE);
      const shape = (n: number, model: string, proof: string) => n === 1
        ? { fc: `(fun x _ => ${model} x)`, proof: `(SimCb.elem1 ${proof})` }
        : { fc: `(fun x k => ${model} (x, JS.Number.ofNat k))`, proof: `(SimCb.elem2 ${proof})` };
      if (ts.isArrowFunction(cbE)) {
        const n = cbE.parameters.length;
        if (n < 1 || n > 2) fail(cbE, 'the callback of an array method takes the element and the index');
        const a = arrowCb(cbE, scs, n === 1 ? [{ k: el }] : [{ k: el }, { k: 'num' }], res);
        return shape(n, a.model, a.proof);
      }
      if (ts.isIdentifier(cbE)) {
        const c = cbName(cbE, scs);
        if (c) {
          const n = c.ty.params.length;
          if (n > 2 || c.ty.params[0].k !== el || (n === 2 && c.ty.params[1].k !== 'num') || c.ty.res !== res) fail(cbE, 'the callback takes the element and the index');
          return shape(n, c.model, `(CbName.simCb ${c.proof})`);
        }
      }
      return fail(cbE, 'the callback of an array method is an arrow function or a callback parameter');
    }
    /** A call of a method of an array with a scalar result, which keeps the state: `some`,
    `every`, `find`, `findIndex`, `includes`, `indexOf` and `reduce` with an initial value. */
    function arrayMethod(e: ts.Expression, scs: Scope[]): PE | undefined {
      if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined;
      const m = e.expression.name.text;
      if (!['some', 'every', 'find', 'findIndex', 'includes', 'indexOf', 'reduce'].includes(m)) return undefined;
      const r = arrRecv(e.expression.expression, scs);
      if (!r) return undefined;
      const x = nm();
      if (m === 'includes' || m === 'indexOf') {
        const a = e.arguments[0];
        if (e.arguments.length !== 1 || !pureSyntaxTs(a)) fail(e, `${m} takes a variable or a literal`);
        const v = r.el === 'num' ? asNum(pure(a, scs), a) : pure(a, scs);
        if (v.kind !== r.el) fail(a, `the element type is ${r.el}`);
        const y = nm();
        const value = `(${r.model}).bind fun ${x} => (${v.model}).map fun ${y} => ${m === 'includes' ? 'includesA' : 'indexOfA'} ${x} ${y}`;
        return { kind: m === 'includes' ? 'bool' : 'int', model: `(${value}).map fun b => (b, s)`, value, proof: `(simE_arr${m === 'includes' ? 'Includes' : 'IndexOf'} ${r.proof} ${v.proof} rfl)` };
      }
      if (m === 'reduce') {
        if (e.arguments.length !== 2) fail(e, 'reduce takes a callback and an initial value');
        const cbE = strip(e.arguments[0]);
        const init = e.arguments[1];
        const iv = asNum(pure(init, scs), init);
        if (!ts.isArrowFunction(cbE) || cbE.parameters.length !== 2) fail(cbE, 'the callback of reduce is an arrow function of the accumulator and the element');
        if (r.el !== 'num') fail(e, 'reduce of an array of numbers');
        const a = arrowCb(cbE as ts.ArrowFunction, scs, [{ k: 'num' }, { k: r.el }], 'num');
        const y = nm();
        const value = `(${r.model}).bind fun ${x} => (${iv.model}).map fun ${y} => reduceI ${x} (fun acc x _ => ${a.model} (acc, x)) ${y}`;
        return { kind: 'num', model: `(${value}).map fun b => (b, s)`, value, proof: `(simE_arrReduce ${r.proof} (SimCb.reduce2 ${a.proof}) ${iv.proof})` };
      }
      const cb = elemCb(e.arguments[0], scs, r.el, 'bool');
      if (e.arguments.length !== 1) fail(e, `${m} takes a callback`);
      const fnm = { some: 'someI', every: 'everyI', find: 'findI', findIndex: 'findIndexI' }[m]!;
      const value = `(${r.model}).map fun ${x} => ${fnm} ${x} ${cb.fc}`;
      const kind = (m === 'find' ? `${r.el}U` : m === 'findIndex' ? 'int' : 'bool') as Kind;
      return { kind, model: `(${value}).map fun b => (b, s)`, value, proof: `(simE_arr${m[0].toUpperCase() + m.slice(1)} ${r.proof} ${cb.proof})` };
    }
    /** An arrow function passed as a callback: its closure implements its model, the arrow's
    function of the variables it captures, from the state where it is created. The arrow is
    verified once, as its own unit: the model of the callback of the state and the proof of its
    `SimCb` judgment. */
    function arrowCb(a: ts.ArrowFunction, scs: Scope[], pts: Ty[], res: Prim): { model: string; proof: string } {
      if (arrowInfo) fail(a, 'arrow functions are not nested');
      if (a.parameters.length !== pts.length) fail(a, `the callback takes ${pts.length} parameters`);
      a.parameters.forEach((p, i) => {
        if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) fail(p, 'arrow parameters are identifiers');
        const t = checkedType(tr.checker.getTypeAtLocation(p.name), p);
        if (!tyEq(t, pts[i])) fail(p, `the parameter is a ${pts[i].k}`);
      });
      if (!ts.isExpression(a.body)) fail(a, 'an arrow function passed as a callback returns an expression');
      let info = arrows.get(a);
      if (!info) {
        const cap: Var[] = [];
        const own = new Set(a.parameters.map(p => (p.name as ts.Identifier).text));
        const ids = (n: ts.Node) => {
          if (n !== a && (ts.isArrowFunction(n) || ts.isFunctionExpression(n))) fail(n, 'arrow functions are not nested');
          if (ts.isIdentifier(n) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) && !own.has(n.text) && n.text !== 'undefined') {
            if (fnNames.has(n.text)) fail(n, 'an arrow function passed as a callback calls no module function');
            const v = V(n.text) ?? fail(n, `unknown variable ${n.text}`);
            if (v.ty.k === 'rec' || v.ty.k === 'recs' || v.ty.k === 'cls') fail(n, 'an arrow function captures numbers, Booleans, strings, arrays of these and callbacks');
            if (!cap.includes(v)) cap.push(v);
          }
          ts.forEachChild(n, ids);
        };
        ids(a.body);
        const k = [...arrows.values()].filter(x => x.owner === name).length + 1;
        const an = `${name}.arrow_${k}`;
        info = { owner: name, captured: cap };
        arrows.set(a, info);
        unitNames.set(a, an);
        const ps: Var[] = a.parameters.map((p, i) => ({ name: (p.name as ts.Identifier).text, ty: pts[i], param: true, node: p }));
        infos.set(an, { name: an, params: ps, writes: ps.map(() => false), result: { ty: { k: res }, nullable: false, throws: false }, scc: [], outType: '', random: false, emit: () => '' });
        info.cmds = fn(a, [], false).decls;
      }
      const an = ref(nameOf(a));
      const capArgs = info.captured.map(v => isFn(v.ty) ? q(v.name) : `s.${q(v.name)}`).join(' ');
      const facts = info.captured.map(v => {
        const sl = findName(scs, v.name);
        if (isFn(v.ty)) return `(cbName_var ${SCS(scs)} (Δ := Δ) (sl := ${slotLit(sl)}) ${inScope} rfl (fun _ => rfl) ${q('hpin_' + v.name)} ${q('hcb_' + v.name)} L E es s st hr)`;
        if (v.ty.k === 'arr') return `⟨L ${varLit(v)}, hr.read_obj (sl := ${slotLit(sl)}) ${inScope} rfl rfl rfl, hr.holds ⟨${slotLit(sl)}, ${inScope}, rfl, rfl⟩ rfl rfl⟩`;
        return `hr.read (sl := ${slotLit(sl)}) ${inScope} rfl, (hr.oks _ ⟨${slotLit(sl)}, ${inScope}, rfl, rfl⟩)`;
      });
      return {
        model: `(${an}${capArgs ? ' ' + capArgs : ''})`,
        proof: `(simCb_arrow ${SCS(scs)} (Δ := Δ) (P := fun (s : State) st E => ${an}.Captured ${capArgs} st E) (fun L E es s st (hr : RepL Δ L (E :: es) ${scsLit(scs)} s st) => (⟨${facts.join(', ')}⟩ : ${an}.Captured ${capArgs} st E)) (fun s st st' E hE h hx => h.extend hE hx) (fun s => ${an}.callback ${capArgs}))`,
      };
    }
    /** Whether the effects of an expression write nothing: its calls write no arguments and no receiver. */
    function readOnly(e: ts.Node): boolean {
      let r = true;
      const w = (m: ts.Node) => {
        const uc = ts.isExpression(m) ? unitCall(m) : undefined;
        if (uc && infos.get(uc.g)!.writes.some(x => x)) r = false;
        if (ts.isCallExpression(m) && ts.isPropertyAccessExpression(m.expression) && ['pop', 'shift', 'push'].includes(m.expression.name.text)) r = false;
        if (ts.isBinaryExpression(m) && isAssign(m.operatorToken.kind)) r = false;
        if ((ts.isPrefixUnaryExpression(m) || ts.isPostfixUnaryExpression(m)) && (m.operator === ts.SyntaxKind.PlusPlusToken || m.operator === ts.SyntaxKind.MinusMinusToken)) r = false;
        ts.forEachChild(m, w);
      };
      w(e);
      return r;
    }
    /** A condition without effects: a Boolean, or the truthiness of a number, `undefined` included. */
    function cond(e: ts.Expression, scs: Scope[]): PE {
      e = strip(e);
      const boolTyped = (x: ts.Expression) => !!(tr.checker.getTypeAtLocation(x).flags & ts.TypeFlags.BooleanLike);
      // A Boolean expression's judgment is `SimPure`; tests of truthiness are `SimC` judgments.
      const asC = (p: PE) => p.simCond ? p.proof : `(cond_pure ${p.proof})`;
      if (ts.isBinaryExpression(e) && ['&&', '||'].includes(e.operatorToken.getText(source)) && !(boolTyped(e.left) && boolTyped(e.right))) {
        const a = cond(e.left, scs), b = cond(e.right, scs);
        const x = nm();
        return e.operatorToken.getText(source) === '&&'
          ? { kind: 'bool', model: `(${a.model}).bind fun ${x} => if ${x} then ${b.model} else some false`, proof: `(cond_and ${asC(a)} ${asC(b)})`, simCond: true }
          : { kind: 'bool', model: `(${a.model}).bind fun ${x} => if ${x} then some true else ${b.model}`, proof: `(cond_or ${asC(a)} ${asC(b)})`, simCond: true };
      }
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && !boolTyped(e.operand)) {
        const a = cond(e.operand, scs);
        return { kind: 'bool', model: `(${a.model}).map (!·)`, proof: `(cond_not ${asC(a)})`, simCond: true };
      }
      const p = pure(e, scs);
      if (p.kind === 'bool') return p;
      if (p.kind === 'numU') return { kind: 'bool', model: `(${p.model}).map truthyU`, proof: `(cond_truthyU ${p.proof})`, simCond: true };
      if (p.kind === 'num' || p.kind === 'int') { const n = p.kind === 'int' ? toNum(p) : p; return { kind: 'bool', model: `(${n.model}).map truthyN`, proof: `(cond_truthyN ${n.proof})`, simCond: true }; }
      return fail(e, 'a condition must be a Boolean or a number');
    }
    function asInt(p: PE, n: ts.Node): PE {
      if (p.kind === 'num') return { kind: 'int', model: `(${p.model}).bind toIntP`, proof: `(pure_ofNum ${p.proof})` };
      if (p.kind !== 'int') fail(n, 'expected an integer');
      return p;
    }
    /** A value as a Number, for arithmetic and `Math`. */
    function asNum(p: PE, n: ts.Node): PE {
      if (p.kind === 'int') return toNum(p);
      if (p.kind === 'numU') return { kind: 'num', model: `(${p.model}).bind id`, proof: `(pure_defined ${p.proof})` };
      if (p.kind !== 'num') fail(n, 'expected a number');
      return p;
    }
    function numeric(p: PE, n: ts.Node) {
      if (!['int', 'num', 'numU'].includes(p.kind)) fail(n, 'expected a number');
    }
    function toNum(p: PE): PE {
      return { kind: 'num', model: `(${p.model}).map JS.Number.ofInt`, proof: `(pure_toNum ${p.proof})` };
    }
    /** A value of `number | null`. */
    function nullable(e: ts.Expression, scs: Scope[]): PE {
      e = strip(e);
      if (e.kind === ts.SyntaxKind.NullKeyword) return { kind: 'int', model: 'some none', proof: `(${result.ty.k === 'num' ? 'pure_nullN' : 'pure_null'} ${SCS(scs)})` };
      if (ts.isConditionalExpression(e)) {
        const c = cond(e.condition, scs);
        if (c.kind !== 'bool' || c.simCond) fail(e.condition, 'the condition of a conditional expression is a Boolean');
        const a = nullable(e.whenTrue, scs), b = nullable(e.whenFalse, scs);
        const x = nm();
        return { kind: 'int', model: `(${c.model}).bind fun ${x} => if ${x} then ${a.model} else ${b.model}`, proof: `(pure_cond ${c.proof} ${a.proof} ${b.proof})` };
      }
      if (result.ty.k !== 'int' && result.ty.k !== 'num') fail(e, 'a nullable result is a number or null');
      const v = stored(e, scs, result.ty as Ty);
      return { kind: 'int', model: `(${v.model}).map some`, proof: `(${result.ty.k === 'num' ? 'pure_someN' : 'pure_some'} ${v.proof})` };
    }
    /** An expression stored in a scalar variable of type `t`. */
    function stored(e: ts.Expression, scs: Scope[], t: Ty): PE {
      const p = pure(e, scs);
      const k = t.k;
      if (p.kind === k) return p;
      if (p.kind === `${k}U`) return { kind: k as Kind, model: `(${p.model}).bind id`, proof: `(pure_defined ${p.proof})` };
      if (k === 'num' && p.kind === 'int') return toNum(p);
      if (k === 'int' && p.kind === 'num') return { kind: 'int', model: `(${p.model}).bind toIntP`, proof: `(pure_ofNum ${p.proof})` };
      if (k === 'int' && p.kind === 'numU') return { kind: 'int', model: `((${p.model}).bind id).bind toIntP`, proof: `(pure_ofNum (pure_defined ${p.proof}))` };
      return fail(e, `a ${p.kind} value is stored in a ${k} variable`);
    }

    /** Object-valued expressions. */
    function obj(e: ts.Expression, scs: Scope[], want: Ty): OE {
      e = strip(e);
      const S = SCS(scs);
      const filled = fillOf(e);
      if (want.k === 'arr' && filled && !filled.map) {
        const n = asInt(pure(filled.length, scs), filled.length), v = stored(filled.value, scs, { k: want.el });
        const x = nm(), y = nm();
        return { ty: want, model: `(${n.model}).bind fun ${x} => (${v.model}).bind fun ${y} => fillA ${x} ${y}`, proof: `(simObj_fill ${S} henv.${q('Array_env')} (by decide) ${filled.isNew} ${n.proof} ${v.proof})`, weak: false };
      }
      if (want.k === 'tuple' && ts.isArrayLiteralExpression(e)) {
        if (e.elements.length !== 2 || e.elements.some(x => ts.isSpreadElement(x) || ts.isOmittedExpression(x))) fail(e, 'a pair literal has two elements');
        const a = stored(e.elements[0], scs, { k: want.fst }), b = stored(e.elements[1], scs, { k: want.snd });
        const x = nm(), y = nm();
        return { ty: want, model: `(${a.model}).bind fun ${x} => (${b.model}).map fun ${y} => (${x}, ${y})`, proof: `(simObj_pair ${a.proof} ${b.proof})`, weak: false };
      }
      if (want.k === 'tuple' && pairExpr(e, scs)) {
        const pe = pairExpr(e, scs)!;
        if (pe.fst !== want.fst || pe.snd !== want.snd) fail(e, 'a pair of other element types');
        unlinkedOnly(e, 'a pair value');
        return { ty: want, model: pe.model, proof: '_', weak: false };
      }
      if (want.k === 'arr' && ts.isArrayLiteralExpression(e)) {
        const el = want.el;
        const elems = e.elements.map(x => {
          if (ts.isSpreadElement(x)) {
            const y = strip(x.expression);
            if (ts.isIdentifier(y) && V(y.text)) {
              const sl = find(scs, y);
              if (!tyEq(sl.v.ty, want)) fail(x, 'a spread array has the element type of the literal');
              return { model: (r: string) => `(${r}).map fun r => s.${q(sl.v.name)} ++ r`, proof: (r: string) => `(elems_spreadVar ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${r})` };
            }
            const o = obj(y, scs, want);
            const t = nm();
            return { model: (r: string) => `(${o.model}).bind fun ${t} => (${r}).map fun r => ${t} ++ r`, proof: (r: string) => `(elems_spreadObj ${o.proof} ${r})` };
          }
          const v = stored(x, scs, { k: el });
          const t = nm();
          return { model: (r: string) => `(${v.model}).bind fun ${t} => (${r}).map fun r => #[${t}] ++ r`, proof: (r: string) => `(elems_expr ${v.proof} ${r})` };
        });
        const model = elems.reduceRight((acc, p) => p.model(acc), 'some #[]');
        const proof = elems.reduceRight((acc, p) => p.proof(acc), `(elems_nil ${S})`);
        return { ty: want, model: `(${model}).bind arrayOf`, proof: `(simObj_array ${proof})`, weak: false };
      }
      if (want.k === 'nest' && want.el.k === 'tuple' && ts.isArrayLiteralExpression(e) && !e.elements.length) {
        unlinkedOnly(e, 'an empty array of pairs');
        return { ty: want, model: 'some #[]', proof: '_', weak: false };
      }
      if (want.k === 'recs' && ts.isArrayLiteralExpression(e)) {
        const elems = e.elements.map(x => {
          const y = strip(x as ts.Expression);
          if (!ts.isIdentifier(y)) fail(x, 'an array of records lists record variables');
          const sl = find(scs, y);
          if (sl.v.ty.k !== 'rec' || sl.v.ty.name !== want.name) fail(x, `expected a ${want.name}`);
          if (written.has(sl.v.name)) fail(x, 'a record the function writes is not put in an array');
          return sl;
        });
        const model = elems.reduceRight((acc, sl) => `(${acc}).map fun r => #[s.${q(sl.v.name)}] ++ r`, 'some #[]');
        const proof = elems.reduceRight((acc, sl) => `(refs_var ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${acc})`, `(refs_nil ${S})`);
        return { ty: want, model: `(${model}).bind arrayOf`, proof: `(simObj_records ${proof})`, weak: false };
      }
      if (want.k === 'rec' && ts.isObjectLiteralExpression(e)) {
        const rec = records.get(want.name)!;
        const props = e.properties.map(p => ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) ? p : fail(p, 'a record literal has fixed keys and values'));
        if (props.length !== rec.fields.length || props.some((p, i) => (p.name as ts.Identifier).text !== rec.fields[i][0])) fail(e, `a ${want.name} literal lists the fields ${rec.fields.map(f => f[0]).join(', ')} in order`);
        const vals = props.map((p, i) => stored(p.initializer, scs, { k: rec.fields[i][1] }));
        const xs = vals.map(() => nm());
        const model = vals.reduceRight((acc, v, i) => `(${v.model}).bind fun ${xs[i]} => ${acc}`, `some (⟨${xs.join(', ')}⟩ : ${q(want.name)})`);
        const F = vals.reduceRight((acc, v) => `(vals_cons ${v.proof} ${acc})`, `(vals_nil ${S})`);
        const keys = `[${rec.fields.map(f => jsString(f[0])).join(', ')}]`;
        const hf = `(by intro s a h; ${vals.map((_, i) => `obtain ⟨${xs[i]}, h${xs[i]}, h⟩ := Option.bind_eq_some_iff.1 h`).join('; ')}; cases h; exact ⟨[${xs.map(x => `Enc.enc ${x}`).join(', ')}], by rw [${xs.map(x => `h${x}`).join(', ')}]; rfl, rfl⟩)`;
        return { ty: want, model, proof: `(simObj_record ${keys} ${F} ${hf} rfl (by decide) (by decide) (by simp))`, weak: false };
      }
      if (ts.isConditionalExpression(e)) {
        const c = cond(e.condition, scs);
        if (c.kind !== 'bool' || c.simCond) fail(e.condition, 'the condition of a conditional expression is a Boolean');
        let a = obj(e.whenTrue, scs, want), b = obj(e.whenFalse, scs, want);
        const weak = a.weak || b.weak;
        const w = (o: OE) => weak && !o.weak ? `(SimObj.weaken ${o.proof})` : o.proof;
        const x = nm();
        return { ty: want, model: `(${c.model}).bind fun ${x} => if ${x} then ${a.model} else ${b.model}`, proof: `(simObj_cond (weak := ${weak}) ${c.proof} ${w(a)} ${w(b)})`, weak };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'slice' && ts.isIdentifier(e.expression.expression) && (want.k === 'arr')) {
        const sl = find(scs, e.expression.expression);
        if (!tyEq(sl.v.ty, want)) fail(e, 'slice of an array variable');
        if (e.arguments.length < 1 || e.arguments.length > 2) fail(e, 'slice takes one or two arguments');
        for (const a of e.arguments) if (!pureSyntaxTs(a)) fail(a, 'a slice argument is a variable or a literal');
        const i = asInt(pure(e.arguments[0], scs), e.arguments[0]);
        const xi = nm(), xj = nm();
        if (e.arguments.length === 1) {
          return {
            ty: want,
            model: `(${i.model}).bind fun ${xi} => (some none).bind fun ${xj} => sliceA s.${q(sl.v.name)} ${xi} ${xj}`,
            proof: `(simObj_slice ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${i.proof} rfl (je := none) (fj := fun _ => some none) (fun L E es s st b hr h => by cases h; exact ⟨[], rfl, by simp⟩) (by intro s b h; cases h; simp))`,
            weak: false,
          };
        }
        const j = asInt(pure(e.arguments[1], scs), e.arguments[1]);
        return {
          ty: want,
          model: `(${i.model}).bind fun ${xi} => ((${j.model}).map some).bind fun ${xj} => sliceA s.${q(sl.v.name)} ${xi} ${xj}`,
          proof: `(simObj_slice ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} ${i.proof} rfl (je := some ${deep(e.arguments[1])}) (fj := fun s => (${j.model}).map some) (fun L E es s st b hr h => by obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h; have hj := ${j.proof} L E es s st k hr hk; exact ⟨[.number (.ofInt k)], evalPureArgs_one rfl hj.1, fun k' h' => by cases h'; exact ⟨rfl, hj.2⟩⟩) (by intro s b h; obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp))`,
          weak: false,
        };
      }
      if (want.k === 'arr' && ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ['filter', 'map'].includes(e.expression.name.text) && arrRecv(e.expression.expression, scs)) {
        const m = e.expression.name.text;
        const r = arrRecv(e.expression.expression, scs)!;
        if (m === 'filter' && r.el !== want.el) fail(e, 'filter keeps the element type');
        if (e.arguments.length !== 1) fail(e, `${m} takes a callback`);
        const cb = elemCb(e.arguments[0], scs, r.el, m === 'filter' ? 'bool' : want.el);
        const x = nm();
        return { ty: want, model: `(${r.model}).map fun ${x} => ${m === 'filter' ? 'filterI' : 'mapI'} ${x} ${cb.fc}`, proof: `(simObj_${m} ${r.proof} ${cb.proof})`, weak: false };
      }
      if (unitCall(e)) {
        const c = call(e, scs, 'obj', false);
        if (!tyEq(c.info.result.ty as Ty, want) || c.info.result.nullable) fail(e, `the result of ${c.info.name} does not have the expected type`);
        return { ty: want, model: c.model, proof: `(simObj_call (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}) (g := ${str(c.info.name)}) (weak := ${c.weak}) ${c.proof})`, weak: c.weak! };
      }
      return fail(e, 'unsupported object expression');
    }
    /** The deep syntax of a TypeScript expression, for side conditions. */
    function deep(e: ts.Expression): string {
      return `(${leanExpr(tr.expression(e))})`;
    }

    /** A call of a module function: its shallow value and state after it, and the proof of the
    premise of `simE_call`, `simObj_call` or `sim_call_stmt`. */
    function call(e: ts.Expression, scs: Scope[], mode: 'stmt' | 'scalar' | 'obj', ro: boolean): { model: string; proof: string; info: FnInfo; weak?: boolean; judge: (A: string) => string } {
      const uc = unitCall(e)!;
      const g = uc.g;
      const gi = infos.get(g)!;
      const callee = decls.find(d => nameOf(d) === g);
      if (callee && classOf.has(callee) && uc.recv && strip(uc.recv).kind === ts.SyntaxKind.ThisKeyword) return methodCall(e, scs, mode, ro);
      const rv = uc.recv ? strip(uc.recv) : undefined;
      if (callee && classOf.has(callee) && rv && ts.isIdentifier(rv) && V(rv.text)?.ty.k === 'cls' && !unlinkedUnits.has(name)) return methodCall(e, scs, mode, ro);
      if (callee && classOf.has(callee)) unlinkedOnly(e, 'a call of a constructor, or of a method on an instance other than this,');
      if (V(g)) fail(e, `the variable ${g} shadows the function`);
      if (gi.result.throws) fail(e, `${g} may throw; calls of functions that may throw are not supported`);
      const callArgsTs = [...(uc.recv ? [uc.recv] : []), ...uc.args];
      if (callArgsTs.length !== gi.params.length) fail(e, `${g} takes ${gi.params.length - (uc.recv ? 1 : 0)} arguments`);
      const binds: string[] = [], callArgs: string[] = [], steps: string[] = [], objLocs: string[] = [], objFrom: string[] = [];
      const argObjs: { sl?: Slot; written: boolean; loc: string; holds: string; realm: string; tempIdx?: number; idx: number }[] = [];
      /** The callback arguments: the location of the closure and the hypotheses of the callee's `Spec`. */
      const fnArgs: { idx: number; loc: string; hyps: string[] }[] = [];
      const intHyps: [number, string][] = [];
      let st = 'st', hr = 'hr', k = 0, hxs = '(Extends.refl st)';
      const temps: { holds: string; idx: number }[] = [];
      let weak = false;
      callArgsTs.forEach((a, i) => {
        const p = gi.params[i];
        if (fnArgs.length && (isObj(p.ty) && !(ts.isIdentifier(strip(a)) && V((strip(a) as ts.Identifier).text)))) fail(a, 'the arguments after a callback are variables or scalars');
        if (isFn(p.ty)) {
          const x = strip(a);
          if (!ts.isArrowFunction(x)) fail(a, 'a callback argument is an arrow function');
          if (gi.writes.some(w => w)) fail(a, `${g} writes its arguments and takes no callback`);
          const ft = p.ty as Extract<Ty, { k: 'fn' }>;
          const ac = arrowCb(x as ts.ArrowFunction, scs, ft.params, ft.res);
          const j = k++;
          callArgs.push(ac.model);
          steps.push(`refine argsK_eff (Total.mono (${ac.proof.replace('(simCb_arrow ', '(simCb_arrow_fresh ')} L E es s ${st} ${hr}) (fun v st${j} ⟨hw${j}, hx${j}, l${j}, hv${j}, hl${j}, hcb${j}⟩ => ⟨hw${j}, hx${j}.toExtends, hx${j}.host, ?_⟩) (fun _ _ h => h))`);
          steps.push(`subst hv${j}`);
          for (const tp of temps) steps.push(`replace hd${tp.idx} := hd${tp.idx}.kept hx${j}.kept`);
          steps.push(`have hr${j} := ${hr}.extend hw${j} hx${j}.toExtends hx${j}.host`);
          fnArgs.push({ idx: i, loc: `l${j}`, hyps: [`hcb${j}`, `(Nat.le_trans (${hr}.realm.objs_size) hl${j})`] });
          objFrom.push(`(.inl (Nat.le_trans ${hxs}.objs_size hl${j}))`);
          st = `st${j}`; hr = `hr${j}`; hxs = `(${hxs}.trans hx${j}.toExtends)`;
          return;
        }
        if (isObj(p.ty)) {
          const x = strip(a);
          if ((ts.isIdentifier(x) && V(x.text)) || x.kind === ts.SyntaxKind.ThisKeyword) {
            const sl = find(scs, x);
            if (!tyEq(sl.v.ty, p.ty)) fail(a, `expected ${JSON.stringify(p.ty)}`);
            if (argObjs.some(o => o.sl?.v === sl.v)) fail(a, `the object ${sl.v.name} is passed twice`);
            argObjs.push({ sl, written: gi.writes[i], loc: `(L ${varLit(sl.v)})`, holds: '', realm: '', idx: i });
            callArgs.push(`s.${q(sl.v.name)}`);
            steps.push(`refine argsK_pure (evalP_objVar ${hr} (sl := ${slotLit(sl)}) ${inScope} rfl rfl) ?_`);
            objLocs.push(`(L ${varLit(sl.v)})`);
            if (!gi.writes[i]) {
              if (written.has(sl.v.name)) objFrom.push('none'); else objFrom.push(`(ObjFrom.var (st := st) ⟨${slotLit(sl)}, by decide, rfl, rfl⟩ rfl (by rw [hwr]; decide) (by rw [hfv]; decide))`);
              weak = true;
            }
          } else {
            if (gi.writes[i]) fail(a, `${g} writes this argument, which must be a variable`);
            const o = obj(x, scs, p.ty);
            const t = nm(), j = k++;
            binds.push(`(${o.model}).bind fun ${t} =>`);
            callArgs.push(t);
            steps.push(`obtain ⟨${t}, h${t}, hm⟩ := Option.bind_eq_some_iff.1 hm`);
            steps.push(`refine argsK_eff (Total.mono (${o.proof} L E es s ${st} ${t} ${hr} h${t}) (fun v st${j} ⟨hw${j}, hx${j}, hh${j}, l${j}, hv${j}, hd${j}, hf${j}⟩ => ⟨hw${j}, hx${j}, hh${j}, ?_⟩) (fun _ _ h => h))`);
            steps.push(`subst hv${j}`);
            for (const tp of temps) steps.push(`replace hd${tp.idx} := hd${tp.idx}.kept hx${j}.kept`);
            steps.push(`have hr${j} := ${hr}.extend hw${j} hx${j} hh${j}`);
            steps.push(`have hfr${j} : ObjFrom Δ L ${scsLit(scs)} s st ${o.weak} l${j} := hf${j}.extend ${hxs}.objs_size`);
            temps.push({ holds: `hd${j}`, idx: j });
            argObjs.push({ written: false, loc: `l${j}`, holds: `hd${j}`, realm: `(ObjFrom.realm hr hfr${j})`, tempIdx: j, idx: i });
            objLocs.push(`l${j}`);
            objFrom.push(`hfr${j}`);
            if (o.weak) weak = true;
            st = `st${j}`; hr = `hr${j}`; hxs = `(${hxs}.trans hx${j})`;
          }
        } else {
          const v = stored(a, scs, p.ty);
          const x = nm();
          binds.push(`(${v.model}).bind fun ${x} =>`);
          callArgs.push(x);
          steps.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`, `have e${x} := ${v.proof} L E es s ${st} ${x} ${hr} h${x}`, `refine argsK_pure e${x}.1 ?_`);
          if (p.ty.k === 'int') intHyps.push([i, `e${x}.2`]);
        }
      });
      // A callee with randomness draws from the caller's stream.
      if (gi.random) {
        if (!info.random) fail(e, 'unreachable: a call of a function with randomness in a function without');
        if (ro) fail(e, `${g} draws random samples, in an expression that writes nothing`);
        if (mode === 'obj') fail(e, `${g} draws random samples; calls of such functions returning objects are not supported`);
        callArgs.push('s.«#rand»');
      }
      // The hypotheses of the callee's `Spec` for its object parameters, in the final state.
      // The hypotheses of the callee's `Spec`, in the order of its parameters.
      const byParam: string[][] = callArgsTs.map(() => []);
      for (const o of argObjs) {
        if (o.sl) byParam[o.idx].push(`(${hr}.holds ⟨${slotLit(o.sl)}, by decide, rfl, rfl⟩ rfl rfl)`, `(${hr}.objs ${varLit(o.sl.v)} ⟨${slotLit(o.sl)}, by decide, rfl, rfl⟩ rfl).2.1`);
        else byParam[o.idx].push(o.holds, `(ObjFrom.realm hr hfr${o.tempIdx})`);
      }
      for (const [i, h] of intHyps) byParam[i].push(h);
      for (const fa of fnArgs) byParam[fa.idx].push(...fa.hyps);
      const distinct: string[] = [];
      for (let a = 0; a < argObjs.length; a++) for (let b = a + 1; b < argObjs.length; b++) {
        if (!argObjs[a].written && !argObjs[b].written) continue;
        if (!argObjs[a].sl || !argObjs[b].sl) { unlinkedOnly(e, 'a new object passed with an argument the call writes'); continue; }
        const x = argObjs[a].sl!, y = argObjs[b].sl!;
        distinct.push(`(${hr}.distinct ${varLit(x.v)} ${varLit(y.v)} ⟨${slotLit(x)}, by decide, rfl, rfl⟩ ⟨${slotLit(y)}, by decide, rfl, rfl⟩ rfl rfl (by decide) (by rw [hwr]; decide))`);
      }
      const effs = argObjs.filter(a => a.written).map(a => a.sl!);
      const rr = gi.random ? 'r.1' : 'r';
      const comp = (i: number) => i === 0 ? (effs.length ? `${rr}.1` : rr) : `${rr}${'.2'.repeat(i)}${i === effs.length ? '' : '.1'}`;
      const updates = [...effs.map((sl, i) => `${q(sl.v.name)} := ${comp(i + 1)}`), ...(gi.random ? ['«#rand» := r.2'] : [])];
      const s1 = updates.length ? `{ s with ${updates.join(', ')} }` : 's';
      const calleeModel = gi.scc.includes(name) ? q('rec_' + g) : modelOf(g);
      const model = `${binds.join(' ')} (${calleeModel} ${callArgs.join(' ')}).map fun r => ${mode === 'stmt' ? s1 : mode === 'obj' ? comp(0) : `(${comp(0)}, ${s1})`}`.trim();
      callSites.push({ g, node: e, binds: [...binds], args: [...callArgs] });
      const spec = gi.scc.includes(name) ? `(${q('hrec_' + g)} ${callArgs.map(() => '_').join(' ')} _ hcall)` : `(${linkOf(g)} hcall)`;
      const randHyps = gi.random ? [`(HostRep.oracle ${hr}.host)`, `(HostRep.cursor ${hr}.host)`] : [];
      const apply = `(${spec} ${st} ${[...objLocs, ...fnArgs.map(fa => fa.loc)].join(' ')} ${hr}.world ${hr}.realmWorld ${hr}.realm hc${envOf(g)} ${[...byParam.flat(), ...distinct, ...randHyps].join(' ')})`;
      let final: string;
      if (effs.length || gi.random) {
        const effList = `[${effs.map((sl, i) => `(${varLit(sl.v)}, ${comp(i + 1)}.toList.map Enc.enc)`).join(', ')}]`;
        const memList = '(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ' + effs.map(() => 'rfl').join(' | ');
        const none = '(by intro p hp; simp at hp)';
        const hlive = effs.length ? `${memList} <;> first ${effs.map(sl => `| exact ⟨⟨${slotLit(sl)}, by decide, rfl, rfl⟩, _, rfl⟩`).join(' ')})` : none;
        const hwr = effs.length ? `${memList} <;> simp [hwr])` : none;
        const hval = effs.length ? `${memList} <;> rfl)` : none;
        const hq = mode === 'stmt' ? '(fun _ _ _ h => h)' : gi.result.ty.k === 'unit' ? '(fun _ _ h h\' => ⟨h.1, h.2, h\'⟩)' : '(fun _ _ h h\' => ⟨h.1, h.2, h\'⟩)';
        if (mode === 'obj') fail(e, 'a call that writes its arguments returns no object');
        final = `exact RepL.ofCall ${hr} ${effList} ${hlive} ${hwr} ${hval}\n    (by intro y hy; cases y <;> first | rfl | exact (hy (by simp)).elim) ${hq}\n    ${apply} ${gi.random ? `(HostRep.draw ${hr}.host _)` : `${hr}.host`}`;
      } else if (mode === 'obj') {
        const locs = [...objLocs, ...fnArgs.map(fa => fa.loc)];
        final = `exact Total.mono ${apply}\n    (fun v st' hp => callPost_obj hp ${hxs}.objs_size ${locs.length ? `(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${locs.map(() => 'rfl').join(' | ')} <;> first ${objFrom.filter(x => x !== 'none').map(x => `| exact ${x}`).join(' ')})` : '(by intro p hp; simp at hp)'}) (fun _ _ h => h.1.elim)`;
        if (objFrom.includes('none')) fail(e, 'a call returning an object takes no object its caller writes');
      } else if (mode === 'stmt') {
        final = `exact Total.mono ${apply}\n    (fun v st' hp => ${hr}.extend hp.2.1 (KeepsBut.extends_nil (by simpa using hp.2.2.2.1)) hp.2.2.2.2.2) (fun _ _ h => h.1.elim)`;
      } else {
        final = `exact Total.mono ${apply}\n    (fun v st' hp => by obtain ⟨h1, h2, h3, h4, h5⟩ := callPost_scalar hp; exact ⟨h1, h2, ${hr}.extend h3 h4 h5⟩) (fun _ _ h => h.1.elim)`;
      }
      if (ro && (gi.writes.some(x => x) || temps.length)) fail(e, `the call of ${g} writes nothing`);
      const dests = ro ? steps.filter(t => !t.startsWith('refine')) : [];
      const refines = ro ? steps.filter(t => t.startsWith('refine')) : steps;
      if (ro) final = `exact Total.mono ${apply}\n    (fun v st' hp => by obtain ⟨h1, h2, h3, h4, h5⟩ := callPost_scalar hp; exact ⟨h1, h2, ${hr}.extend h3 h4 h5, h4⟩) (fun _ _ h => h.1.elim)`;
      const head = mode === 'stmt' ? `(fun L E es s st s' hr hm => by` : mode === 'obj' ? `(fun L E es s st a hr hm => by` : `(fun L E es s st a s' hr hm => by`;
      const proof = `${head}
  try dsimp only at hm
  have hc0 := ${env}.of_rep henv hr hown
  ${ro ? [...dests, 'obtain ⟨r, hcall, hm⟩ := Option.map_eq_some_iff.1 hm', 'cases hm', ''].join('\n  ') : ''}refine ⟨${ro ? 'rfl, ' : ''}_, (hr.lookupValue_outer (x := ${str(g)}) (by decide) (by decide)).trans henv.${q(g + '_binding')}, ?_⟩
  ${refines.join('\n  ')}
  ${ro ? '' : 'obtain ⟨r, hcall, hm⟩ := Option.map_eq_some_iff.1 hm\n  cases hm'}
  have hc := ${env}.of_rep henv ${hr} hown
  refine argsK_nil ${hr}.world ⟨hc${closureOf(g)}.callable, ?_⟩
  ${final})`;
      const judge = (A: string) => mode === 'stmt'
        ? `(sim_call_stmt (σ := State) (ρ := R) (Δ := Δ) (scs := ${scsLit(scs)}) (g := ${str(gi.name)})\n${indent(proof)}\n  ${A})`
        : `(${ro ? 'simER_call' : 'simE_call'} (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}) (g := ${str(gi.name)})${ro ? ` (m := fun (s : State) => ${model})` : ''} ${proof})`;
      return { model, proof, info: gi, weak, judge };
    }
    /** A call of a method on the receiver `this`: its shallow value and state after it, and its judgment. */
    /** \`new C(args)\` for a class whose constructor has a link: its shallow value and the proof of
    its \`SimNew\` judgment. */
    function newInst(e: ts.NewExpression, scs: Scope[]): { model: string; proof: string } {
      const uc = unitCall(e)!;
      const g = uc.g;
      const gi = infos.get(g)!;
      const C = (e.expression as ts.Identifier).text;
      if (gi.random) fail(e, `${g} draws random samples; constructions of classes whose constructors do are not supported`);
      const binds: string[] = [], callArgs: string[] = [], steps: string[] = [], dests: string[] = [], hyps: string[] = [];
      uc.args.forEach((a, i) => {
        const p = gi.params[i];
        if (isObj(p.ty)) fail(a, 'a constructor takes primitive arguments');
        const v = stored(a, scs, p.ty);
        const x = nm();
        binds.push(`(${v.model}).bind fun ${x} =>`);
        callArgs.push(x);
        dests.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`, `have e${x} := ${v.proof} L E es s st ${x} hr h${x}`);
        steps.push(`refine argsK_pure e${x}.1 ?_`);
        if (p.ty.k === 'int') hyps.push(`e${x}.2`);
      });
      const model = `${binds.join(' ')} (${modelOf(g)} ${callArgs.join(' ')}).map fun r => r`.trim();
      callSites.push({ g, node: e, binds: [...binds], args: [...callArgs] });
      const proof = `(fun L E es s st a hr hm => by
  try dsimp only at hm
  have hc0 := ${env}.of_rep henv hr hown
  ${[...dests, ''].join('\n  ')}obtain ⟨r, hcall, hm⟩ := Option.map_eq_some_iff.1 hm
  cases hm
  refine evalExpr_new ((hr.lookupValue_outer (x := ${str(C)}) (by decide) (by decide)).trans henv.${q(C + '_binding')}) ?_
  ${steps.map(t => t + '\n  ').join('')}refine argsK_nil hr.world ⟨CtorAt.closure henv.${q(C + '_ctor_at')}.1 hr.realm, ?_⟩
  exact Total.mono (${linkOf(g)} hcall st hr.world hr.realmWorld hr.realm henv.${q(C + '_ctor_at')} hc0.${q(C + '_class')}${hyps.map(h => ' ' + h).join('')})
    (fun v st' ⟨l, hv, hl, hinst, hfl, hz, hw', hx', hh'⟩ => ⟨hw', hx', hh', l, hv, hinst, hl, hfl, hz⟩) (fun _ _ h => h))`;
      return { model, proof };
    }
    function methodCall(e: ts.Expression, scs: Scope[], mode: 'stmt' | 'scalar' | 'obj' | 'pair', ro: boolean): { model: string; proof: string; info: FnInfo; judge: (A: string) => string } {
      const uc = unitCall(e)!;
      const g = uc.g;
      const gi = infos.get(g)!;
      const c = classOf.get(decls.find(d => nameOf(d) === g)!)!;
      if (gi.random) fail(e, `${g} draws random samples; calls of methods with randomness are not supported`);
      if (mode === 'obj') fail(e, 'a method returns no object');
      const rv = uc.recv ? strip(uc.recv) : undefined;
      const onThis = rv?.kind === ts.SyntaxKind.ThisKeyword;
      if (!rv || (!onThis && !(ts.isIdentifier(rv) && V(rv.text)?.ty.k === 'cls'))) fail(e, 'a method is called on this or an instance variable');
      if (onThis && cls !== c) fail(e, 'a method is called on an instance of its class');
      /** The receiver: `this`, or an instance variable, of the function's scopes. */
      const recvSl = onThis ? undefined : find(scs, rv as ts.Identifier);
      const rName = onThis ? 'this' : recvSl!.v.name;
      const rVar = `.${q(rName)}`;
      const liveR = onThis ? '(.inr hrecv.1)' : `(.inl ⟨${slotLit(recvSl!)}, by decide, rfl, rfl⟩)`;
      const evalRecv = onThis ? 'hr.evalP_recv hrecv' : `(evalP_objVar hr (sl := ${slotLit(recvSl!)}) (by decide) rfl rfl)`;
      const cenvFact = onThis ? 'henv' : `henv.${q(c.name + '_class')}`;
      const cenvAt = (h: string) => onThis ? `${q(c.name + '_Env')}.of_rep henv ${h}` : `(${env}.of_rep henv ${h} hown).${q(c.name + '_class')}`;
      const hxin = (h: string) => onThis ? `(${h}.recv_notin_inner hrecv.1)`
        : `(${h}.notin_inner_live (x := ${rVar}) ⟨${slotLit(recvSl!)}, by decide, rfl, rfl⟩ rfl (by rw [hwr]; decide))`;
      const pairFacts = (x: string) => [`hd${x}`, `hs${x}.1.1`, `(hs${x}.2 ${rVar} ${liveR} rfl (.inr ⟨_, rfl⟩)).1.symm`,
        `(hs${x}.2 ${rVar} ${liveR} rfl (.inr ⟨_, rfl⟩)).2.2`];
      if (uc.args.length !== gi.params.length - 1) fail(e, `${g} takes ${gi.params.length - 1} arguments`);
      const binds: string[] = [], callArgs: string[] = [`s.${q(rName)}`], dests: string[] = [], steps: string[] = [], specHyps: string[] = [];
      /** The locations of the pair arguments, with the facts that they are shareable. */
      const pairLocs: [string, string][] = [];
      /** The representation and the deep state after a last argument with effects, which the call
      starts from. */
      let [hrC, stC] = ['hr', 'st'];
      uc.args.forEach((a, i) => {
        const p = gi.params[i + 1];
        const pe = p.ty.k === 'tuple' ? pairExpr(a, scs) : undefined;
        if (pe?.eff) {
          if (i !== uc.args.length - 1 || pairLocs.length) fail(a, 'a pair argument read at a key with effects is the last argument and the only pair argument');
          const x = nm();
          binds.push(`(${pe.model}).bind fun ${x} =>`);
          callArgs.push(x);
          dests.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`);
          steps.push(`refine argsK_eff (Total.mono (${pe.proof} L E es s st ${x} hr h${x}) (fun v st1 hv1 => ?_) (fun _ _ h => h))`,
            `obtain ⟨l${x}, rfl, hd${x}, hs${x}, hr1, hx1⟩ := hv1`,
            `refine ⟨hr1.world, hx1, hr1.host.trans hr.host.symm, ?_⟩`,
            `have hc0 := ${cenvAt('hr1')}`);
          specHyps.push(...pairFacts(x));
          pairLocs.push([`l${x}`, `hs${x}`]);
          [hrC, stC] = ['hr1', 'st1'];
          return;
        }
        if (pe) {
          const x = nm();
          binds.push(`(${pe.model}).bind fun ${x} =>`);
          callArgs.push(x);
          dests.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`, `obtain ⟨l${x}, ev${x}, hd${x}, hs${x}⟩ := ${pe.proof} L E es s st ${x} hr h${x}`);
          steps.push(`refine argsK_pure ev${x} ?_`);
          specHyps.push(...pairFacts(x));
          pairLocs.push([`l${x}`, `hs${x}`]);
          return;
        }
        if (p.ty.k === 'tuple') {
          // A new pair, which the call may keep.
          if (i !== uc.args.length - 1 || pairLocs.length) fail(a, 'a new pair argument is the last argument and the only pair argument');
          const o = obj(a, scs, p.ty);
          if (o.weak) fail(a, 'a new pair argument is a new pair');
          const x = nm();
          binds.push(`(${o.model}).bind fun ${x} =>`);
          callArgs.push(x);
          dests.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`);
          steps.push(`refine argsK_eff (Total.mono (${o.proof} L E es s st ${x} hr h${x}) (fun v st1 hv1 => ?_) (fun _ _ h => h))`,
            `obtain ⟨hw1, hx1, hh1, l${x}, rfl, hd${x}, hf${x}⟩ := hv1`,
            `have hr1 := hr.extend hw1 hx1 hh1`,
            `have hs${x} := hr.frozenSafe_new hx1 (hf${x}.resolve_right fun h => by cases h.1)`,
            `refine ⟨hw1, hx1, hh1, ?_⟩`,
            `have hc0 := ${cenvAt('hr1')}`);
          specHyps.push(...pairFacts(x));
          pairLocs.push([`l${x}`, `hs${x}`]);
          [hrC, stC] = ['hr1', 'st1'];
          return;
        }
        if (isObj(p.ty)) fail(a, 'a method takes no object arguments');
        const v = stored(a, scs, p.ty);
        const x = nm();
        binds.push(`(${v.model}).bind fun ${x} =>`);
        callArgs.push(x);
        dests.push(`obtain ⟨${x}, h${x}, hm⟩ := Option.bind_eq_some_iff.1 hm`, `have e${x} := ${v.proof} L E es s st ${x} hr h${x}`);
        steps.push(`refine argsK_pure e${x}.1 ?_`);
        if (p.ty.k === 'int') specHyps.push(`e${x}.2`);
      });
      const writes = gi.writes[0];
      if (ro && writes) fail(e, `the call of ${g} writes nothing`);
      if (mode === 'pair' && !writes) fail(e, 'a method returning a pair writes its receiver');
      const r = writes && gi.result.ty.k !== 'unit' ? 'r.1' : 'r';
      const s1 = writes ? `{ s with ${q(rName)} := r.2 }` : 's';
      const model = `${binds.join(' ')} (${modelOf(g)} ${callArgs.join(' ')}).map fun r => ${mode === 'stmt' ? s1 : `(${r}, ${s1})`}`.trim();
      callSites.push({ g, node: e, binds: [...binds], args: [...callArgs] });
      const calleeUnit = decls.find(d => nameOf(d) === g)!;
      const getter = ts.isGetAccessorDeclaration(calleeUnit);
      if (getter && mode === 'stmt') fail(e, 'a getter is read for its value');
      const method = memberFact(c, calleeUnit);
      const apply = `(${linkOf(g)} hcall ${stC} (L ${rVar})${pairLocs.map(p => ' ' + p[0]).join('')} ${hrC}.world ${hrC}.realmWorld ${hrC}.realm hc0 (${hrC}.instAt ${liveR} rfl (by rw [hprotos]; simp)) ${specHyps.join(' ')})`;
      const hq = mode === 'stmt' ? '(fun _ _ _ h => h)' : mode === 'pair' ? "(fun _ _ h h' => ⟨h, h'⟩)" : "(fun _ _ h h' => ⟨h.1, h.2, h'⟩)";
      const final = writes
        ? `exact RepL.ofInstCall ${hrC} ${liveR} (by rw [hwr]; decide) rfl rfl (by intro y hy; cases y <;> first | rfl | exact absurd rfl hy)
    (by intro y rs h; cases y <;> cases h) ${hxin(hrC)}
    (${hrC}.sharedOk ${liveR} rfl (ls := [${pairLocs.map(p => p[0]).join(', ')}]) ${pairLocs.length ? `(fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with ${pairLocs.map(() => 'rfl').join(' | ')} <;> assumption)` : '(fun l hl => by cases hl)'})
    ${hq}
    ${apply} ${hrC}.host`
        : mode === 'stmt'
          ? `exact Total.mono ${apply}\n    (fun v st' hp => ${hrC}.extend hp.2.1 (KeepsBut.extends_nil (by simpa using hp.2.2.2.1)) hp.2.2.2.2.2) (fun _ _ h => h.1.elim)`
          : `exact Total.mono ${apply}\n    (fun v st' hp => by obtain ⟨h1, h2, h3, h4, h5⟩ := callPost_scalar hp; exact ⟨h1, h2, ${hrC}.extend h3 h4 h5${ro ? ', h4' : ''}⟩) (fun _ _ h => h.1.elim)`;
      const head = mode === 'stmt' ? `(fun L E es s st s' hr hm => by` : `(fun L E es s st a s' hr hm => by`;
      const proof = `${head}
  try dsimp only at hm
  have hc0 := ${cenvAt('hr')}
  ${[...dests, ''].join('\n  ')}obtain ⟨r, hcall, hm⟩ := Option.map_eq_some_iff.1 hm
  cases hm
  ${getter
    ? `refine ⟨${ro ? 'rfl, ' : ''}L ${rVar}, _, ${evalRecv}, hr.findPropertyP_getter ${liveR} rfl (by rw [hprotos]; simp) ${cenvFact}.${method} (by rw [${q(c.name + '_inst_keys')}]; decide), ?_⟩`
    : `refine ⟨${ro ? 'rfl, ' : ''}L ${rVar}, _, ${evalRecv}, hr.getPropP_method ${liveR} rfl (by rw [hprotos]; simp) ${cenvFact}.${method} (by rw [${q(c.name + '_inst_keys')}]; decide), ?_⟩
  ${steps.map(t => t + '\n  ').join('')}refine argsK_nil ${hrC}.world ⟨${cenvFact}.${method}.callable ${hrC}.realm, ?_⟩`}
  ${final})`;
      const kind = getter ? 'getter' : 'method';
      const judge = (A: string) => mode === 'stmt' ? `(sim_method_stmt (m := fun (s : State) => ${model}) ${proof}\n  ${A})`
        : mode === 'pair' ? `(simEPair_method (m := fun (s : State) => ${model}) ${proof})`
        : `(${ro ? `simER_${kind}` : `simE_${kind}`} (m := fun (s : State) => ${model}) ${proof})`;
      return { model, proof, info: gi, judge };
    }
    /** A string built-in, evaluating a receiver that may itself call string built-ins. */
    function stringMethod(e: ts.Expression, scs: Scope[]): PE | undefined {
      if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return undefined;
      const m = e.expression.name.text;
      if (!['slice', 'substring', 'toLowerCase', 'toUpperCase', 'startsWith', 'includes', 'indexOf'].includes(m)) return undefined;
      if (!(tr.checker.getTypeAtLocation(e.expression.expression).flags & ts.TypeFlags.StringLike)) return undefined;
      const recv = effV(e.expression.expression, scs, true);
      if (recv.kind !== 'str') fail(e.expression.expression, `${m} of a non-string`);
      const section = m === 'slice' || m === 'substring';
      const changeCase = m === 'toLowerCase' || m === 'toUpperCase';
      if (section ? e.arguments.length < 1 || e.arguments.length > 2 : changeCase ? e.arguments.length !== 0 : e.arguments.length !== 1) fail(e, section ? `${m} takes one or two numeric bounds` : changeCase ? `${m} takes no arguments` : `${m} takes one string`);
      const args = e.arguments.map(a => {
        const v = pure(a, scs);
        if (section) return asNum(v, a);
        if (v.kind !== 'str') fail(a, `${m} takes a string`);
        return v;
      });
      const vars = args.map(() => nm());
      const av = args.reduceRight((rest, arg, i) => `(${arg.model}).bind fun ${vars[i]} => (${rest}).map fun vs => Enc.enc ${vars[i]} :: vs`, 'some []');
      const ap = args.reduceRight((rest, arg) => `(vals_cons ${arg.proof} ${rest})`, `(vals_nil ${SCS(scs)})`);
      const g = section ? `(sectionArgs ${m === 'slice'})` : changeCase ? `(caseArgs ${m === 'toUpperCase'})` : m === 'indexOf' ? 'indexArgs' : `(searchArgs ${m === 'includes'})`;
      const hb = section ? `(findBuiltin_stringSection ${m === 'slice'})` : changeCase ? `(findBuiltin_stringCase ${m === 'toUpperCase'})` : `(findBuiltin_string_search (name := ${str(m)}) (by simp))`;
      const hg = section ? 'run_sectionArgs' : changeCase ? 'run_caseArgs' : m === 'indexOf' ? 'run_indexArgs' : 'run_searchArgs';
      const kind = section || changeCase ? 'str' : m === 'indexOf' ? 'num' : 'bool';
      const p = nm();
      return { kind, model: `(${recv.model}).bind fun ${p} => (${av.replace(/\bs\./g, `${p}.2.`)}).bind fun vs => (${g} ${p}.1 vs).map fun a => (a, ${p}.2)`, proof: `(simER_stringBuiltin ${recv.proof} ${ap} (by decide) (by intro t; rfl) ${hb} ${g} (fun _ _ _ h => ${hg} h))` };
    }
    /** An expression with effects and a scalar value: its kind, its value with the state after it
    as a Lean term of type `Option (α × State)` in the state `s`, and the proof of its judgment:
    `SimER` when `ro` asks for effects that write nothing, `SimE` otherwise. */
    function effV(e: ts.Expression, scs: Scope[], ro: boolean): PE {
      e = strip(e);
      const inState = (model: string, st: string) => `((fun (s : State) => ${model}) ${st})`;
      const judged = (p: PE): PE => ro ? p : { ...p, proof: `(SimER.toE ${p.proof})` };
      if (!hasEffects(e)) {
        const p = pure(e, scs);
        return { kind: p.kind, model: `(${p.model}).map fun a => (a, s)`, proof: `(${ro ? 'simER_pure' : 'simE_pure'} ${p.proof})` };
      }
      if (drawsRandom(e) && ro) fail(e, 'Math.random in an expression that writes nothing');
      if (isMathRandom(e)) {
        if (!info.random) fail(e, 'unreachable: Math.random in a function without randomness');
        return { kind: 'num', model: 'some ((s.«#rand»).next.1, { s with «#rand» := (s.«#rand»).next.2 })',
          proof: `(simE_random (σ := State) (scs := ${scsLit(scs)}) henv.math ${inScope} (fun s => s.«#rand») (fun _ => rfl) (fun s r => { s with «#rand» := r }) (fun _ _ _ => rfl) (fun _ _ => rfl))` };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ts.isIdentifier(e.expression.expression) &&
          e.expression.expression.text === 'Math' && e.expression.name.text === 'floor' && e.arguments.length === 1 && drawsRandom(e.arguments[0])) {
        const a = effV(e.arguments[0], scs, false);
        if (a.kind !== 'num') fail(e.arguments[0], 'Math.floor of a number');
        return { kind: 'num', model: `(${a.model}).map fun p => (p.1.floor, p.2)`, proof: `(simE_floor henv.math ${inScope} ${a.proof})` };
      }
      if (ts.isBinaryExpression(e) && ['+', '-', '*', '/'].includes(e.operatorToken.getText(source)) && drawsRandom(e.left) && !hasEffects(e.right)) {
        const op = e.operatorToken.getText(source);
        const l = effV(e.left, scs, false);
        if (l.kind !== 'num') fail(e.left, 'arithmetic after an effect is on numbers');
        const r = asNum(pure(e.right, scs), e.right);
        const tag = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' }[op]!;
        const g = `(fun a b => some (Number.${tag} a b))`;
        return { kind: 'num', model: `(${l.model}).bind fun p => (${r.model.replace(/\bs\./g, 'p.2.')}).bind fun b => (${g} p.1 b).map fun c => (c, p.2)`,
          proof: `(simE_binaryL (op := .${tag}) (by simp) ${l.proof} ${r.proof} ${g} (fun a b c _ _ h => by cases h; exact ⟨by simp [binaryP, Enc.enc], trivial⟩))` };
      }
      const sm = stringMethod(e, scs);
      if (sm) return judged(sm);
      if (isCbCall(e)) return cbCall(e, scs);
      const am = arrayMethod(e, scs);
      if (am) return am;
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && !ro) {
        const a = effV(e.operand, scs, false);
        if (a.kind !== 'bool') fail(e, 'negation of a non-Boolean');
        return { kind: 'bool', model: `(${a.model}).map fun p => (!p.1, p.2)`, proof: `(simE_not ${a.proof})` };
      }
      const uc = unitCall(e);
      if (uc) {
        const gi = infos.get(uc.g)!;
        const rt = gi.result.ty;
        if (rt.k === 'unit' || isObj(rt as Ty) || gi.result.nullable) fail(e, `the result of ${uc.g} is not a scalar`);
        const c = call(e, scs, 'scalar', ro);
        return { kind: rt.k as Kind, model: c.model, proof: c.judge('') };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ['pop', 'shift'].includes(e.expression.name.text) && e.arguments.length === 0) {
        if (ro) fail(e, `${e.expression.name.text} writes its array`);
        const r = arrRef(e.expression.expression, scs) ?? fail(e, `${e.expression.name.text} of an array variable or field`);
        const f = e.expression.name.text === 'pop' ? 'popA' : 'shiftA';
        return { kind: `${r.el}U` as Kind, model: `(${f} ${r.get}).map fun p => (p.1, ${r.setter} s p.2)`, proof: `(simE_${f} ${arrW(r)})` };
      }
      if (ts.isElementAccessExpression(e) && unitCall(strip(e.expression)) && infos.get(unitCall(strip(e.expression))!.g)!.result.ty.k === 'tuple') {
        const uc = unitCall(strip(e.expression))!;
        const t = infos.get(uc.g)!.result.ty as { fst: Prim; snd: Prim };
        const c = strip(e.argumentExpression);
        if (!ts.isNumericLiteral(c) || (c.text !== '0' && c.text !== '1')) fail(e.argumentExpression, 'an element of a pair is read at 0 or 1');
        const rv = uc.recv ? strip(uc.recv) : undefined;
        if (!unlinkedUnits.has(name) && rv && (rv.kind === ts.SyntaxKind.ThisKeyword || (ts.isIdentifier(rv) && V(rv.text)?.ty.k === 'cls'))) {
          const r = methodCall(uc.node, scs, 'pair', ro);
          return { kind: c.text === '0' ? t.fst : t.snd, model: `(${r.model}).map fun p => (p.1.${c.text === '0' ? 1 : 2}, p.2)`,
            proof: `(simE_pairElem ${r.judge('')} ${c.text} (by decide) ${c.text === '0' ? 'Prod.fst' : 'Prod.snd'} (fun p => ⟨rfl, Prim.okay p.${c.text === '0' ? 1 : 2}⟩))` };
        }
        unlinkedOnly(e, 'an element of a pair a call returns');
        const r = call(uc.node, scs, 'scalar', ro);
        return { kind: c.text === '0' ? t.fst : t.snd, model: `(${r.model}).map fun p => (p.1.${c.text === '0' ? 1 : 2}, p.2)`, proof: '_' };
      }
      if (ts.isElementAccessExpression(e)) {
        const r = arrRef(e.expression, scs) ?? fail(e, 'indexing an array variable or field');
        const k = effV(e.argumentExpression, scs, true);
        if (k.kind !== 'int') fail(e.argumentExpression, 'expected an integer');
        const p = nm(), x = nm();
        return judged({ kind: `${r.el}U` as Kind, model: `(${k.model}).bind fun ${p} => (some ${p}.1).bind fun ${x} => (read ${inState(r.get, `${p}.2`)} ${x}).map fun v => (v, ${p}.2)`, proof: `(simER_index ${arrR(r)} ${k.proof})` });
      }
      if (ts.isBinaryExpression(e) && !isAssign(e.operatorToken.kind) && !['&&', '||', '??'].includes(e.operatorToken.getText(source))) {
        const op = e.operatorToken.getText(source);
        const a = effV(e.left, scs, true);
        const b = effV(e.right, scs, true);
        const p = nm(), q2 = nm(), x = nm(), y = nm();
        const c = binaryOf(e, op, { kind: a.kind, model: `some ${x}`, proof: '' }, { kind: b.kind, model: `some ${y}`, proof: '' });
        if (!c.bq) fail(e, `${op} of operands with effects`);
        return judged({ kind: c.kind, model: `(${a.model}).bind fun ${p} => (${inState(b.model, `${p}.2`)}).bind fun ${q2} => (let ${x} := ${p}.1; let ${y} := ${q2}.1; ${c.model}).map fun v => (v, ${q2}.2)`, proof: `(simER_binary (by simp) ${a.proof} ${b.proof} (fun ${x} ${y} => ${c.model}) ${c.bq})` });
      }
      return fail(e, `unsupported expression ${ts.SyntaxKind[e.kind]}`);
    }
    /** `effV` stored in a scalar of type `t`. */
    function effStored(e: ts.Expression, scs: Scope[], t: Ty, ro: boolean): { model: string; proof: string } {
      const v = effV(e, scs, ro);
      const k = t.k;
      if (v.kind === k) return v;
      const [conv, cq] = v.kind === `${k}U` ? ['id', 'convQ_defined'] : k === 'num' && v.kind === 'int' ? ['(fun a => some (JS.Number.ofInt a))', 'convQ_ofInt'] : k === 'int' && v.kind === 'num' ? ['toIntP', 'convQ_toIntP'] : k === 'int' && v.kind === 'numU' ? ['(fun a => a.bind toIntP)', 'convQ_definedToInt'] : fail(e, `a ${v.kind} value is stored in a ${k} variable`);
      return { model: `(${v.model}).bind fun p => (${conv} p.1).map fun a => (a, p.2)`, proof: `(${ro ? 'simER_conv' : 'simE_conv'} ${v.proof} ${conv} ${cq})` };
    }
    /** An expression with effects whose value is a scalar of type `k`: its shallow value and
    state, and the proof of its `SimE` judgment. */
    function effE(e: ts.Expression, scs: Scope[], t: Ty | { k: 'unit' }, nullableResult: boolean): { model: string; proof: string } {
      e = strip(e);
      const uc = unitCall(e);
      if (uc && !nullableResult && t.k !== 'unit' && !isObj(t as Ty) && !(tyEq(infos.get(uc.g)!.result.ty as Ty, t as Ty) && !infos.get(uc.g)!.result.nullable)) return effStored(e, scs, t as Ty, false);
      if (uc) {
        const c = call(e, scs, 'scalar', false);
        if (!tyEq(c.info.result.ty as Ty, t as Ty) || c.info.result.nullable !== nullableResult) fail(e, `the result of ${c.info.name} does not have the expected type`);
        return { model: c.model, proof: c.judge('') };
      }
      if (ts.isConditionalExpression(e) && hasEffects(e.condition)) {
        const c = effV(e.condition, scs, true);
        if (c.kind !== 'bool') fail(e.condition, 'a condition must be a Boolean');
        const a = effE(e.whenTrue, scs, t, nullableResult), b = effE(e.whenFalse, scs, t, nullableResult);
        const p = nm();
        return { model: `(${c.model}).bind fun ${p} => if ${p}.1 then ((fun (s : State) => ${a.model}) ${p}.2) else ((fun (s : State) => ${b.model}) ${p}.2)`, proof: `(simE_condE ${c.proof} ${a.proof} ${b.proof})` };
      }
      if (ts.isConditionalExpression(e)) {
        const c = cond(e.condition, scs);
        if (c.kind !== 'bool' || c.simCond) fail(e.condition, 'the condition of a conditional expression is a Boolean');
        const a = effE(e.whenTrue, scs, t, nullableResult), b = effE(e.whenFalse, scs, t, nullableResult);
        const x = nm();
        return { model: `(${c.model}).bind fun ${x} => if ${x} then ${a.model} else ${b.model}`, proof: `(simE_cond ${c.proof} ${a.proof} ${b.proof})` };
      }
      const am = arrayMethod(e, scs);
      if (am) return am.kind === t.k ? am : effStored(e, scs, t as Ty, false);
      if (ts.isBinaryExpression(e) && isAssign(e.operatorToken.kind) && e.operatorToken.kind !== ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left)) {
        const sl = find(scs, e.left);
        if (isObj(sl.v.ty) || !sl.mutable) fail(e, 'compound assignment to a mutable scalar');
        if (!tyEq(sl.v.ty, t as Ty)) fail(e, 'the assigned variable does not have the expected type');
        const v = pureVirtual(e.left, e.operatorToken.getText(source).slice(0, -1), e.right, scs, sl.v.ty);
        return { model: `(${v.model}).map fun a => (a, ${setter(sl.v)} s a)`, proof: `(simE_compound ${SCS(scs)} (sl := ${slotLit(sl)}) ${inScope} rfl rfl ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})` };
      }
      if ((t.k === 'num' || t.k === 'int') && ts.isBinaryExpression(e) && ['+', '-', '*', '/'].includes(e.operatorToken.getText(source)) && hasEffects(e.left) && !hasEffects(e.right)) {
        const op = e.operatorToken.getText(source);
        if (t.k !== 'num' && t.k !== 'int') fail(e, 'arithmetic on numbers');
        if (op === '/' && t.k !== 'num') fail(e, 'a quotient is a number');
        const l = effE(e.left, scs, t, false);
        const r = stored(e.right, scs, t as Ty);
        const tag = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' }[op]!;
        const [g, hg] = t.k === 'int'
          ? [{ '+': 'iadd', '-': 'isub', '*': 'imul' }[op]!, op === '+' ? 'binaryP_iadd' : fail(e, 'integer arithmetic after an effect is addition')]
          : [`(fun a b => some (Number.${tag} a b))`, '(fun a b c _ _ h => by cases h; exact ⟨by simp [binaryP, Enc.enc], trivial⟩)'];
        return { model: `(${l.model}).bind fun p => (${r.model.replace(/\bs\./g, 'p.2.')}).bind fun b => (${g} p.1 b).map fun c => (c, p.2)`, proof: `(simE_binaryL (op := .${tag}) (by simp) ${l.proof} ${r.proof} ${g} ${hg})` };
      }
      if (ts.isTemplateExpression(e)) {
        if (t.k !== 'str') fail(e, 'a template is a string');
        const subs = e.templateSpans.map(sp => {
          const p = pure(sp.expression, scs);
          if (p.kind === 'str') return { p, lem: 'strs_str', conv: (x: string) => x };
          if (p.kind === 'int' || p.kind === 'num') return { p, lem: '(strs_num (fun _ => rfl))', conv: (x: string) => `(Numeric.toNum ${x}).toJSString` };
          return fail(sp.expression, 'a template substitutes strings and numbers');
        });
        const texts = [e.head.text, ...e.templateSpans.map(sp => sp.literal.text)];
        const xs = subs.map(() => nm());
        const F = subs.reduceRight((acc, sb, i) => `(${sb.p.model}).bind fun ${xs[i]} => (${acc}).map (${sb.conv(xs[i])} :: ·)`, 'some []');
        const proof = subs.reduceRight((acc, sb) => `(${sb.lem} ${sb.p.proof} ${acc})`, `(strs_nil ${SCS(scs)})`);
        return { model: `(${F}).map fun ts => (tmpl ${jsString(texts[0])} (ts.zip [${texts.slice(1).map(jsString).join(', ')}]), s)`, proof: `(simE_template (texts := [${texts.map(jsString).join(', ')}]) ${proof} rfl)` };
      }
      if (t.k === 'unit' || isObj(t as Ty)) fail(e, 'unsupported expression');
      if (hasEffects(e) && !nullableResult) return effStored(e, scs, t as Ty, false);
      if (hasEffects(e)) {
        const v = effStored(e, scs, t as Ty, false);
        return { model: `(${v.model}).map fun p => (some p.1, p.2)`, proof: `(simE_some ${v.proof})` };
      }
      const v = nullableResult ? nullable(e, scs) : stored(e, scs, t as Ty);
      return { model: `(${v.model}).map fun a => (a, s)`, proof: `(simE_pure ${v.proof})` };
    }
    function hasEffects(n: ts.Node): boolean {
      let r = false;
      const w = (m: ts.Node) => {
        if (ts.isCallExpression(m) && ((ts.isIdentifier(m.expression) && fnNames.has(m.expression.text)) || (ts.isPropertyAccessExpression(m.expression) && ['slice', 'substring', 'toLowerCase', 'toUpperCase', 'startsWith', 'includes', 'indexOf', 'pop', 'shift'].includes(m.expression.name.text)))) r = true;
        if (ts.isExpression(m) && unitCall(m)) r = true;
        if (isMathRandom(m)) r = true;
        if (isCbCall(m)) r = true;
        if (ts.isCallExpression(m) && ts.isPropertyAccessExpression(m.expression) && ['some', 'every', 'find', 'findIndex', 'reduce', 'filter', 'map'].includes(m.expression.name.text)) r = true;
        if (ts.isTemplateExpression(m)) r = true;
        if (ts.isBinaryExpression(m) && isAssign(m.operatorToken.kind)) r = true;
        ts.forEachChild(m, w);
      };
      w(n);
      return r;
    }

    /** The calls of the body: the callee, the models of the arguments, which bind the names `args`. */
    const callSites: { g: string; node: ts.Expression; binds: string[]; args: string[] }[] = [];

    /** An annotated loop and the model of the declaration in its `for (let …)` head. */
    type LoopInfo = { k: number; node: ts.WhileStatement | ts.ForStatement | ts.ForOfStatement; kind: 'while' | 'for' | 'forOf'; tags: Tag[]; init: string[] };
    const loops: LoopInfo[] = [];
    const pieceDefs: string[] = [];
    const statementModels = new Map<ts.Statement, string>();
    const conditions = new Map<ts.IfStatement, string>();
    const recBinders = () => (recursive ? ' ' + scc.map(g => `(${q('rec_' + g)} : ${argTypes(infos.get(g)!).join(' → ')} → Option (${infos.get(g)!.outType}))`).join(' ') : '') + cbBinders;
    const recNames = () => (recursive ? ' ' + scc.map(g => q('rec_' + g)).join(' ') : '') + cbNames;
    /** Whether an integer variable of the function is a counter that stays non-negative: initialized
    to a non-negative literal and only incremented by non-negative literals. */
    function nonneg(name: string): boolean {
      const lit = (e: ts.Expression | undefined) => !!e && ts.isNumericLiteral(strip(e)) && Number((strip(e) as ts.NumericLiteral).text) >= 0;
      let good = true;
      const scan = (n: ts.Node) => {
        if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.name.text === name && !lit(n.initializer)) good = false;
        if (ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind) && ts.isIdentifier(strip(n.left)) && (strip(n.left) as ts.Identifier).text === name) {
          const k = n.operatorToken.kind;
          if (!((k === ts.SyntaxKind.EqualsToken || k === ts.SyntaxKind.PlusEqualsToken) && lit(n.right))) good = false;
        }
        if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && n.operator === ts.SyntaxKind.MinusMinusToken && ts.isIdentifier(strip(n.operand)) && (strip(n.operand) as ts.Identifier).text === name) good = false;
        ts.forEachChild(n, scan);
      };
      unitRoots(f).forEach(scan);
      return good && !unitParams(f).some(p => p.name.getText(source) === name);
    }

    /** The variables a loop writes: assigned, declared, written in place or passed to a function that writes them. */
    function loopWrites(st: ts.Node): Set<string> {
      const wr = new Set<string>();
      const target = (x: ts.Expression) => {
        x = strip(x);
        if (ts.isIdentifier(x)) wr.add(x.text);
        else if (x.kind === ts.SyntaxKind.ThisKeyword) wr.add('this');
        else if (ts.isArrayLiteralExpression(x)) x.elements.forEach(e => target(e as ts.Expression));
        else if ((ts.isElementAccessExpression(x) || ts.isPropertyAccessExpression(x))) target(x.expression);
      };
      const scan = (n: ts.Node) => {
        if (ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind)) target(n.left);
        if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) target(n.operand);
        if (ts.isForOfStatement(n) && !ts.isVariableDeclarationList(n.initializer)) target(n.initializer);
        if (ts.isVariableDeclaration(n)) { const b = n.name; if (ts.isIdentifier(b)) wr.add(b.text); else b.elements.forEach(e => { if (ts.isBindingElement(e) && ts.isIdentifier(e.name)) wr.add(e.name.text); }); }
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ['push', 'pop', 'shift'].includes(n.expression.name.text)) target(n.expression.expression);
        const uc = ts.isExpression(n) ? unitCall(n) : undefined;
        if (uc) {
          const g = uc.g;
          [...(uc.recv ? [uc.recv] : []), ...uc.args].forEach((a, i) => { if (scc.includes(g) || infos.get(g)?.writes[i]) target(a); });
        }
        ts.forEachChild(n, scan);
      };
      scan(st);
      return wr;
    }
    function loopPieces(st: ts.WhileStatement | ts.ForStatement | ts.ForOfStatement, kind: 'while' | 'for' | 'forOf', init: string[], c: string, b: string, mu: string, u?: string): string | undefined {
      const tags = contracts.loops.get(st)?.invariant ?? [];
      if (!tags.length) return undefined;
      if (kind === 'forOf' && all.some(v => v.name === 'iteration')) fail(st, '`iteration` is reserved in for-of contracts');
      const k = loops.length + 1;
      loops.push({ k, node: st, kind, tags, init });
      const L = `loop_${k}`;
      const wr = loopWrites(st);
      const ok = (v: Var) => isFn(v.ty) ? [] : v.ty.k === 'arr' || v.ty.k === 'recs' ? [`s.${q(v.name)}.size ≤ 4294967295`] : v.ty.k === 'int' ? [`s.${q(v.name)}.natAbs ≤ 2 ^ 53`, ...(nonneg(v.name) ? [`0 ≤ s.${q(v.name)}`] : [])] : [];
      const isParam = (v: Var) => params.some(sl => sl.v.name === v.name);
      const frame = [...stateVars.filter(v => !wr.has(v.name)).map(v => `s.${q(v.name)} = ${isParam(v) && !written.has(v.name) ? '' : 's₀.'}${q(v.name)}`), ...all.flatMap(ok)];
      const pb = [...params.map(sl => `(${q(sl.v.name)} : ${leanType(sl.v.ty)})`), ...(info.random ? ['(«#rand» : JS.Shallow.Rand)'] : [])].join(' ');
      pieceDefs.push(`\n/-- What the loop ${k} of \`${name}\` keeps: the parameters it does not write, the other variables it does not write from the state \`s₀\` at its entry, and the bounds of arrays and integers. -/\ndef ${L}.frame ${pb} (s₀ s : State) : Prop :=\n  ${frame.length ? frame.join(' ∧ ') : 'True'}`);
      if (kind !== 'forOf') pieceDefs.push(`\n/-- The test of the loop ${k} of \`${name}\`. -/\ndef ${L}.cond (s : State) : Option Bool := ${c}`);
      pieceDefs.push(`\n/-- The body of the loop ${k} of \`${name}\`. -/\ndef ${L}.body${recBinders()} : SM State R Unit :=\n${indent(b)}`);
      const breakTests: string[] = [];
      const scanBreaks = (n: ts.Node) => {
        if (n !== st.statement && (ts.isWhileStatement(n) || ts.isForStatement(n) || ts.isForOfStatement(n))) return;
        if (ts.isBreakStatement(n) && !n.label) {
          const tests: string[] = [];
          const writes = new Set<string>();
          for (let child: ts.Node = n, parent = n.parent; parent && parent !== st; child = parent, parent = parent.parent) {
            if (ts.isBlock(parent)) {
              for (const prior of parent.statements) {
                if (prior === child) break;
                loopWrites(prior).forEach(v => writes.add(v));
              }
            }
            if (ts.isIfStatement(parent)) {
              const reads = new Set<string>();
              const read = (x: ts.Node) => {
                if (ts.isIdentifier(x) && all.some(v => v.name === x.text)) reads.add(x.text);
                if (x.kind === ts.SyntaxKind.ThisKeyword) reads.add('this');
                ts.forEachChild(x, read);
              };
              read(parent.expression);
              if (![...reads].some(v => writes.has(v))) tests.push(`(${conditions.get(parent)}) = some ${child === parent.thenStatement}`);
            }
          }
          breakTests.push(tests.length ? `(${tests.join(' ∧ ')})` : 'True');
        }
        ts.forEachChild(n, scanBreaks);
      };
      scanBreaks(st.statement);
      if (breakTests.length) {
        pieceDefs.push(`\n/-- The tests established by the breaking branches of loop ${k}. -/\ndef ${L}.break_test${recBinders()} (s : State) : Prop :=\n  ${breakTests.join(' ∨ ')}`);
        pieceDefs.push(`\ntheorem ${L}.breaks${recBinders()} (s s' : State) (hb : ${L}.body${recNames()} s = .brk none s') : ${L}.break_test${recNames()} s' := by\n  simp only [${L}.body, ${L}.break_test, ts_model] at *\n  ts_exec []\n  all_goals ts_auto [] []`);
      }
      if (kind !== 'forOf') pieceDefs.push(`\n/-- The measure of the loop ${k} of \`${name}\`. -/\ndef ${L}.measure : State → Nat := ${mu}`);
      if (kind === 'forOf') {
        pieceDefs.push(`\n/-- The array traversed by loop ${k} of \`${name}\`. -/\ndef ${L}.array (s : State) := ${c}\n\ndef ${L}.set := ${u}`);
        return `SM.forOf [] ${L}.array ${L}.set (${L}.body${recNames()}) 0`;
      }
      if (u) pieceDefs.push(`\n/-- The update of the loop ${k} of \`${name}\`. -/\ndef ${L}.update : SM State R Unit :=\n${indent(u)}`);
      return kind === 'while'
        ? `SM.whileLoop [] ${L}.measure (SM.lift ${L}.cond) (${L}.body${recNames()})`
        : `SM.forLoop [] ${L}.measure (SM.lift ${L}.cond) ${L}.update (${L}.body${recNames()})`;
    }

    // Statements.
    let inForOf = false;
    const setter = (v: Var) => `set_${v.name}`;
    const hother = (v: Var) => `set_${v.name}_other (fun _ _ => rfl)`;
    const upd = (v: Var, x: string) => `{ s with ${q(v.name)} := ${x} }`;
    const noFn = '(by intro fn h; cases h) (by intro n c h; cases h)';

    function measure(n: ts.Node, cond: ts.Expression | undefined): string {
      const tag = ts.getJSDocTags(n).find(t => t.tagName.text === 'decreases');
      const text = tag && typeof tag.comment === 'string' ? tag.comment : undefined;
      const intModel = (e: ts.Expression): string => {
        e = strip(e);
        if (ts.isNumericLiteral(e)) return `(${e.text} : Int)`;
        if (ts.isIdentifier(e)) { const v = V(e.text); if (v?.ty.k !== 'int') fail(e, 'a measure is an integer expression'); return `s.${q(e.text)}`; }
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression)) return V(e.expression.text)?.ty.k === 'str' ? `(s.${q(e.expression.text)}.length : Int)` : `len s.${q(e.expression.text)}`;
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && thisField(e.expression)?.ty.k === 'arr') return `len s.«this».${q((e.expression as ts.PropertyAccessExpression).name.text)}`;
        if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) return `(${intModel(e.left)} ${e.operatorToken.getText(source)} ${intModel(e.right)})`;
        return fail(e, 'unsupported measure expression');
      };
      const tagged = contracts.loops.get(n as Loop)?.decreases;
      if (text && tagged) return `(fun (s : State) => (${measureInt(tagged.expr)}).toNat)`;
      const conj = (e: ts.Expression): ts.Expression[] => {
        e = strip(e);
        return ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ? [...conj(e.left), ...conj(e.right)] : [e];
      };
      for (const c of cond ? conj(cond) : []) {
        if (!ts.isBinaryExpression(c)) continue;
        const op = c.operatorToken.getText(source);
        const ok = (x: ts.Expression) => { try { intModel(x); return true; } catch { return false; } };
        if (!ok(c.left) || !ok(c.right)) continue;
        if (op === '<') return `(fun (s : State) => (${intModel(c.right)} - ${intModel(c.left)}).toNat)`;
        if (op === '<=') return `(fun (s : State) => (${intModel(c.right)} - ${intModel(c.left)} + 1).toNat)`;
        if (op === '>') return `(fun (s : State) => (${intModel(c.left)} - ${intModel(c.right)}).toNat)`;
        if (op === '>=') return `(fun (s : State) => (${intModel(c.left)} - ${intModel(c.right)} + 1).toNat)`;
      }
      return fail(n, 'cannot find a measure for this loop; add a @decreases tag');
      /** A `@decreases` expression: integer arithmetic over the integer variables and the lengths
      of arrays, and contract expressions of integer value, such as calls of `@spec` methods. */
      function measureInt(e: ts.Expression): string {
        e = strip(e);
        if (ts.isNumericLiteral(e)) return `(${e.text} : Int)`;
        if (ts.isIdentifier(e)) { const v = V(e.text); if (v?.ty.k !== 'int') fail(e, `the measure's ${e.text} is not an integer variable`); return `s.${q(e.text)}`; }
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression) && V(e.expression.text)) return V(e.expression.text)?.ty.k === 'str' ? `(s.${q(e.expression.text)}.length : Int)` : `len s.${q(e.expression.text)}`;
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && thisField(e.expression) && ['arr', 'nest', 'recs'].includes(thisField(e.expression)!.ty.k)) return `len s.«this».${q(thisField(e.expression)!.name)}`;
        if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(source))) return `(${measureInt(e.left)} ${e.operatorToken.getText(source)} ${measureInt(e.right)})`;
        const v = logic(e, new Map(all.map(x => [x.name, vOf(isFn(x.ty) ? q(x.name) : `s.${q(x.name)}`, x.ty)])), undefined);
        if (!isIntish(v.ty)) fail(e, 'a measure is an integer expression');
        return cInt(v);
      }
    }

    /** The effect of an expression statement. */
    function effect(e: ts.Expression, scs: Scope[]): { model: string; proof: string } {
      e = strip(e);
      const S = SCS(scs);
      if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && ts.isIdentifier(e.operand) &&
          (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)) {
        const sl = find(scs, e.operand);
        if (sl.v.ty.k !== 'int') fail(e, 'update of a non-integer');
        if (!sl.mutable) fail(e, 'update of a constant');
        const inc = e.operator === ts.SyntaxKind.PlusPlusToken;
        const pre = ts.isPrefixUnaryExpression(e);
        const x = nm();
        return {
          model: `SM.step fun (s : State) => (${inc ? 'iadd' : 'isub'} s.${q(sl.v.name)} 1).map fun ${x} => ${upd(sl.v, x)}`,
          proof: `(eff_update ${S} (sl := ${slotLit(sl)}) ${inScope} rfl rfl ${inc} ${pre} ${getter(sl.v)} ${hget} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
        };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'push' && arrRef(e.expression.expression, scs)?.field) {
        const r = arrRef(e.expression.expression, scs)!;
        if (e.arguments.length !== 1) fail(e, 'push takes one value');
        if (hasEffects(e.arguments[0])) {
          const v = effStored(e.arguments[0], scs, { k: r.el }, false);
          unlinkedOnly(e, 'a push of a value with effects');
          return { model: `SM.step fun (s : State) => (${v.model}).bind fun p => (pushA ((fun (s : State) => ${r.get}) p.2) p.1).map (${r.setter} p.2)`, proof: '_' };
        }
        const v = stored(e.arguments[0], scs, { k: r.el });
        const x = nm();
        return { model: `SM.step fun (s : State) => (${v.model}).bind fun ${x} => (pushA ${r.get} ${x}).map (${r.setter} s)`, proof: `(eff_pushA ${S} ${arrW(r)} ${v.proof})` };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'push' && pairsField(e.expression.expression)) {
        const fl = pairsField(e.expression.expression)!;
        if (e.arguments.length !== 1) fail(e, 'push takes one value');
        const pv = pairExprP(e.arguments[0], scs);
        const v = pv ?? obj(e.arguments[0], scs, (fl.ty as { el: Ty }).el);
        const x = nm();
        if (!pv) unlinkedOnly(e, 'a push of a new pair');
        return { model: `SM.step fun (s : State) => (${v.model}).bind fun ${x} => (pushA s.«this».${q(fl.name)} ${x}).map fun a => { s with «this» := { s.«this» with ${q(fl.name)} := a } }`,
          proof: pv ? `(eff_pushP ${S} (this_${fl.name}_PW hrecv (by rw [hwr]; decide)) ${pv.proof})` : '_' };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'pop' && pairsField(e.expression.expression)) {
        const fl = pairsField(e.expression.expression)!;
        return { model: `SM.step fun (s : State) => (popA s.«this».${q(fl.name)}).map fun p => { s with «this» := { s.«this» with ${q(fl.name)} := p.2 } }`,
          proof: `(eff_popP ${S} (this_${fl.name}_PW hrecv (by rw [hwr]; decide)))` };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ['pop', 'shift'].includes(e.expression.name.text)) {
        const v = effV(e, scs, false);
        return { model: `SM.step fun (s : State) => (${v.model}).map Prod.snd`, proof: `(eff_effect ${v.proof})` };
      }
      if (ts.isExpression(e) && unitCall(e)) {
        unlinkedOnly(e, 'a call in an update');
        const c = call(e, scs, 'stmt', false);
        return { model: `SM.step fun (s : State) => ${c.model}`, proof: `(eff_call ${c.proof})` };
      }
      if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(e.left) && thisField(e.left.expression)?.ty.k === 'rec') {
        const fl = thisField(e.left.expression)!;
        const rec = records.get((fl.ty as { name: string }).name)!;
        const k = rec.fields.find(([n]) => n === (e.left as ts.PropertyAccessExpression).name.text) ?? fail(e.left, `${rec.name} has no field`);
        const v = stored(e.right, scs, { k: k[1] });
        const x = nm();
        unlinkedOnly(e, 'an assignment to a field of a record field');
        return { model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => { s with «this» := { s.«this» with ${q(fl.name)} := { s.«this».${q(fl.name)} with ${q(k[0])} := ${x} } } }`, proof: '_' };
      }
      if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken && thisField(e.left)) {
        const fl = thisField(e.left)!;
        const set = (x: string, st = 's') => `{ ${st} with «this» := { ${st}.«this» with ${q(fl.name)} := ${x} } }`;
        if (isObj(fl.ty)) {
          const o = obj(e.right, scs, fl.ty);
          if (o.weak) fail(e.right, 'a field is assigned a fresh object');
          const x = nm();
          unlinkedOnly(e, 'an assignment to an object field');
          return { model: `SM.step fun (s : State) => (${o.model}).map fun ${x} => ${set(x)}`, proof: '_' };
        }
        if (hasEffects(e.right)) {
          const v = effStored(e.right, scs, fl.ty, false);
          unlinkedOnly(e, 'an assignment of a value with effects to a field');
          return { model: `SM.step fun (s : State) => (${v.model}).map fun p => ${set('p.1', 'p.2')}`, proof: '_' };
        }
        const v = stored(e.right, scs, fl.ty);
        const x = nm();
        return { model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => ${set(x)}`, proof: `(this_${fl.name}_W (scs := ${scsLit(scs)}) hrecv (by rw [hwr]; decide) ${v.proof})` };
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'push' && ts.isIdentifier(e.expression.expression)) {
        const sl = find(scs, e.expression.expression);
        if (sl.v.ty.k !== 'arr') fail(e, 'push to an array of primitives');
        if (e.arguments.length !== 1 || !pureSyntaxTs(e.arguments[0])) fail(e, 'push takes one variable, literal or element');
        const v = stored(e.arguments[0], scs, { k: sl.v.ty.el });
        const x = nm();
        return {
          model: `SM.step fun (s : State) => (${v.model}).bind fun ${x} => (pushA s.${q(sl.v.name)} ${x}).map (${setter(sl.v)} s)`,
          proof: `(eff_push ${S} (sl := ${slotLit(sl)}) ${inScope} rfl (by rw [hwr]; decide) ${getter(sl.v)} ${hget} ${v.proof} rfl ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
        };
      }
      if (ts.isBinaryExpression(e) && isAssign(e.operatorToken.kind)) {
        const op = e.operatorToken.getText(source);
        if (ts.isIdentifier(e.left)) {
          const sl = find(scs, e.left);
          if (isObj(sl.v.ty)) fail(e, 'assignment to an object variable');
          if (!sl.mutable) fail(e, 'assignment to a constant');
          const x = nm();
          if (op === '=') {
            const v = stored(e.right, scs, sl.v.ty);
            return {
              model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => ${upd(sl.v, x)}`,
              proof: `(eff_assign ${S} (sl := ${slotLit(sl)}) ${inScope} rfl rfl ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)} ${noFn})`,
            };
          }
          const bop = op.slice(0, -1);
          const v = pureVirtual(e.left, bop, e.right, scs, sl.v.ty);
          return {
            model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => ${upd(sl.v, x)}`,
            proof: `(eff_compound ${S} (sl := ${slotLit(sl)}) ${inScope} rfl rfl ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
          };
        }
        if (ts.isPropertyAccessExpression(e.left) && ts.isIdentifier(e.left.expression) && op === '=') {
          const sl = find(scs, e.left.expression);
          if (sl.v.ty.k !== 'rec') fail(e, 'assignment to a field of a record variable');
          const fld = records.get(sl.v.ty.name)!.fields.find(([f]) => f === (e.left as ts.PropertyAccessExpression).name.text) ?? fail(e.left, 'unknown field');
          if (!pureSyntaxTs(e.right)) fail(e.right, 'a field is assigned a variable, literal or field');
          const v = stored(e.right, scs, { k: fld[1] });
          const x = nm();
          return {
            model: `SM.step fun (s : State) => (${v.model}).map fun ${x} => ${setter(sl.v)} s { s.${q(sl.v.name)} with ${q(fld[0])} := ${x} }`,
            proof: `(eff_field ${S} (sl := ${slotLit(sl)}) ${inScope} rfl (by rw [hwr]; decide) ${getter(sl.v)} ${hget} ${str(fld[0])} ${v.proof} rfl (fun _ _ h => by cases h) (fun r b => { r with ${q(fld[0])} := b }) (fun r => ⟨_, rfl⟩) (fun r b => rfl) ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)} (by intro s y rs h; cases y <;> cases h))`,
          };
        }
        if (ts.isArrayLiteralExpression(e.left) && ts.isArrayLiteralExpression(e.right) && op === '=' &&
            e.left.elements.length === 2 && e.right.elements.length === 2 && ts.isElementAccessExpression(strip(e.left.elements[0] as ts.Expression)) &&
            pairsField((strip(e.left.elements[0] as ts.Expression) as ts.ElementAccessExpression).expression)) {
          const [t1, t2] = e.left.elements.map(x => strip(x as ts.Expression));
          const fl = pairsField((t1 as ts.ElementAccessExpression).expression)!;
          if (!ts.isElementAccessExpression(t2) || pairsField(t2.expression) !== fl) fail(e, 'destructuring assignment to two elements of one array');
          const k1 = asInt(pure((t1 as ts.ElementAccessExpression).argumentExpression, scs), t1), k2 = asInt(pure(t2.argumentExpression, scs), t2);
          const el = (fl.ty as { el: Ty }).el;
          const p1 = pairExprP(e.right.elements[0], scs), p2 = pairExprP(e.right.elements[1], scs);
          const v1 = p1 ?? obj(e.right.elements[0], scs, el), v2 = p2 ?? obj(e.right.elements[1], scs, el);
          const [i1, i2] = [(t1 as ts.ElementAccessExpression).argumentExpression, (t2 as ts.ElementAccessExpression).argumentExpression];
          const linkable = !!p1 && !!p2 && envOnlyTs(i1) && envOnlyTs(i2);
          const [a, b, c, d, a1, a2] = [nm(), nm(), nm(), nm(), nm(), nm()];
          if (!linkable) unlinkedOnly(e, 'a swap of elements of an array of pairs with new pairs or keys that read more than variables');
          return {
            model: `SM.step fun (s : State) => (${v1.model}).bind fun ${a} => (${v2.model}).bind fun ${b} => (${k1.model}).bind fun ${c} => (${k2.model}).bind fun ${d} => (upd s.«this».${q(fl.name)} ${c} ${a}).bind fun ${a1} => (upd ${a1} ${d} ${b}).map fun ${a2} => { s with «this» := { s.«this» with ${q(fl.name)} := ${a2} } }`,
            proof: linkable ? `(eff_swapP ${S} (this_${fl.name}_PW hrecv (by rw [hwr]; decide)) ${k1.proof} ${k2.proof} ${p1!.proof} ${p2!.proof} (by decide) (by decide))` : '_',
          };
        }
        if (ts.isArrayLiteralExpression(e.left) && ts.isArrayLiteralExpression(e.right) && op === '=' &&
            e.left.elements.length === 2 && e.right.elements.length === 2 && ts.isElementAccessExpression(strip(e.left.elements[0] as ts.Expression)) &&
            arrRef((strip(e.left.elements[0] as ts.Expression) as ts.ElementAccessExpression).expression, scs)?.field) {
          const [t1, t2] = e.left.elements.map(x => strip(x as ts.Expression));
          const r = arrRef((t1 as ts.ElementAccessExpression).expression, scs)!;
          if (!ts.isElementAccessExpression(t2) || thisField(t2.expression) !== r.field) fail(e, 'destructuring assignment to two elements of one array');
          const [i1, i2] = [(t1 as ts.ElementAccessExpression).argumentExpression, (t2 as ts.ElementAccessExpression).argumentExpression];
          for (const k of [i1, i2]) if (!envOnlyTs(k)) fail(k, 'a swapped key reads only variables');
          const k1 = asInt(pure(i1, scs), i1), k2 = asInt(pure(i2, scs), i2);
          const v1 = stored(e.right.elements[0], scs, { k: r.el }), v2 = stored(e.right.elements[1], scs, { k: r.el });
          const [a, b, c, d, a1, a2] = [nm(), nm(), nm(), nm(), nm(), nm()];
          return {
            model: `SM.step fun (s : State) => (${v1.model}).bind fun ${a} => (${v2.model}).bind fun ${b} => (${k1.model}).bind fun ${c} => (${k2.model}).bind fun ${d} => (upd ${r.get} ${c} ${a}).bind fun ${a1} => (upd ${a1} ${d} ${b}).map fun ${a2} => ${r.setter} s ${a2}`,
            proof: `(eff_swapA ${S} ${arrW(r)} ${k1.proof} ${k2.proof} ${v1.proof} ${v2.proof} (by decide) (by decide))`,
          };
        }
        if (ts.isElementAccessExpression(e.left) && pairsField(e.left.expression) && op === '=') {
          const fl = pairsField(e.left.expression)!;
          const k = asInt(pure(e.left.argumentExpression, scs), e.left.argumentExpression);
          const pv = pairExpr(e.right, scs);
          const v = pv ?? obj(e.right, scs, (fl.ty as { el: Ty }).el);
          const [x, y, z] = [nm(), nm(), nm()];
          if (!pv) unlinkedOnly(e, 'an assignment of a new pair to an element of an array of pairs');
          return {
            model: `SM.step fun (s : State) => (${k.model}).bind fun ${x} => (${v.model}).bind fun ${y} => (upd s.«this».${q(fl.name)} ${x} ${y}).map fun ${z} => { s with «this» := { s.«this» with ${q(fl.name)} := ${z} } }`,
            proof: pv ? `(${pv.eff ? 'eff_indexAssignPE' : 'eff_indexAssignP'} ${S} (this_${fl.name}_PW hrecv (by rw [hwr]; decide)) ${k.proof} ${pv.proof})` : '_',
          };
        }
        if (ts.isElementAccessExpression(e.left) && arrRef(e.left.expression, scs)?.field && op === '=' && hasEffects(e.left.argumentExpression)) {
          const r = arrRef(e.left.expression, scs)!;
          const k = effStored(e.left.argumentExpression, scs, { k: 'int' }, true);
          const v = effStored(e.right, scs, { k: r.el }, true);
          const z = nm();
          return {
            model: `SM.step fun (s : State) => (${k.model}).bind fun p => ((fun (s : State) => ${v.model}) p.2).bind fun p' => (upd ((fun (s : State) => ${r.get}) p'.2) p.1 p'.1).map fun ${z} => ${r.setter} p'.2 ${z}`,
            proof: `(eff_indexAssignAKE ${S} ${arrW(r)} ${k.proof} ${v.proof})`,
          };
        }
        if (ts.isElementAccessExpression(e.left) && arrRef(e.left.expression, scs)?.field && op === '=') {
          const r = arrRef(e.left.expression, scs)!;
          const k = asInt(pure(e.left.argumentExpression, scs), e.left.argumentExpression);
          const x = nm(), z = nm();
          if (hasEffects(e.right)) {
            const v = effStored(e.right, scs, { k: r.el }, true);
            return {
              model: `SM.step fun (s : State) => (${k.model}).bind fun ${x} => (${v.model}).bind fun p => (upd ((fun (s : State) => ${r.get}) p.2) ${x} p.1).map fun ${z} => ${r.setter} p.2 ${z}`,
              proof: `(eff_indexAssignAE ${S} ${arrW(r)} ${k.proof} ${v.proof})`,
            };
          }
          const v = stored(e.right, scs, { k: r.el });
          const y = nm();
          return {
            model: `SM.step fun (s : State) => (${k.model}).bind fun ${x} => (${v.model}).bind fun ${y} => (upd ${r.get} ${x} ${y}).map fun ${z} => ${r.setter} s ${z}`,
            proof: `(eff_indexAssignA ${S} ${arrW(r)} ${k.proof} ${v.proof})`,
          };
        }
        if (ts.isArrayLiteralExpression(e.left) && ts.isArrayLiteralExpression(e.right) && op === '=' &&
            e.left.elements.length === 2 && e.right.elements.length === 2) {
          const [t1, t2] = e.left.elements.map(x => strip(x as ts.Expression));
          if (!ts.isElementAccessExpression(t1) || !ts.isElementAccessExpression(t2) || !ts.isIdentifier(t1.expression) ||
              !ts.isIdentifier(t2.expression) || t1.expression.text !== t2.expression.text) fail(e, 'destructuring assignment to two elements of one array');
          const sl = find(scs, t1.expression);
          if (sl.v.ty.k !== 'arr') fail(e, 'indexing a non-array');
          for (const k of [t1.argumentExpression, t2.argumentExpression]) if (!envOnlyTs(k)) fail(k, 'a swapped key reads only variables');
          const k1 = asInt(pure(t1.argumentExpression, scs), t1), k2 = asInt(pure(t2.argumentExpression, scs), t2);
          const v1 = stored(e.right.elements[0], scs, { k: sl.v.ty.el }), v2 = stored(e.right.elements[1], scs, { k: sl.v.ty.el });
          const [a, b, c, d, a1, a2] = [nm(), nm(), nm(), nm(), nm(), nm()];
          return {
            model: `SM.step fun (s : State) => (${v1.model}).bind fun ${a} => (${v2.model}).bind fun ${b} => (${k1.model}).bind fun ${c} => (${k2.model}).bind fun ${d} => (upd s.${q(sl.v.name)} ${c} ${a}).bind fun ${a1} => (upd ${a1} ${d} ${b}).map fun ${a2} => ${upd(sl.v, a2)}`,
            proof: `(eff_swap ${S} (sl := ${slotLit(sl)}) ${inScope} rfl (by rw [hwr]; decide) ${getter(sl.v)} ${hget} ${k1.proof} ${k2.proof} ${v1.proof} ${v2.proof} (by decide) (by decide) ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
          };
        }
        if (ts.isElementAccessExpression(e.left) && nestRow(e.left.expression, scs) && op === '=') {
          const row = nestRow(e.left.expression, scs)!;
          const nt = row.sl.v.ty as { el: Ty };
          if (nt.el.k !== 'arr') fail(e, 'an assignment to an element of a row of an array of arrays of primitives');
          if (hasEffects(e.right)) fail(e.right, 'an element of an array of arrays is assigned a value without effects');
          const kj = asInt(pure(e.left.argumentExpression, scs), e.left.argumentExpression);
          const v = stored(e.right, scs, { k: (nt.el as { el: Prim }).el });
          const [x, y, z, w] = [nm(), nm(), nm(), nm()];
          return {
            model: `SM.step fun (s : State) => (${row.key.model}).bind fun ${x} => (${kj.model}).bind fun ${y} => (${v.model}).bind fun ${z} => (upd2 s.${q(row.sl.v.name)} ${x} ${y} ${z}).map fun ${w} => ${upd(row.sl.v, w)}`,
            proof: `(eff_index2_assign ${S} (sl := ${slotLit(row.sl)}) ${inScope} rfl (by rw [hwr]; decide) ${getter(row.sl.v)} ${hget} ${row.key.proof} ${kj.proof} ${v.proof} ${setter(row.sl.v)} (fun _ _ => rfl) ${hother(row.sl.v)} (by intro s y fs h; cases y <;> cases h))`,
          };
        }
        if (ts.isElementAccessExpression(e.left) && ts.isIdentifier(e.left.expression) && op === '=') {
          const sl = find(scs, e.left.expression);
          if (sl.v.ty.k !== 'arr') fail(e, 'indexing a non-array');
          const k = asInt(pure(e.left.argumentExpression, scs), e.left.argumentExpression);
          const v = stored(e.right, scs, { k: sl.v.ty.el });
          const x = nm(), y = nm(), z = nm();
          return {
            model: `SM.step fun (s : State) => (${k.model}).bind fun ${x} => (${v.model}).bind fun ${y} => (upd s.${q(sl.v.name)} ${x} ${y}).map fun ${z} => ${upd(sl.v, z)}`,
            proof: `(eff_index_assign ${S} (sl := ${slotLit(sl)}) ${inScope} rfl (by rw [hwr]; decide) ${getter(sl.v)} ${hget} ${k.proof} ${v.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)})`,
          };
        }
      }
      return fail(e, `unsupported expression statement ${ts.SyntaxKind[e.kind]}`);
    }
    /** `x op e` for a compound assignment `x op= e`. */
    function pureVirtual(x: ts.Identifier, op: string, r: ts.Expression, scs: Scope[], t: Ty): PE {
      const sl = find(scs, x);
      const a: PE = { kind: sl.v.ty.k as Kind, model: `some s.${q(sl.v.name)}`, proof: `(pure_var ${SCS(scs)} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget})` };
      const b = pure(r, scs);
      const y = nm(), z = nm();
      if (['+', '-', '*'].includes(op) && a.kind === 'int' && b.kind === 'int') {
        const g = { '+': 'iadd', '-': 'isub', '*': 'imul' }[op]!;
        return { kind: 'int', model: `(${a.model}).bind fun ${y} => (${b.model}).bind fun ${z} => ${g} ${y} ${z}`, proof: `(pure_${g} ${a.proof} ${b.proof})` };
      }
      if ((op === '>>' || op === '>>>') && a.kind === 'int' && ts.isNumericLiteral(r) && r.text === '1') {
        const g = op === '>>>' ? 'iushr1' : 'isar1';
        return { kind: 'int', model: `(${a.model}).bind ${g}`, proof: `(pure_${g} ${a.proof} (n := ${numberLit(1)}) (by decide))` };
      }
      if (op === '+' && a.kind === 'str' && b.kind === 'str') {
        return { kind: 'str', model: `(${a.model}).bind fun ${y} => (${b.model}).map fun ${z} => ${y} ++ ${z}`, proof: `(pure_sconcat ${a.proof} ${b.proof})`, bq: `binQ_sconcat` };
      }
      if (['+', '-', '*', '/'].includes(op) && t.k === 'num') {
        numeric(b, r);
        const g = { '+': 'Number.add', '-': 'Number.sub', '*': 'Number.mul', '/': 'Number.div' }[op]!;
        const h = { '+': 'binaryQ_add', '-': 'binaryQ_sub', '*': 'binaryQ_mul', '/': 'binaryQ_div' }[op]!;
        const tag = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' }[op]!;
        return { kind: 'num', model: `(${a.model}).bind fun ${y} => (${b.model}).bind fun ${z} => some (${g} (Numeric.toNum ${y}) (Numeric.toNum ${z}))`, proof: `(pure_narith ${a.proof} ${b.proof} .${tag} ${g} ${h} (by simp))` };
      }
      return fail(r, `unsupported compound assignment ${op}=`);
    }

    /** Lexical declarations of a statement list, as a scope of uninitialized slots. */
    function lexical(sts: readonly ts.Statement[]): Scope {
      const sc: Scope = [];
      for (const st of sts) {
        if (ts.isVariableStatement(st)) {
          const mutable = !!(st.declarationList.flags & ts.NodeFlags.Let);
          for (const d of st.declarationList.declarations) {
            const names = ts.isArrayBindingPattern(d.name) ? d.name.elements.map(e => ((e as ts.BindingElement).name as ts.Identifier).text) : [(d.name as ts.Identifier).text];
            for (const n of names) sc.push({ v: V(n)!, mutable, init: false });
          }
        }
        if (ts.isFunctionDeclaration(st) || ts.isClassDeclaration(st)) fail(st, 'nested declarations are not supported');
      }
      return sc;
    }
    const initHead = (scs: Scope[], v: Var): Scope[] => [scs[0].map(sl => sl.v === v ? { ...sl, init: true } : sl), ...scs.slice(1)];

    /** The abrupt-completion predicate of a statement list and its proof from a statement's. */
    type ListA = { lit: (scs: Scope[]) => string; mono: (scs: Scope[]) => string };
    const blockA: ListA = { lit: scs => `(fun (x : List (Scope Var)) => ∃ sc', x = sc' :: ${scsLit(scs.slice(1))})`, mono: scs => `(fun x (h : x = ${scsLit(scs)}) => ⟨_, h⟩)` };
    function stmts(sts: readonly ts.Statement[], scs: Scope[], A: ListA = blockA): SE {
      if (sts.length === 0) return { model: 'SM.skip', proof: `(sims_nil (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}) _)`, after: scs };
      const [first, ...rest] = sts;
      const h = stmt(first, scs, A);
      const t = stmts(rest, h.after, A);
      return { model: `SM.seq\n${indent(`(${h.model})\n(${t.model})`)}`, proof: `(sims_cons (scs₁ := ${scsLit(h.after)})\n${indent(`${h.proof}\n${t.proof}`)})`, after: t.after };
    }
    /** A statement; in a list, `listA` is the list's abrupt-completion predicate. */
    function stmt(st: ts.Statement, scs: Scope[], listA?: ListA): SE {
      const result = statement(st, scs, listA);
      statementModels.set(st, result.model);
      return result;
    }
    function statement(st: ts.Statement, scs: Scope[], listA?: ListA): SE {
      const S = SCS(scs);
      const mono = (p: string) => listA ? `(Sim.mono ${p} ${listA.mono(scs)})` : p;
      const A = listA ? listA.lit(scs) : `(· = ${scsLit(scs)})`;
      if (ts.isVariableStatement(st)) {
        const decls = st.declarationList.declarations;
        const kind = st.declarationList.flags & ts.NodeFlags.Let ? '.let' : '.const';
        const declS = `(σ := State) (scs := ${scsLit(scs.slice(1))})`;
        if (decls.length > 1) {
          let cur = scs;
          const parts: { model: string; proof: string; v: Var }[] = [];
          for (const d of decls) {
            const v = V((d.name as ts.Identifier).text)!;
            if (isObj(v.ty)) fail(d, 'a declaration list declares scalars');
            if (hasEffects(d.initializer!)) fail(d, 'a call in a declaration list');
            const sl = cur[0].find(sl => sl.v === v)!;
            const e = stored(d.initializer!, cur, v.ty);
            parts.push({ model: e.model, proof: `(simDecls_cons (σ := State) (scs := ${scsLit(scs.slice(1))}) (kind := ${kind}) (by decide) (sc := ${scopeLit(cur[0])}) (sl := ${slotLit(sl)}) (by decide) rfl\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn}`, v });
            cur = initHead(cur, v);
          }
          const model = parts.reduceRight((acc, p) => { const x = nm(); return `(${p.model}).bind fun ${x} => let s := ${setter(p.v)} s ${x}; ${acc}`; }, 'some s');
          const proof = parts.reduceRight((acc, p) => `${p.proof}\n  ${acc})`, `(simDecls_nil (σ := State) (Δ := Δ) (scs := ${scsLit(scs.slice(1))}) (kind := ${kind}) (sc := ${scopeLit(cur[0])}))`);
          return { model: `SM.step fun (s : State) => ${model}`, proof: `(sim_decls (ρ := R) ${proof}\n  ${A})`, after: cur };
        }
        const d = decls[0];
        if (ts.isArrayBindingPattern(d.name) && !(d.name.elements[1] as ts.BindingElement).dotDotDotToken) {
          const [x, y] = d.name.elements.map(e => V(((e as ts.BindingElement).name as ts.Identifier).text)!);
          const pe = pairExprP(d.initializer!, scs) ?? fail(d.initializer!, 'a destructured [x, y] is a pair variable or an element of an array of pairs');
          const sx = scs[0].find(sl => sl.v === x)!, sy = scs[0].find(sl => sl.v === y)!;
          const toS = (v: Var) => ({ num: '.num', bool: '.bool', str: '.str' } as { [k: string]: string })[v.ty.k];
          return {
            model: `SM.step fun (s : State) => (${pe.model}).map fun p => ${setter(y)} (${setter(x)} s p.1) p.2`,
            proof: `(sim_declPair ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sx := ${slotLit(sx)}) (sy := ${slotLit(sy)}) (by decide) (by decide) rfl rfl (by decide)\n  ${pe.proof}\n  ${toS(x)} (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) ${setter(x)} (fun _ _ => rfl) ${hother(x)}\n  ${toS(y)} (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) ${setter(y)} (fun _ _ => rfl) ${hother(y)} ${noFn} ${A})`,
            after: initHead(initHead(scs, x), y),
          };
        }
        if (ts.isArrayBindingPattern(d.name)) {
          const [h, t] = d.name.elements.map(e => V(((e as ts.BindingElement).name as ts.Identifier).text)!);
          const xs = strip(d.initializer!);
          if (!ts.isIdentifier(xs)) fail(d.initializer!, 'a destructured array is a variable');
          const sa = find(scs, xs);
          const sh = scs[0].find(sl => sl.v === h)!, stl = scs[0].find(sl => sl.v === t)!;
          const el = (t.ty as { el: Prim }).el;
          const toS = { num: '.num', bool: '.bool', str: '.str' }[el];
          return {
            model: `SM.step fun (s : State) => (headTail s.${q(sa.v.name)}).map fun p => ${setter(t)} (${setter(h)} s p.1) p.2`,
            proof: `(sim_declHeadTail ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sh := ${slotLit(sh)}) (stl := ${slotLit(stl)}) (by decide) (by decide) rfl rfl (by decide) (sa := ${slotLit(sa)}) ${inScope} rfl ${getter(sa.v)} ${hget}\n  ${toS} (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) ${setter(h)} (fun _ _ => rfl) ${hother(h)} ${setter(t)} (fun _ _ => rfl) ${hother(t)} (by rw [hpins]; decide) (by rw [hfv]; decide) ${A})`,
            after: initHead(initHead(scs, h), t),
          };
        }
        const v = V((d.name as ts.Identifier).text)!;
        const sl = scs[0].find(sl => sl.v === v);
        if (!sl) fail(d, 'a declaration outside its scope');
        if (v.ty.k === 'nest') {
          const outer = fillOf(d.initializer!);
          const row = outer?.map && fillOf(outer.map);
          if (!outer?.map || !row || row.map || v.ty.el.k !== 'arr') fail(d, 'an array of arrays is new Array(n).fill(v).map(() => new Array(m).fill(w))');
          const el = (v.ty.el as { el: Prim }).el;
          const n = asInt(pure(outer!.length, scs), outer!.length), v0 = pure(outer!.value, scs);
          if (v0.kind.endsWith('U')) fail(outer!.value, 'the filled value is defined');
          const m = asInt(pure(row!.length, scs), row!.length), w = stored(row!.value, scs, { k: el });
          const [a, b, c, e2] = [nm(), nm(), nm(), nm()];
          return {
            model: `SM.step fun (s : State) => ((${n.model}).bind fun ${a} => (${v0.model}).bind fun _ => (${m.model}).bind fun ${b} => (${w.model}).bind fun ${c} => fill2 ${a} ${b} ${c}).map fun ${e2} => ${upd(v, e2)}`,
            proof: `(sim_declNest ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  (simNest_fillMap henv.${q('Array_env')} (by decide) ${outer!.isNew} ${row!.isNew} ${n.proof} ${v0.proof} (fun _ _ h => by cases h) ${m.proof} ${w.proof})\n  (by rw [hpins]; decide) (by rw [hfv]; decide) (fun a st l => Nested.frozenAt_prims st l a) ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
            after: initHead(scs, v),
          };
        }
        if (v.ty.k === 'tuple' && sharedPairs.has(v.name)) {
          const pe = pairExprP(d.initializer!, scs) ?? fail(d.initializer!, 'a pair variable shares a pair variable or an element of an array of pairs');
          return {
            model: `SM.step fun (s : State) => (${pe.model}).map (${setter(v)} s)`,
            proof: `(sim_declPairShared ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${pe.proof}\n  (by rw [hfv]; decide) (by rw [hwr]; decide) (by rw [hpins]; decide) ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
            after: initHead(scs, v),
          };
        }
        if (v.ty.k === 'cls' && ts.isNewExpression(strip(d.initializer!)) && !unlinkedUnits.has(name)) {
          const ne = newInst(strip(d.initializer!) as ts.NewExpression, scs);
          return {
            model: `SM.step fun (s : State) => (${ne.model}).map (${setter(v)} s)`,
            proof: `(sim_declNew ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${ne.proof}\n  (by rw [hprotos]; simp) (by rw [hpins]; decide) (by rw [hfv]; decide) ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
            after: initHead(scs, v),
          };
        }
        if (isObj(v.ty)) {
          const o = obj(d.initializer!, scs, v.ty);
          if (o.weak && written.has(v.name)) fail(d, `${v.name} may alias an argument; the function writes it`);
          return {
            model: `SM.step fun (s : State) => (${o.model}).map (${setter(v)} s)`,
            proof: `(sim_declObj ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${o.proof}\n  ${o.weak ? '(fun _ => by rw [hwr]; decide)' : '(fun h => by cases h)'} (by rw [hpins]; decide) (by rw [hfv]; decide) ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
            after: initHead(scs, v),
          };
        }
        if (hasEffects(d.initializer!)) {
          const c = effE(d.initializer!, scs, v.ty, false);
          return {
            model: `SM.step fun (s : State) => (${c.model}).map fun p => ${setter(v)} p.2 p.1`,
            proof: `(simE_decl ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${c.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
            after: initHead(scs, v),
          };
        }
        const e = stored(d.initializer!, scs, v.ty);
        const x = nm();
        return {
          model: `SM.step fun (s : State) => (${e.model}).map fun ${x} => ${upd(v, x)}`,
          proof: `(sim_decl ${declS} (ρ := R) (kind := ${kind}) (by decide) (sc := ${scopeLit(scs[0])}) (sl := ${slotLit(sl!)}) (by decide) rfl\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn} ${A})`,
          after: initHead(scs, v),
        };
      }
      if (ts.isExpressionStatement(st)) {
        const ex = strip(st.expression);
        if (unitCall(ex)) {
          const c = call(ex, scs, 'stmt', false);
          return { model: `SM.step fun (s : State) => ${c.model}`, proof: c.judge(A), after: scs };
        }
        if (ts.isBinaryExpression(ex) && ex.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(ex.left) && hasEffects(ex.right)) {
          const sl = find(scs, ex.left);
          if (isObj(sl.v.ty)) fail(ex, 'assignment to an object variable');
          if (!sl.mutable) fail(ex, 'assignment to a constant');
          const c = effE(ex.right, scs, sl.v.ty, false);
          return {
            model: `SM.step fun (s : State) => (${c.model}).map fun p => ${setter(sl.v)} p.2 p.1`,
            proof: `(effE_assign ${S} (ρ := R) (sl := ${slotLit(sl)}) ${inScope} rfl rfl ${c.proof} ${setter(sl.v)} (fun _ _ => rfl) ${hother(sl.v)} ${noFn} ${A})`,
            after: scs,
          };
        }
        const eff = effect(st.expression, scs);
        return { model: eff.model, proof: `(sim_expr (ρ := R) ${eff.proof} ${A})`, after: scs };
      }
      if (ts.isThrowStatement(st)) {
        const msg = cls ? undefined : thrownMessage(st);
        // Any other thrown value, and a throw in a class's unit, leaves the modelled fragment.
        if (msg === undefined) return { model: 'SM.stuck', proof: mono(`(sim_throw ${S} (Δ := Δ) (ρ := R) (· = ${scsLit(scs)}))`), after: scs };
        if (V('Error')) fail(st, 'a variable shadows Error');
        return { model: 'SM.ret fun _ => some .throw', proof: mono(`(sim_throwError ${S} (α := ${R0}) henv.${q('Error_env')} (by decide) ${jsString(msg)})`), after: scs };
      }
      if (ts.isEmptyStatement(st)) return { model: 'SM.skip', proof: `(sim_empty (σ := State) (ρ := R) (Δ := Δ) (scs := ${scsLit(scs)}) ${A})`, after: scs };
      if (ts.isBlock(st)) {
        const sc = lexical(st.statements);
        const inner = [sc, ...scs];
        const b = stmts(st.statements, inner);
        return {
          model: b.model,
          proof: mono(`(sim_block (σ := State) (ρ := R) (Δ := Δ) (scs := ${scsLit(scs)}) ${scopeLit(sc)} (by rfl) (by rfl) (by decide) (by decide) (scN := ${scopeLit(b.after[0])})\n${indent(b.proof)})`),
          after: scs,
        };
      }
      if (ts.isIfStatement(st)) {
        const c = condOf(st.expression, scs);
        if (c.kind !== 'bool') fail(st.expression, 'a condition must be a Boolean');
        conditions.set(st, c.model);
        const t = stmt(st.thenStatement, scs);
        const C = c.simCond ? 'C' : '';
        if (st.elseStatement) {
          const e = stmt(st.elseStatement, scs);
          return { model: `SM.ite (SM.lift fun (s : State) => ${c.model})\n${indent(`(${t.model})\n(${e.model})`)}`, proof: mono(`(sim_if${C} ${c.proof}\n${indent(`${t.proof}\n${e.proof}`)})`), after: scs };
        }
        return { model: `SM.ite (SM.lift fun (s : State) => ${c.model})\n${indent(`(${t.model})\nSM.skip`)}`, proof: mono(`(sim_if_then${C} ${c.proof}\n${indent(t.proof)})`), after: scs };
      }
      if (ts.isReturnStatement(st)) {
        if (isCtor(f)) fail(st, 'a constructor returns no value');
        const rt = result.ty;
        if (rt.k === 'unit') {
          if (st.expression) fail(st, 'a function returning void returns no value');
          return { model: 'SM.ret fun _ => some ()', proof: mono(`(sim_return_unit (σ := State) (Δ := Δ) (scs := ${scsLit(scs)}))`), after: scs };
        }
        if (!st.expression) fail(st, 'a return without a value from a function with a result');
        const e = strip(st.expression);
        if (rt.k === 'pair') {
          const xs = ts.isArrayLiteralExpression(e) && e.elements.length === 2 ? e.elements.map(x => strip(x)) : fail(e, 'a pair of arrays is returned as [x, y] of array variables');
          const [sx, sy] = xs.map(x => ts.isIdentifier(x) ? find(scs, x) : fail(x, 'an element of a returned pair is an array variable'));
          for (const sl of [sx, sy]) if (!tyEq(sl.v.ty, { k: 'arr', el: rt.el })) fail(e, 'the pair holds arrays of its element type');
          return { model: `SM.ret fun (s : State) => some (s.${q(sx.v.name)}, s.${q(sy.v.name)})`, proof: mono(`(sim_return_pair ${S} (Δ := Δ) (sx := ${slotLit(sx)}) (sy := ${slotLit(sy)}) ${inScope} rfl ${inScope} rfl ${getter(sx.v)} ${getter(sy.v)} ${hget} ${hget} (by rw [hfv]; decide) (by rw [hfv]; decide))`), after: scs };
        }
        if (isObj(rt as Ty) && result.nullable) {
          if (result.throws) fail(st, 'a function that may throw returns no object or undefined');
          if (ts.isIdentifier(e) && e.text === 'undefined' && !V('undefined')) return { model: 'SM.ret fun _ => some none', proof: mono(`(sim_return_undefined ${S} (α := ${leanType(rt as Ty)}))`), after: scs };
          if (!ts.isIdentifier(e)) fail(e, 'a function returning T | undefined returns a variable or undefined');
          const sl = find(scs, e);
          if (!tyEq(sl.v.ty, rt as Ty)) fail(st, 'the returned object does not match the result type');
          return { model: `SM.ret fun s => some (some s.${q(sl.v.name)})`, proof: mono(`(sim_return_someObj ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} (by rw [hfv]; decide))`), after: scs };
        }
        if (isObj(rt as Ty)) {
          if (result.throws) fail(st, 'a function that may throw returns no object');
          if (ts.isIdentifier(e) && rt.k === 'tuple') {
            const sl = find(scs, e);
            if (!tyEq(sl.v.ty, rt as Ty)) fail(st, 'the returned pair does not match the result type');
            return { model: `SM.ret fun s => some s.${q(sl.v.name)}`, proof: mono(`(sim_return_pairVar ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget})`), after: scs };
          }
          if (ts.isIdentifier(e)) {
            const sl = find(scs, e);
            if (!tyEq(sl.v.ty, rt as Ty)) fail(st, 'the returned object does not match the result type');
            return { model: `SM.ret fun s => some s.${q(sl.v.name)}`, proof: mono(`(sim_return_obj ${S} (sl := ${slotLit(sl)}) ${inScope} rfl ${getter(sl.v)} ${hget} (by rw [hfv]; decide))`), after: scs };
          }
          const o = obj(e, scs, rt as Ty);
          return { model: `SM.ret fun (s : State) => ${o.model}`, proof: mono(`(sim_returnObj ${o.proof})`), after: scs };
        }
        if (hasEffects(e) && result.nullable && !unitCall(e) && !ts.isConditionalExpression(e)) {
          const v = effStored(e, scs, rt as Ty, false);
          return { model: `SM.retWith fun (s : State) => (${v.model}).map fun p => (some p.1, p.2)`, proof: mono(`(simE_return_some ${v.proof} some (fun _ _ _ _ h => ⟨rfl, ${rt.k === 'num' ? 'trivial' : 'h'}⟩))`), after: scs };
        }
        if (hasEffects(e)) {
          if (result.throws) fail(e, 'a function that may throw returns a value without effects');
          const c = effE(e, scs, rt, result.nullable);
          const ok = '(fun _ _ _ _ h => ⟨rfl, h⟩)';
          return { model: `SM.retWith fun (s : State) => ${c.model}`, proof: mono(`(simE_return ${c.proof} ${ok})`), after: scs };
        }
        const wrap = result.throws ? 'Thrown.ret' : 'id';
        if (result.nullable) {
          const v = nullable(e, scs);
          return { model: `SM.ret fun (s : State) => (${v.model}).map ${wrap}`, proof: mono(`(sim_return ${v.proof} ${wrap} (fun _ _ _ _ h => ⟨rfl, h⟩))`), after: scs };
        }
        const v = stored(e, scs, rt as Ty);
        return { model: `SM.ret fun (s : State) => (${v.model}).map ${wrap}`, proof: mono(`(sim_return ${v.proof} ${wrap} (fun _ _ _ _ h => ⟨rfl, h⟩))`), after: scs };
      }
      if (ts.isBreakStatement(st) || ts.isContinueStatement(st)) {
        if (st.label) fail(st, 'labels are not supported yet');
        const brk = ts.isBreakStatement(st);
        return { model: brk ? 'SM.brk none' : 'SM.cont none', proof: mono(`(${brk ? 'sim_break' : 'sim_continue'} ${S} (ρ := R) (Δ := Δ) none)`), after: scs };
      }
      if (ts.isWhileStatement(st)) {
        const c = condOf(st.expression, scs);
        if (c.kind !== 'bool') fail(st.expression, 'a condition must be a Boolean');
        const b = stmt(st.statement, scs);
        const mu = measure(st, st.expression);
        const lp = loopPieces(st, 'while', [], c.model, b.model, mu);
        return {
          model: lp ?? `SM.whileLoop [] ${mu} (SM.lift fun (s : State) => ${c.model})\n${indent(`(${b.model})`)}`,
          proof: mono(`(sim_while${c.simCond ? 'C' : ''} ${c.proof}\n${indent(b.proof)}\n  ${mu})`),
          after: scs,
        };
      }
      if (ts.isForStatement(st)) {
        if (!st.condition || !st.incrementor) fail(st, 'for loops need a condition and an update');
        if (!st.initializer) {
          const c = condOf(st.condition, scs);
          const u = effect(st.incrementor, scs);
          const b = stmt(st.statement, scs);
          const mu = measure(st, st.condition);
          const lp = loopPieces(st, 'for', [], c.model, b.model, mu, u.model);
          return {
            model: lp ?? `SM.forLoop [] ${mu} (SM.lift fun (s : State) => ${c.model})\n${indent(`(${u.model})\n(${b.model})`)}`,
            proof: mono(`(sim_for${c.simCond ? 'C' : ''} ${c.proof}\n${indent(`${u.proof}\n${b.proof}`)}\n  ${mu})`),
            after: scs,
          };
        }
        const init = st.initializer;
        if (!ts.isVariableDeclarationList(init) || !(init.flags & ts.NodeFlags.Let) || init.declarations.length !== 1) fail(init, 'for loops declare one let variable');
        const d = init.declarations[0];
        const v = V((d.name as ts.Identifier).text)!;
        if (isObj(v.ty)) fail(d, 'an object loop variable');
        const j: Slot = { v, mutable: true, init: false };
        const jI: Slot = { v, mutable: true, init: true };
        const e = stored(d.initializer!, [[j], ...scs], v.ty);
        const inner = [[jI], ...scs];
        const c = condOf(st.condition, inner);
        const u = effect(st.incrementor, inner);
        const b = stmt(st.statement, inner);
        const mu = measure(st, st.condition);
        const x = nm();
        const initModel = `SM.step fun (s : State) => (${e.model}).map fun ${x} => ${upd(v, x)}`;
        const lp = loopPieces(st, 'for', [initModel], c.model, b.model, mu, u.model);
        return {
          model: `SM.seq (${initModel})\n${indent(`(${lp ?? `SM.forLoop [] ${mu} (SM.lift fun (s : State) => ${c.model})\n${indent(`(${u.model})\n(${b.model})`)}`})`)}`,
          proof: mono(`(sim_for_let${c.simCond ? 'C' : ''} (ρ := R) (scs := ${scsLit(scs)}) (j := ${slotLit(j)}) rfl rfl (by decide) (α := ${leanType(v.ty)})\n  ${e.proof}\n  ${setter(v)} (fun _ _ => rfl) ${hother(v)} ${noFn}\n  ${c.proof}\n  ${u.proof}\n${indent(b.proof)}\n  ${mu})`),
          after: scs,
        };
      }
      if (ts.isForOfStatement(st) && ts.isVariableDeclarationList(st.initializer)) {
        // `for (const [x, y] of a[k])` over a row of an array of arrays of pairs.
        if (contracts.loops.get(st)?.invariant.length) fail(st, 'for-of loops over rows of pairs have no contracts');
        const els = (st.initializer.declarations[0].name as ts.ArrayBindingPattern).elements.map(e => V(((e as ts.BindingElement).name as ts.Identifier).text)!);
        const xa = strip(st.expression);
        const tdz: Scope = els.map(v => ({ v, mutable: true, init: false }));
        const row = ts.isElementAccessExpression(xa) ? nestRow(xa, [tdz, ...scs]) : undefined;
        if (!row) fail(st.expression, 'a for-of declaration iterates a row a[k] of an array variable');
        const sa = row!.sl;
        if (sa.v.ty.k !== 'nest' || sa.v.ty.el.k !== 'nest' || sa.v.ty.el.el.k !== 'tuple') fail(st.expression, 'a for-of declaration iterates a row of pairs');
        if (writable.includes(sa.v)) fail(st.expression, 'the array of rows is not written');
        if (inForOf) fail(st, 'nested for-of loops are not supported');
        const inner: Scope = els.map(v => ({ v, mutable: false, init: true }));
        inForOf = true;
        const b = stmt(st.statement, [inner, ...scs]);
        inForOf = false;
        const toS = (v: Var) => ({ num: '.num', bool: '.bool', str: '.str' } as { [k: string]: string })[v.ty.k];
        const ctx = `(Δ.forOfCtx ${varLit(sa.v)} l ts)`;
        const pinsList = `[${[sa.v, ...arrParams.map(sl => sl.v)].map(varLit).join(', ')}]`;
        const bodyProof = b.proof.split('(Δ := Δ)').join(`(Δ := ${ctx})`);
        const [x, y] = els;
        const k = nm();
        return {
          model: `SM.bind (SM.lift fun (s : State) => (${row!.key.model}).bind (rowKey s.${q(sa.v.name)})) fun ${k} =>\n${indent(`SM.forOf [] (fun (s : State) => s.${q(sa.v.name)}[${k}]!) (fun s p => ${setter(y)} (${setter(x)} s p.1) p.2)\n${indent(`(${b.model}) 0`)}`)}`,
          proof: mono(`(sim_forOfPairs ${SCS(scs)} (ρ := R) (sa := ${slotLit(sa)}) ${inScope} rfl ${getter(sa.v)} ${hget} (by rw [hwr]; decide) (by rw [hfv]; decide) (x := ${varLit(x)}) (y := ${varLit(y)}) (by decide)\n  ${row!.key.proof}\n  ${toS(x)} (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) ${setter(x)} (fun _ _ => rfl) ${hother(x)}\n  ${toS(y)} (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) ${setter(y)} (fun _ _ => rfl) ${hother(y)}\n  (fun l ts => by\n    have hwr : ${ctx}.writable = [${writable.map(varLit).join(', ')}] := hwr\n    have hpins : ${ctx}.pins.map Prod.fst = ${pinsList} := by simp [Fn.forOfCtx, hpins]\n    have hfv : ${ctx}.frozenVars = ${fvLit} := hfv\n${ctxEnv(ctx)}    exact\n${indent(bodyProof, 4)})\n  (fun _ h => (h : False)))`),
          after: scs,
        };
      }
      if (ts.isForOfStatement(st)) {
        if (ts.isVariableDeclarationList(st.initializer)) fail(st.initializer, 'a for-of loop assigns an enclosing let variable');
        const xi = strip(st.initializer as ts.Expression), xa = strip(st.expression);
        if (!ts.isIdentifier(xi) || !ts.isIdentifier(xa)) fail(st, 'a for-of loop assigns a variable the elements of an array variable');
        const sx = find(scs, xi), sa = find(scs, xa);
        if (sa.v.ty.k !== 'arr' || sx.v.ty.k !== sa.v.ty.el || !sx.mutable) fail(st, 'the loop variable is a mutable variable of the element type');
        if (inForOf) fail(st, 'nested for-of loops are not supported');
        inForOf = true;
        const b = stmt(st.statement, scs);
        inForOf = false;
        const toS = { num: '.num', bool: '.bool', str: '.str' }[sa.v.ty.el];
        const ctx = `(Δ.forOfCtx ${varLit(sa.v)} l ts)`;
        const pinsList = `[${[sa.v, ...arrParams.map(sl => sl.v)].map(varLit).join(', ')}]`;
        const bodyProof = b.proof.split('(Δ := Δ)').join(`(Δ := ${ctx})`);
        const lp = loopPieces(st, 'forOf', [], `s.${q(sa.v.name)}`, b.model, '', setter(sx.v));
        return {
          model: lp ?? `SM.forOf [] (fun (s : State) => s.${q(sa.v.name)}) ${setter(sx.v)}\n${indent(`(${b.model}) 0`)}`,
          proof: mono(`(sim_forOf ${S} (ρ := R) (sa := ${slotLit(sa)}) ${inScope} rfl ${getter(sa.v)} ${hget} (by rw [hfv]; decide) (sx := ${slotLit(sx)}) ${inScope} rfl rfl ${toS} (fun _ _ => rfl) (fun _ => rfl) (fun _ => trivial) ${setter(sx.v)} (fun _ _ => rfl) ${hother(sx.v)}\n  (fun l ts => by\n    have hwr : ${ctx}.writable = [${writable.map(varLit).join(', ')}] := hwr\n    have hpins : ${ctx}.pins.map Prod.fst = ${pinsList} := by simp [Fn.forOfCtx, hpins]\n    have hfv : ${ctx}.frozenVars = ${fvLit} := hfv\n${ctxEnv(ctx)}    exact\n${indent(bodyProof, 4)})\n  (fun _ h => (h : False)))`),
          after: scs,
        };
      }
      return fail(st, `unsupported statement ${ts.SyntaxKind[st.kind]}`);
    }

    // A numeric result is an integer when every returned value is one.
    if (result.ty.k === 'num' && !(ts.isArrowFunction(f) && arrows.has(f))) {
      const returns: ts.Expression[] = [];
      const leaves = (e: ts.Expression) => {
        e = strip(e);
        if (ts.isConditionalExpression(e)) { leaves(e.whenTrue); leaves(e.whenFalse); }
        else if (e.kind !== ts.SyntaxKind.NullKeyword) returns.push(e);
      };
      const collect = (n: ts.Node) => { if (ts.isReturnStatement(n) && n.expression) leaves(n.expression); ts.forEachChild(n, collect); };
      if (ts.isArrowFunction(f) && !ts.isBlock(f.body)) leaves(f.body);
      else unitRoots(f).forEach(collect);
      if (returns.length && returns.every(intExpr)) result.ty = { k: 'int' };
    }
    const resultTy = result.ty;
    const scalar = resultTy.k === 'unit' ? undefined : leanType(resultTy as Ty);
    const R0 = resultTy.k === 'unit' ? 'Unit' : result.nullable ? `(Option (${scalar}))` : scalar!;
    const R = result.throws ? `(Thrown ${R0})` : R0;
    const arrParams = params.filter(sl => isObj(sl.v.ty));
    const effParams = params.filter((sl, i) => info.writes[i]);
    /** A method's link is over its class's environment; constructors and getters have models only. */
    const isMethod = !!cls && (ts.isMethodDeclaration(f) || ts.isGetAccessorDeclaration(f));
    /** A constructor with a link: one whose body assigns the fields from the parameters. */
    const ctorAsg = cls && isCtor(f) ? ctorAssigns(cls) : undefined;
    const linkedUnit = !unlinkedUnits.has(name);
    const cLocs = cls ? classLocRaw(cls).map(q) : [];
    const cEnv = cls ? q(cls.name + '_Env') : '';
    const argObjs = params.filter(sl => isObj(sl.v.ty) && sl.v.name !== 'this');
    const baseOut = [R, ...effParams.map(sl => leanType(sl.v.ty))].join(' × ');
    const outType = info.random ? `(${baseOut}) × JS.Shallow.Rand` : baseOut;
    info.outType = outType;
    if (inferOnly) return undefined as unknown as Part;
    // The measure of a recursive function: its `@decreases` tag over its parameters, or the sum
    // of the sizes of its array parameters.
    const measureOf = (): string => {
      const tag = contracts.functions.get(f)?.decreases;
      if (!tag) {
        const arrs = params.filter(sl => sl.v.ty.k === 'arr' || sl.v.ty.k === 'recs');
        if (!arrs.length) fail(f, 'a recursive function without array parameters needs a @decreases tag');
        return arrs.map(sl => `${q(sl.v.name)}.size`).join(' + ');
      }
      const text = tag.text;
      const m = ts.createSourceFile('m.ts', text, ts.ScriptTarget.ESNext, true);
      const st = m.statements[0];
      if (!st || !ts.isExpressionStatement(st)) fail(f, 'the @decreases tag needs an expression');
      const render = (e: ts.Expression): string => {
        if (ts.isParenthesizedExpression(e)) return render(e.expression);
        if (ts.isNumericLiteral(e)) return `(${e.text} : Int)`;
        if (ts.isIdentifier(e)) { const v = V(e.text); if (!v?.param || v.ty.k !== 'int') fail(f, `the measure's ${e.text} is not an integer parameter`); return q(e.text); }
        if (ts.isPropertyAccessExpression(e) && e.name.text === 'length' && ts.isIdentifier(e.expression) && V(e.expression.text)?.param) return V(e.expression.text)?.ty.k === 'str' ? `(${q(e.expression.text)}.length : Int)` : `len ${q(e.expression.text)}`;
        if (ts.isBinaryExpression(e) && ['+', '-', '*'].includes(e.operatorToken.getText(m))) return `(${render(e.left)} ${e.operatorToken.getText(m)} ${render(e.right)})`;
        return fail(f, 'unsupported @decreases expression');
      };
      return `(${render(st.expression)}).toNat`;
    };
    const measureBody = recursive ? measureOf() : '';

    // The function scope and the model.
    const lex = lexical(unitStmts(f));
    const ctorThis: Scope = cls && isCtor(f) ? [{ v: V('this')!, mutable: true, init: true }] : [];
    const fnScope = [...params, ...ctorThis, ...lex];
    const fnA: ListA = { lit: () => `(FnA (ν := Var) ${scopeLit(params)})`, mono: scs => `(fun x (h : x = ${scsLit(scs)}) => ⟨_, h, by decide⟩)` };
    const body = stmts(ts.isArrowFunction(f) && !ts.isBlock(f.body) ? [ts.factory.createReturnStatement(f.body as ts.Expression)] : unitStmts(f), [fnScope], fnA);
    // A constructor first runs the initializers of the fields, in order.
    const prologue = cls && isCtor(f) ? cls.fields.filter(fl => fl.init).map(fl => {
      const set = (x: string, st = 's') => `{ ${st} with «this» := { ${st}.«this» with ${q(fl.name)} := ${x} } }`;
      const x = nm();
      if (isObj(fl.ty)) return `SM.step fun (s : State) => (${obj(fl.init!, [fnScope], fl.ty).model}).map fun ${x} => ${set(x)}`;
      if (hasEffects(fl.init!)) return `SM.step fun (s : State) => (${effStored(fl.init!, [fnScope], fl.ty, false).model}).map fun p => ${set('p.1', 'p.2')}`;
      return `SM.step fun (s : State) => (${stored(fl.init!, [fnScope], fl.ty).model}).map fun ${x} => ${set(x)}`;
    }) : [];
    const bodyModel = prologue.reduceRight((acc, m) => `SM.seq\n${indent(`(${m})\n(${acc})`)}`, body.model);
    const fnScs = scsLit([fnScope]), afterScs = scsLit(body.after);
    const fields = [...stateVars.map(v => `  ${q(v.name)} : ${leanType(v.ty)}`), ...(info.random ? ['  «#rand» : JS.Shallow.Rand'] : [])].join('\n');
    const lines: string[] = [];
    const pBinders = [...params.map(sl => `(${q(sl.v.name)} : ${leanType(sl.v.ty)})`), ...(info.random ? ['(«#rand» : JS.Shallow.Rand)'] : [])].join(' ');
    const pNames = argNames(info).join(' ');
    const recs = recursive ? scc.map(g => `(${q('rec_' + g)} : ${argTypes(infos.get(g)!).join(' → ')} → Option (${infos.get(g)!.outType || '_'}))`) : [];
    lines.push(`namespace ${q(name)}`);
    if (arrowInfo) {
      const capB = arrowInfo.captured.map(v => `(${q(v.name)} : ${leanType(v.ty)})`).join(' ');
      const capN = arrowInfo.captured.map(v => q(v.name)).join(' ');
      const fieldsOf = (v: Var) => isFn(v.ty)
        ? [`  ${q(v.name)} : ∃ l, lookupVar st E ${str(v.name)} = some (.object l) ∧ Callback st [] l ${q(v.name)}`]
        : v.ty.k === 'arr' ? [`  ${q(v.name)} : ∃ l, lookupVar st E ${str(v.name)} = some (.object l) ∧ DenseArray st l (${q(v.name)}.toList.map Enc.enc)`]
        : [`  ${q(v.name + '_var')} : lookupVar st E ${str(v.name)} = some (Enc.enc ${q(v.name)})`, `  ${q(v.name + '_ok')} : Enc.ok ${q(v.name)}`];
      const kept = (v: Var) => isFn(v.ty) ? [`h.${q(v.name)}.elim fun l ⟨hl, hc⟩ => ⟨l, (lookupVar_extends hx hE _).trans hl, hc.later (KeepsBut.of_extends hx)⟩`]
        : v.ty.k === 'arr' ? [`h.${q(v.name)}.elim fun l ⟨hl, hd⟩ => ⟨l, (lookupVar_extends hx hE _).trans hl, hd.kept hx.kept⟩`]
        : [`(lookupVar_extends hx hE _).trans h.${q(v.name + '_var')}`, `h.${q(v.name + '_ok')}`];
      const af = f as ts.ArrowFunction;
      lines.push(`\n/-- The arrow function. -/\ndef stmts : List Stmt := [.return (some ${deep(af.body as ts.Expression)})]\n\ndef «fn» : JS.Function := .mk none [${af.parameters.map(p => `.ident ${str((p.name as ts.Identifier).text)}`).join(', ')}] none stmts .arrow`);
      lines.push(`\n/-- The variables the arrow function captures, as the records of its closure's environment \`E\` hold them in \`st\`. -/\nstructure Captured ${capB} (st : JS.State) (E : EnvLoc) : Prop where\n${arrowInfo.captured.flatMap(fieldsOf).join('\n')}`);
      lines.push(`\ntheorem Captured.extend ${implicit(capB)} {st st' : JS.State} {E : EnvLoc} (h : Captured ${capN} st E) (hE : E < st.envs.size)\n    (hx : Extends st st') : Captured ${capN} st' E :=\n  ⟨${arrowInfo.captured.flatMap(kept).join(',\n    ')}⟩`);
    }
    lines.push(`\ninductive Var where\n${all.map(v => `  | ${q(v.name)}`).join('\n')}\n  deriving DecidableEq`);
    lines.push(`\ninstance : VarNames Var := ⟨${all.length ? `fun\n${all.map(v => `  | .${q(v.name)} => ${str(v.name)}`).join('\n')}` : 'fun v => nomatch v'}⟩`);
    lines.push(`\nstructure State where\n${fields}`);
    lines.push(`\ninstance : Vars State Var := ⟨${all.length ? `fun s v => match v with\n${all.map(v => `  | .${q(v.name)} => ${sval(v.ty, `s.${q(v.name)}`)}`).join('\n')}` : '(fun _ v => nomatch v)'},\n  ${info.random ? 'fun s => some s.«#rand»' : 'fun _ => none'}⟩`);
    for (const v of stateVars) {
      lines.push(`\n@[ts_model] def set_${v.name} (s : State) (a : ${leanType(v.ty)}) : State := { s with ${q(v.name)} := a }`);
      lines.push(`theorem set_${v.name}_other (s : State) (a : ${leanType(v.ty)}) (y : Var) (hy : y ≠ .${q(v.name)}) :\n    Vars.val (set_${v.name} s a) y = Vars.val s y := by\n  cases y <;> first | rfl | exact absurd rfl hy`);
    }
    if (cls && vars.has('this')) for (const fl of cls.fields) lines.push(`\n@[ts_model] def set_this_${fl.name} (s : State) (a : ${leanType(fl.ty)}) : State := { s with «this» := { s.«this» with ${q(fl.name)} := a } }`);
    if (cls && vars.has('this')) lines.push(`\n@[simp] theorem val_this (s : State) : Vars.val s .«this» = .inst (${q(cls.name + '_inst')} s.«this») := rfl`);
    // The array fields of the receiver, as the body reads and writes them.
    if (cls && vars.has('this')) cls.fields.forEach((fl, i) => {
      const setF = `(fun (s : State) a => { s with «this» := { s.«this» with ${q(fl.name)} := a } })`;
      if (fl.ty.k === 'int' || fl.ty.k === 'num' || fl.ty.k === 'bool' || fl.ty.k === 'str') lines.push(`\ntheorem this_${fl.name}_W {Δ : Fn Var} {scs : List (Scope Var)} {ρ : Type} (h : RecvAt Δ .«this») (hwr : .«this» ∈ Δ.writable)\n    {e : Expr} {f : State → Option ${leanType(fl.ty)}} (he : SimPure Δ scs e f) :\n    SimEff (ρ := ρ) Δ scs (.assign none (.member .this ${str(fl.name)}) e) (SM.step fun (s : State) => (f s).map (${setF} s)) :=\n  eff_thisScalar h hwr (fun (s : State) => ${q(cls.name + '_inst')} s.«this») (fun _ => rfl) ${i} ${str(fl.name)} (fun (s : State) => s.«this».${q(fl.name)}) (fun _ => rfl) ${setF} (fun _ _ => rfl) (fun s a y hy => by cases y <;> first | rfl | exact absurd rfl hy) (fun _ _ => rfl) (fun s y rs h => by cases y <;> cases h) he`);
      if (fl.ty.k === 'int' || fl.ty.k === 'num' || fl.ty.k === 'bool' || fl.ty.k === 'str') lines.push(`\ntheorem this_${fl.name}_P {Δ : Fn Var} {scs : List (Scope Var)} (h : RecvAt Δ .«this») :\n    SimPure Δ scs (.member .this ${str(fl.name)}) (fun (s : State) => some s.«this».${q(fl.name)}) :=\n  pure_thisScalar h (fun (s : State) => ${q(cls.name + '_inst')} s.«this») (fun _ => rfl) ${i} ${str(fl.name)} (fun (s : State) => s.«this».${q(fl.name)}) (fun _ => rfl)`);
      if (fl.ty.k === 'nest' && fl.ty.el.k === 'tuple') {
        const fieldsP = `(fun (s : State) => ${q(cls.name + '_inst')} s.«this») (fun _ => rfl) ${i} ${str(fl.name)} (fun (s : State) => s.«this».${q(fl.name)}) (fun _ => rfl)`;
        lines.push(`\ntheorem this_${fl.name}_PR {Δ : Fn Var} {scs : List (Scope Var)} (h : RecvAt Δ .«this») :\n    PairsR Δ scs (.member .this ${str(fl.name)}) (fun (s : State) => s.«this».${q(fl.name)}) :=\n  PairsR.this h ${fieldsP}`);
        lines.push(`\ntheorem this_${fl.name}_PW {Δ : Fn Var} {scs : List (Scope Var)} (h : RecvAt Δ .«this») (hwr : .«this» ∈ Δ.writable) :\n    PairsW Δ scs (.member .this ${str(fl.name)}) (fun (s : State) => s.«this».${q(fl.name)}) set_this_${fl.name} :=\n  PairsW.this h hwr ${fieldsP} set_this_${fl.name} (fun _ _ => rfl) (fun s a y hy => by cases y <;> first | rfl | exact absurd rfl hy) (fun _ _ => rfl)`);
      }
      if (fl.ty.k !== 'arr') return;
      const fields = `(fun (s : State) => ${q(cls.name + '_inst')} s.«this») (fun _ => rfl) ${i} ${str(fl.name)} (fun (s : State) => s.«this».${q(fl.name)}) (fun _ => rfl)`;
      lines.push(`\ntheorem this_${fl.name}_R {Δ : Fn Var} {scs : List (Scope Var)} (h : RecvAt Δ .«this») :\n    ArrR Δ scs (.member .this ${str(fl.name)}) (fun (s : State) => s.«this».${q(fl.name)}) :=\n  ArrR.this h ${fields}`);
      lines.push(`\ntheorem this_${fl.name}_W {Δ : Fn Var} {scs : List (Scope Var)} (h : RecvAt Δ .«this») (hwr : .«this» ∈ Δ.writable) :\n    ArrW Δ scs (.member .this ${str(fl.name)}) (fun (s : State) => s.«this».${q(fl.name)}) set_this_${fl.name} :=\n  ArrW.this h hwr ${fields} set_this_${fl.name} (fun _ _ => rfl) (fun s a y hy => by cases y <;> first | rfl | exact absurd rfl hy) (fun _ _ => rfl)`);
    });
    lines.push(`\nabbrev R := ${R}`);
    // What a call does when the model gives `r`.
    const rr = info.random ? 'r.1' : 'r';
    const component = (i: number) => i === 0 ? (effParams.length ? `${rr}.1` : rr) : `${rr}${'.2'.repeat(i)}${i === effParams.length ? '' : '.1'}`;
    const ownedList = `[${effParams.map((sl, i) => `(${q(sl.v.name + 'L')}, ${sval(sl.v.ty, component(i + 1))})`).join(', ')}]`;
    const objLocList = `[${[...arrParams, ...fnParams].map(sl => q(sl.v.name + 'L')).join(', ')}]`;
    const retPred = resultTy.k === 'unit' ? '(fun v _ => v = .undefined ∧ True)' : `(fun v st' => Ret.rel s ${objLocList} ${component(0)} v st')`;
    const thrPred = result.throws ? `(${component(0)} = .throw)` : 'False';
    if (params.some(sl => sl.v.ty.k === 'nest') && effParams.length) fail(f, 'a function writing an array parameter takes no array of arrays');
    const specHyps: string[] = [], specHypNames: string[] = [], args: string[] = [];
    if (fnParams.length && effParams.length) fail(f, 'a function with callback parameters writes no parameter');
    /** The locations of the object and callback parameters. */
    const locParams = [...arrParams, ...fnParams];
    /** The object arguments of a method, other than its receiver. */
    const objArgs = locParams.filter(sl => sl.v.name !== 'this');
    for (const sl of params) {
      const x = q(sl.v.name);
      if (sl.v.name === 'this') continue;
      if (isFn(sl.v.ty)) {
        specHyps.push(`Callback s [] ${q(sl.v.name + 'L')} ${x}`, `realm.objs.size ≤ ${q(sl.v.name + 'L')}`);
        specHypNames.push(q('h' + sl.v.name), q('h' + sl.v.name + '_own'));
        args.push(`.object ${q(sl.v.name + 'L')}`);
      } else if (sl.v.ty.k === 'cls') {
        specHyps.push(`InstAt s realm ${q(sl.v.name + 'L')} ${q(sl.v.ty.name + '_proto')} (${q(sl.v.ty.name + '_inst')} ${x})`);
        specHypNames.push(q('h' + sl.v.name));
        args.push(`.object ${q(sl.v.name + 'L')}`);
      } else if (sl.v.ty.k === 'nest') {
        // An array of arrays: its arrays, also those inside it, are allocated after the realm.
        specHyps.push(`(${sval(sl.v.ty, x)}).Holds s ${q(sl.v.name + 'L')}`, `realm.objs.size ≤ ${q(sl.v.name + 'L')}`,
          `(∀ m ∈ (${sval(sl.v.ty, x)}).inner s ${q(sl.v.name + 'L')}, realm.objs.size ≤ m)`);
        specHypNames.push(q('h' + sl.v.name), q('h' + sl.v.name + '_own'), q('h' + sl.v.name + '_inner'));
        if (hasPairs(sl.v.ty)) {
          // Its pairs, which the caller lends, are allocated after the realm.
          specHyps.push(`(∀ m ∈ (${sval(sl.v.ty, x)}).frozen s ${q(sl.v.name + 'L')}, realm.objs.size ≤ m)`);
          specHypNames.push(q('h' + sl.v.name + '_frozen'));
        }
        args.push(`.object ${q(sl.v.name + 'L')}`);
      } else if (isObj(sl.v.ty)) {
        specHyps.push(`(Shape.toS ${x}).Holds s ${q(sl.v.name + 'L')}`, `realm.objs.size ≤ ${q(sl.v.name + 'L')}`);
        specHypNames.push(q('h' + sl.v.name), q('h' + sl.v.name + '_own'));
        if (isMethod) {
          // A pair argument of a method: neither the receiver nor one of its object fields.
          specHyps.push(`${q(sl.v.name + 'L')} ≠ «thisL»`, `${q(sl.v.name + 'L')} ∉ (SVal.inst (${q(cls!.name + '_inst')} «this»)).fieldLocs s «thisL»`);
          specHypNames.push(q('h' + sl.v.name + '_this'), q('h' + sl.v.name + '_field'));
        }
        args.push(`.object ${q(sl.v.name + 'L')}`);
      } else if (sl.v.ty.k === 'int') {
        specHyps.push(`${x}.natAbs ≤ 2^53`);
        specHypNames.push(q('h' + sl.v.name));
        args.push(`.number (.ofInt ${x})`);
      } else args.push(sl.v.ty.k === 'bool' ? `.bool ${x}` : sl.v.ty.k === 'str' ? `.string ${x}` : `.number ${x}`);
    }
    const distinctPairs: [Slot, Slot, string][] = [];
    if (isMethod && linkedUnit && argObjs.some(sl => sl.v.ty.k !== 'tuple')) fail(f, 'a method takes no object arguments other than pairs');
    // The object arguments, other than a method's receiver, that are written or distinct from one
    // that is.
    const distinctArgs = arrParams.filter(sl => sl.v.name !== 'this');
    for (let a = 0; a < distinctArgs.length; a++) for (let b = a + 1; b < distinctArgs.length; b++) {
      if (!written.has(distinctArgs[a].v.name) && !written.has(distinctArgs[b].v.name)) continue;
      const h = q('h' + distinctArgs[a].v.name + '_' + distinctArgs[b].v.name);
      specHyps.push(`${q(distinctArgs[a].v.name + 'L')} ≠ ${q(distinctArgs[b].v.name + 'L')}`);
      distinctPairs.push([distinctArgs[a], distinctArgs[b], h]);
    }
    specHypNames.push(...distinctPairs.map(p => p[2]));
    if (info.random) {
      specHyps.push('s.host.randomOracle = «#rand».oracle', 's.host.randomCursor = «#rand».cursor');
      specHypNames.push('hro', 'hrc');
    }
    if (isMethod && linkedUnit) lines.push(`\n/-- A call of \`${name}\` on an instance at \`thisL\`, from a world with the class's environment, does what the model's
outcome \`r\` says: it returns the encoding of the result${effParams.length ? ` and leaves the final contents of ${effParams.map(sl => `\`${sl.v.name}\``).join(', ')}` : ''}. -/
def Spec (realm : JS.State) (menv : EnvLoc) ${cLocs.map(l => `(${l} : Loc)`).join(' ')} ${pBinders} (r : ${outType}) : Prop :=
  ∀ (s : JS.State) («thisL» : Loc)${objArgs.map(sl => ` (${q(sl.v.name + 'L')} : Loc)`).join('')}, World s → World realm → Extends realm s → ${cEnv} s menv realm ${cLocs.join(' ')} →
    InstAt s realm «thisL» ${q(cls!.name + '_proto')} (${q(cls!.name + '_inst')} «this») → ${[...specHyps, ''].join(' → ')}Total (callFunction · (.object ${q(name + '_fn')}) (.object «thisL») [${args.join(', ')}])
      (CallPost s realm ${ownedList} («thisL» :: ${objArgs.map(sl => `${q(sl.v.name + 'L')} :: `).join('')}(SVal.inst (${q(cls!.name + '_inst')} «this»)).frozen s «thisL») ${retPred} False ${info.random ? '(r.2.host s.host)' : 's.host'}) s`);
    const ctorLocs = cls ? [q(cls.name + '_ctor'), q(cls.name + '_cenv'), ...initLocs(cls).map(q), ...cLocs] : [];
    if (ctorAsg) lines.push(`\n/-- \`new ${cls!.name}(...)\`, from a world that extends the realm with the class's constructor and environment, returns a new instance whose fields are the model's \`r\`. -/
def Spec (realm : JS.State) ${ctorLocs.map(l => `(${l} : Loc)`).join(' ')} ${pBinders} (r : ${q(cls!.name)}) : Prop :=
  ∀ (s : JS.State), World s → World realm → Extends realm s →
    ${ctorFieldsAt(cls!, ctorAsg)} →
    ${cEnv} s ${ctorLocs[1]} realm ${cLocs.join(' ')} → ${[...specHyps, ''].join(' → ')}Total (construct · (.object ${ctorLocs[0]}) [${args.join(', ')}] (.object ${ctorLocs[0]}))
      ⟨fun v st' => ∃ l, v = .object l ∧ s.objs.size ≤ l ∧ InstAt st' realm l ${cLocs[0]} (${q(cls!.name + '_inst')} r) ∧
        (∀ m ∈ (SVal.inst (${q(cls!.name + '_inst')} r)).fieldLocs st' l, s.objs.size ≤ m) ∧
        (SVal.inst (${q(cls!.name + '_inst')} r)).frozen st' l = [] ∧ World st' ∧ Extends s st' ∧ st'.host = s.host,
        fun _ _ => False⟩ s`);
    /** The definitions of a linked constructor's field assignments, after the scopes'. */
    let ctorDefs: string | undefined;
    if (ctorAsg) {
      const cps = params;
      const scs = [fnScope];
      const S = `(σ := State) (Δ := ctorCtx s realm ${ctorLocs[0]} ${ctorLocs[1]} argsL) (scs := ${scsLit(scs)})`;
      const liveCases = cps.length
        ? `simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with ${cps.map(() => 'rfl').join(' | ')} <;> rfl`
        : 'simp at hsl';
      const steps = ctorAsg.assigns.map(({ fl, rhs }) => {
        const set = `set_this_${fl.name}`;
        const frame = `(fun s a x ⟨sl, hsl, hx, _⟩ => by subst hx; ${liveCases}) (fun _ _ => rfl)`;
        if (fl.ty.k === 'nest') return { f: `fun (s : State) => (some #[]).map (${set} s)`,
          proof: `CtorStep.emptyNest ${S} ${set} (fun _ => rfl) (fun s x ⟨sl, hsl, hx, _⟩ => by subst hx; ${liveCases}) (fun _ => rfl)` };
        if (fl.ty.k === 'arr') {
          const o = obj(rhs, scs, fl.ty);
          if (o.weak) fail(rhs, 'a constructor assigns a field a new array');
          return { f: `fun (s : State) => (${o.model}).map (${set} s)`,
            proof: `CtorStep.ofObj ${S} (g := fun (s : State) => ${o.model}) ${o.proof} (fun _ => trivial) (fun _ _ _ h => ⟨h, rfl⟩) ${set} (fun _ _ => rfl) ${frame}` };
        }
        const v = stored(rhs, scs, fl.ty);
        return { f: `fun (s : State) => (${v.model}).map (${set} s)`,
          proof: `CtorStep.ofPure ${S} (g := fun (s : State) => ${v.model}) ${v.proof} ${set} (fun _ _ => rfl) ${frame}` };
      });
      const isteps = ctorAsg.inits.map(({ fl }) => {
        const set = `set_this_${fl.name}`;
        const m = isObj(fl.ty) ? obj(fl.init!, [fnScope], fl.ty).model : stored(fl.init!, [fnScope], fl.ty).model;
        return `fun (s : State) => (${m}).map (${set} s)`;
      });
      const iproofs = isteps.map(t => `fun s s' h => by simp${t.includes('arrayOf') ? ' [JS.Shallow.arrayOf]' : ''} at h; subst h; exact ⟨fun x ⟨sl, hsl, hx, _⟩ => by subst hx; ${liveCases}, rfl, rfl⟩`);
      ctorDefs = (`\n/-- The steps of the constructor's model for the fields with initializers. -/
def initSteps : List (State → Option State) :=
  [${isteps.join(',\n   ')}]

theorem initSteps_ok : InitSteps [(${scopeLit(cps)} : Scope Var)] (fun (s : State) => ${q(cls!.name + '_inst')} s.«this») 0
    [${ctorAsg.inits.map(i => `(${str(i.fl.name)}, ${i.sval})`).join(', ')}] initSteps :=
  ${iproofs.reduceRight((acc, t) => `⟨${t},\n   ${acc}⟩`, 'trivial')}

/-- The field assignments of the constructor's body with the steps of its model. -/
def fieldSteps : List (String × Expr × (State → Option State)) :=
  [${ctorAsg.assigns.map(({ fl }, j) => `(${str(fl.name)}, fieldAssignExpr (stmts[${j}]!), ${steps[j].f})`).join(',\n   ')}]

theorem scalars : ∀ (s : State) x, Live [(${scopeLit(cps)} : Scope Var)] x → (Vars.val s x).isObj = false :=
  ${cps.length ? `fun s x ⟨sl, hsl, hx, _⟩ => by subst hx; ${liveCases}` : 'fun s x ⟨sl, hsl, _⟩ => by simp at hsl'}

theorem oks ${pBinders} ${params.filter(sl => sl.v.ty.k === 'int').map(sl => `(${q('h' + sl.v.name)} : ${q(sl.v.name)}.natAbs ≤ 2^53)`).join(' ')} :
    ∀ sl ∈ (${scopeLit(cps)} : Scope Var), (Vars.val (⟨${stateVars.map(v => v.param ? q(v.name) : zero(v.ty)).join(', ')}⟩ : State) sl.var).Ok :=
  ${cps.length ? `by intro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with ${cps.map(() => 'rfl').join(' | ')} <;> first | trivial${cps.filter(sl => sl.v.ty.k === 'int').map(sl => ` | exact ${q('h' + sl.v.name)}`).join('')}` : 'fun sl hsl => by cases hsl'}

theorem steps {s realm : JS.State} ${[ctorLocs[0], ctorLocs[1], ...cLocs].map(l => `{${l} : Loc}`).join(' ')} {argsL : Loc} (henv : ${cEnv} s ${ctorLocs[1]} realm ${cLocs.join(' ')}) :
    CtorSteps (ctorCtx s realm ${ctorLocs[0]} ${ctorLocs[1]} argsL) [(${scopeLit(cps)} : Scope Var)] (fun (s : State) => ${q(cls!.name + '_inst')} s.«this») ${ctorAsg.inits.length} fieldSteps :=
  ${steps.reduceRight((acc, t) => `⟨${t.proof},\n   ${acc}⟩`, 'trivial')}`);
    }
    if (!cls && linkedUnit && !arrowInfo) lines.push(`\n/-- A call of \`${name}\`, from a world with the module's environment, does what the model's
outcome \`r\` says: it returns the encoding of the result${effParams.length ? ` and leaves the final contents of ${effParams.map(sl => `\`${sl.v.name}\``).join(', ')}` : ''}. -/
def Spec (realm : JS.State) (menv : EnvLoc) ${locs} ${pBinders} (r : ${outType}) : Prop :=
  ∀ (s : JS.State) ${locParams.map(sl => `(${q(sl.v.name + 'L')} : Loc)`).join(' ')}, World s → World realm → Extends realm s → ${env} s menv realm ${locArgs} →
    ${[...specHyps, ''].join(' → ')}Total (callFunction · (.object ${fnLoc(name)}) .undefined [${args.join(', ')}])
      (CallPost s realm ${ownedList} [] ${retPred} ${thrPred} ${info.random ? '(r.2.host s.host)' : 's.host'}) s`);
    if (recursive) lines.push(`\n@[ts_measure] def measure ${pBinders} : Nat := ${measureBody}`);
    lines.push(...pieceDefs);
    lines.push(`\n/-- The shallow model of the body of \`${name}\`${recursive ? ', with the calls of its component as arguments' : ''}. -/\n${arrowInfo ? '@[ts_model, ts_simp] ' : ''}def body ${recs.join(' ')}${cbBinders} : SM State R Unit :=\n${indent(bodyModel)}`);
    lines.push(`\nend ${q(name)}`);
    const declsA = lines.splice(0);
    lines.push(`namespace ${q(name)}`);
    for (const [text, def] of scopeDefs) lines.push(`\nabbrev ${def} : List (Scope Var) := ${text}`);
    if (ctorDefs) lines.push(ctorDefs);
    const recHyp = recursive ? scc.map(g => `\n    {${q('rec_' + g)} : ${argTypes(infos.get(g)!).join(' → ')} → Option (${infos.get(g)!.outType})} (${q('hrec_' + g)} : ∀ ${argNames(infos.get(g)!).map((x, i) => `(${x} : ${argTypes(infos.get(g)!)[i]})`).join(' ')} (r : ${infos.get(g)!.outType}), ${q('rec_' + g)} ${argNames(infos.get(g)!).join(' ')} = some r → ${q(g)}.Spec Δ.realm Δ.menv ${locArgs} ${argNames(infos.get(g)!).join(' ')} r)`).join('') : '';
    const recApp = (recursive ? ' ' + scc.map(g => q('rec_' + g)).join(' ') : '') + cbNames;
    const cbHyps = fnParams.map(sl => `\n    {${q(sl.v.name)} : ${leanType(sl.v.ty)}} {${q(sl.v.name + 'L')} : Loc} (${q('hpin_' + sl.v.name)} : (.${q(sl.v.name)}, ${q(sl.v.name + 'L')}) ∈ Δ.pins) (${q('hcb_' + sl.v.name)} : Callback Δ.s₀ Δ.owned ${q(sl.v.name + 'L')} ${q(sl.v.name)})`).join('');
    if (arrowInfo) lines.push(`\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem body_sim (Δ : Fn Var)${cbBinders} (hcap : Captured${cbNames} Δ.s₀ Δ.menv)
    (howned : Δ.owned = []) (hwr : Δ.writable = []) (hpins : Δ.pins.map Prod.fst = []) (hfv : Δ.frozenVars = []) :
    Sims (σ := State) Δ ${fnScs} stmts (body${cbNames}) ${afterScs}
      (FnA (ν := Var) ${scopeLit(params)}) :=\n${indent(body.proof)}`);
    if (isMethod && linkedUnit) lines.push(`\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem body_sim (Δ : Fn Var) ${cLocs.map(l => `{${l} : Loc}`).join(' ')} (henv : ${cEnv} Δ.s₀ Δ.menv Δ.realm ${cLocs.join(' ')})
    (hrecv : RecvAt Δ .«this») (hprotos : Δ.protos = [(.«this», ${q(cls!.name + '_proto')})])
    (hwr : Δ.writable = [${writable.map(varLit).join(', ')}]) (hpins : Δ.pins.map Prod.fst = [${arrParams.map(sl => varLit(sl.v)).join(', ')}]) (hfv : Δ.frozenVars = ${fvLit})${recHyp} :
    Sims (σ := State) Δ ${fnScs} stmts (body${recApp}) ${afterScs}
      (FnA (ν := Var) ${scopeLit(params)}) :=\n${indent(body.proof)}`);
    if (!cls && linkedUnit && !arrowInfo) lines.push(`\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem body_sim (Δ : Fn Var) ${locsImplicit} (henv : ${env} Δ.s₀ Δ.menv Δ.realm ${locArgs})
    (hown : ∀ l' ∈ Δ.owned, ∀ o, Δ.s₀.obj? l' = some o → ∀ c, o.kind ≠ .closure c)
    (hwr : Δ.writable = [${writable.map(varLit).join(', ')}]) (hpins : Δ.pins.map Prod.fst = [${locParams.map(sl => varLit(sl.v)).join(', ')}]) (hfv : Δ.frozenVars = ${fvLit})
    (hprotos : Δ.protos = ${protosOf('Var')})${recHyp}${cbHyps} :
    Sims (σ := State) Δ ${fnScs} stmts (body${recApp}) ${afterScs}
      (FnA (ν := Var) ${scopeLit(params)}) :=\n${indent(body.proof)}`);
    lines.push(`\nend ${q(name)}`);
    if (arrowInfo) {
      // The arrow's model is total: its body returns the value of its expression on every argument.
      const argTy = params.map(sl => leanType(sl.v.ty)).join(' × ');
      const resTy = leanType(resultTy as Ty);
      const comps = params.length === 1 ? ['a'] : params.map((_, i) => i === params.length - 1 ? `a${'.2'.repeat(i)}` : `a${'.2'.repeat(i)}.1`);
      const initA = `(⟨${comps.join(', ')}⟩ : ${ref(name)}.State)`;
      const capB = cbBinders;
      const rcases = (n: number) => `⟨${Array.from({ length: n }, (_, i) => `v${i}, r${i}, rfl, rfl`).join(', ')}⟩`;
      const members = `(by intro a sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with ${params.map(() => 'rfl').join(' | ')} <;> `;
      const tail = `/-- The model of the arrow function, of the variables it captures: the value of its body. -/
@[ts_model, ts_simp] def ${ref(name)}${capB} : ${argTy} → ${resTy} := fun a =>
  match ${ref(name)}.body${cbNames} ${initA} with
  | .ret r _ => r
  | _ => default

theorem ${ref(name)}.ret${capB} (a : ${argTy}) : ∃ s', ${ref(name)}.body${cbNames} ${initA} = .ret (${ref(name)}${cbNames} a) s' :=
  ⟨_, rfl⟩

/-- The closure of the arrow function implements its model from a world where its environment
holds the captured variables. -/
theorem ${ref(name)}.callback${capB} (st : JS.State) (E : EnvLoc) (l : Loc) (o : Obj) (hw : World st)
    (hcap : ${ref(name)}.Captured${cbNames} st E) (ho : st.obj? l = some o)
    (hk : o.kind = .closure { code := .function ${ref(name)}.fn, env := E, kind := .arrow, homeObject := none }) :
    Callback st [] l (${ref(name)}${cbNames}) :=
  Callback.of_arrow (σ := ${ref(name)}.State) (body := ${ref(name)}.stmts) ho hk (${scopeLit(params)} : Scope ${ref(name)}.Var) ([] : Scope ${ref(name)}.Var)
    ⟨rfl, ⟨none, rfl⟩, rfl, rfl, by decide, by decide⟩ rfl (by simp) (by decide) (fun a => ${initA}) _ (fun _ => rfl)
    ${members}rfl) ${members}trivial)
    (fun s a vs h L => by obtain ${rcases(params.length)} := h; rfl)
    (fun s hw' hks => ${ref(name)}.body_sim (arrowCtx s _)${cbNames} (hcap.extend (hw.closure_env ho hk) (KeepsBut.extends_nil hks)) rfl rfl rfl rfl)
    (${ref(name)}.ret${cbNames}) (fun _ _ _ _ _ h => h.1) (fun _ h => h)`;
      return { f, name, info, decls: [at(f, declsA.join('\n')), at(f, lines.join('\n')), at(f, tail)].join('\n\n') } as unknown as Part;
    }
    // The model as a function of the arguments.
    const init = `⟨${[...stateVars.map(v => v.param ? q(v.name) : zero(v.ty)), ...(info.random ? ['«#rand»'] : [])].join(', ')}⟩`;
    const effects = effParams.map(sl => `s.${q(sl.v.name)}`);
    const retTuple = (r: string) => `(${[r, ...effects].join(', ')})`;
    const withRand = (t: string) => info.random ? `(${t}, s.«#rand»)` : t;
    const onRet = `(fun r s => some ${withRand(retTuple('r'))})`;
    const onOk = resultTy.k === 'unit' ? `(fun s => some ${withRand(retTuple('()'))})` : isCtor(f) ? '(fun s => some s.«this»)' : '(fun _ => none)';
    const recArgs = recursive ? ' ' + scc.map(g => {
      const gi = infos.get(g)!;
      const ps = argNames(gi, "'").join(' ');
      return `(fun ${ps} => if _h : ${q(g)}.measure ${ps} < ${q(name)}.measure ${pNames} then ${q(g)} ${ps} else none)`;
    }).join(' ') : '';
    // A `@spec` method or getter that returns an expression: its value, which the automation unfolds.
    const only = unitStmts(f)[0];
    const specEq = cls && contractOf(f).spec && !recursive && unitStmts(f).length === 1 && ts.isReturnStatement(only) && only.expression && !hasEffects(only.expression) && resultTy.k !== 'unit' && !isObj(resultTy as Ty) && !result.nullable
      ? `/-- The value of \`${name}\`. -/\n@[ts_simp] theorem ${q(name)}.eq ${pBinders} :\n    ${q(name)} ${pNames} = (fun (s : ${q(name)}.State) => ${stored(only.expression, [fnScope], resultTy as Ty).model}) ${init} := rfl`
      : undefined;
    const model = `/-- \`${name}\`: the returned value${effParams.length ? ` and the final contents of ${effParams.map(sl => `\`${sl.v.name}\``).join(', ')}` : ''}; \`none\` where the model is stuck. -/\ndef ${q(name)} ${pBinders} : Option (${outType}) :=\n  runModel (${q(name)}.body${recArgs}${cbNames}) ${init}\n    ${onRet}\n    ${onOk}`;
    // The link: the hypotheses of `link_call` from those of `Spec`.
    const Lfun = all.length ? `(fun (v : ${q(name)}.Var) => match v with ${locParams.map(sl => `| .${q(sl.v.name)} => ${q(sl.v.name + 'L')} `).join('')}${locParams.length < all.length ? '| _ => 0' : ''})` : `(fun (v : ${q(name)}.Var) => nomatch v)`;
    const pins = `([${locParams.map(sl => `(.${q(sl.v.name)}, ${q(sl.v.name + 'L')})`).join(', ')}] : List (${q(name)}.Var × Loc))`;
    const wpins = `([${effParams.map(sl => `(.${q(sl.v.name)}, ${q(sl.v.name + 'L')})`).join(', ')}] : List (${q(name)}.Var × Loc))`;
    /** The instance parameter of a function that `callPost_exitO` covers. */
    const ip = !cls && ts.isFunctionDeclaration(f) && instParamFns.has(name) ? params.find(sl => sl.v.ty.k === 'cls') : undefined;
    const ipH = ip ? q('h' + ip.v.name) : '';
    const ownInit = `[${effParams.map(sl => `(${q(sl.v.name + 'L')}, ${sval(sl.v.ty, q(sl.v.name))})`).join(', ')}]`;
    /** A proof over the live slots of the function scope, by cases on the slot. */
    const slotCases = (intro: string, tac: string) => `(by ${intro}; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false${lex.length ? ', List.mem_append, or_assoc' : ''}] at hsl; rcases hsl with ${[...params, ...lex].map(() => 'rfl').join(' | ')} <;> ${tac})`;
    const callCtx = ts.isArrowFunction(f) ? 'namedArrowCtx' : ip ? 'fnCtxR' : 'fnCtx';
    const hownProof = ip ? (effParams.length ? `(ownedLocs_inst_not_closure ${ipH}.1)` : `(by intro l' hl; simp [ownedLocs] at hl)`) : effParams.length
      ? `(by intro l' hl o' ho' c'; simp only [${callCtx}, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with ${effParams.map(() => 'rfl').join(' | ')} <;> first ${effParams.map(sl => `| exact SVal.Holds.not_closure ${q('h' + sl.v.name)} rfl (fun h => nomatch h) ho' c'`).join(' ')})`
      : `(by intro l' hl; simp [${callCtx}] at hl)`;
    const recLink = recursive ? scc.map(g => {
      const gi = infos.get(g)!;
      const ps = argNames(gi, "'").join(' ');
      const ih = scc.length > 1 ? projection(scc.indexOf(g) + 1, scc.length, 'ih') : 'ih';
      return `\n        (fun ${ps} r' h => if hlt' : ${q(g)}.measure ${ps} < ${q(name)}.measure ${pNames} then ${ih} ${ps} r' (by omega) (by simpa [hlt'] using h) else by simp [hlt'] at h)`;
    }).join('') : '';
    const hpins = effParams.length
      ? `(by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${effParams.map(() => 'rfl').join(' | ')} <;> first ${effParams.map(sl => `| exact ⟨${slotLit(sl)}, by simp, rfl, rfl, rfl⟩`).join(' ')})`
      : '(by simp)';
    const retProof = resultTy.k === 'unit' ? '⟨rfl, trivial⟩' : 'hrel';
    const exit = ip
      ? `callPost_exitO (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) (wpins := ${wpins}) (own := ${ownInit}) (hown := rfl) (hsub := by intro m hm; exact hm)
    (hfl := ${effParams.length ? `by intro p hp m _ hm hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; simp only [ownedLocs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hm hn; exact hm.resolve_left hn` : 'by intro p hp; cases hp'})`
      : `${ts.isArrowFunction(f) ? 'callPost_exitArrow' : 'callPost_exit'} (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) (wpins := ${wpins})`;
    // The arrays the function writes hold no pairs.
    /** The proof that the instance parameter's fields hold no pairs. */
    const ipFlat = (ip: Slot) => `(by intro p hp N; simp only [${q((ip.v.ty as { name: string }).name + '_inst')}, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${classes.get((ip.v.ty as { name: string }).name)!.fields.map(() => 'rfl').join(' | ')} <;> nofun)`;
    const exitSh = effParams.length
      ? `(by intro p hp m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${effParams.map(() => 'rfl').join(' | ')} <;> ${ip && effParams.includes(ip)
        ? `exact absurd hm (by show m ∉ SVal.frozen st' ${q(ip.v.name + 'L')} (SVal.inst (${q((ip.v.ty as { name: string }).name + '_inst')} s'.${q(ip.v.name)})); rw [SVal.frozen_inst_flat ${ipFlat(ip)}]; exact List.not_mem_nil)`
        : 'exact nomatch (show m ∈ ([] : List Loc) from hm)'})`
      : '(by simp)';
    // The pairs inside the parameters, which the caller lends.
    const pairParams = params.filter(sl => sl.v.name !== 'this' && hasPairs(sl.v.ty));
    const sharedTerm = pairParams.length ? `(${pairParams.map(sl => `(${sval(sl.v.ty, q(sl.v.name))}).frozen s ${q(sl.v.name + 'L')}`).join(' ++ ')})` : '[]';
    const frozenProof = params.length
      ? `(frozenOk_entry (by decide) rfl (by simp [${callCtx}])
        (by intro sl hsl m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
            rcases hsl with ${params.map(() => 'rfl').join(' | ')} <;> first | exact nomatch (show m ∈ ([] : List Loc) from hm) | exact absurd hm (by show m ∉ Nested.frozenAt _ _ _; rw [Nested.frozenAt_prims]; exact List.not_mem_nil)${ip ? ` | exact absurd (show m ∈ (SVal.inst (${q((ip.v.ty as { name: string }).name + '_inst')} ${q(ip.v.name)})).frozen s ${q(ip.v.name + 'L')} from hm) (by rw [SVal.frozen_inst_flat (by intro p hp N; simp only [${q((ip.v.ty as { name: string }).name + '_inst')}, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${classes.get((ip.v.ty as { name: string }).name)!.fields.map(() => 'rfl').join(' | ')} <;> nofun)]; exact List.not_mem_nil)` : ''}${pairParams.map((sl, i) => ` | exact ⟨${q('h' + sl.v.name + '_frozen')} m hm, ${memAppend(i, pairParams.length, 'hm')}, fun y hy _ hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with ${params.map(() => 'rfl').join(' | ')} <;> rcases hw with hw | ⟨_, hw⟩ <;> first | (simp [${callCtx}] at hw; done) | cases hw⟩`).join('')}))`
      : '(frozenOk_entry (by decide) rfl (by simp) (by simp))';
    // The arrays inside the nested arrays of the parameters, which the function does not write.
    const nestProof = params.length
      ? `(by intro x hx m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ${params.map(() => 'rfl').join(' | ')} <;> first | (simp [Vars.val, SVal.inner] at hm; done)${params.filter(sl => sl.v.ty.k === 'nest').map(sl => ` | exact ⟨${q('h' + sl.v.name + '_inner')} m hm, by decide, fun y hy _ hwy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with ${params.map(() => 'rfl').join(' | ')} <;> simp at hwy⟩`).join('')})`
      : '(by intro x hx; cases hx)';
    const throwProof = result.throws ? `cases hout\n  exact ${ts.isArrowFunction(f) ? 'callPost_throwArrow' : 'callPost_throw'} hr (by simp) ht` : 'exact (ht : False).elim';
    const proof = `intro s ${locParams.map(sl => q(sl.v.name + 'L')).join(' ')} hw hrw hrx henv ${specHypNames.join(' ')}
obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.${q(name + '_closure')}
subst hcenv
refine ${ts.isArrowFunction(f) ? 'link_runArrow' : ip ? 'link_runR' : 'link_run'} (σ := ${q(name)}.State) (ρ := ${q(name)}.R) (s₀ := (${init} : ${q(name)}.State)) (L := ${Lfun})
    (owned := ${ip ? `ownedLocs s ${ownInit}` : `(${wpins}).map Prod.snd`})${ip ? ' (thisV := .undefined) (recv := none)' : ''} (pins := ${pins}) (writable := [${writable.map(v => `.${q(v.name)}`).join(', ')}])${params.length ? '' : ' (hflat := by intro sl hsl; cases hsl)'}
    ${ts.isArrowFunction(f) ? '' : `(protos := ${protosOf(`${q(name)}.Var`)}) (frozenVars := ${fvLit}) `}(shared := ${sharedTerm})
  hw hrw hrx ${ip ? 'trivial ' : ''}ho hk (${scopeLit(params)} : Scope ${q(name)}.Var) (${scopeLit(lex)} : Scope ${q(name)}.Var)
    ⟨${ip ? '.inl hkind' : 'hkind'}, ⟨${ts.isArrowFunction(f) ? '_' : '_, _'}, by rw [hcode, ${q(name)}.fn_eq]; rfl⟩, by rfl, by rfl, by decide, by decide⟩
    (by decide) (by rfl) (by decide) (by decide) (by simp)
    ${params.length ? `(by intro sl hsl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
        rcases hsl with ${params.map(() => 'rfl').join(' | ')} <;> first | exact True.intro${params.filter(sl => sl.v.ty.k === 'int').map(sl => ` | exact ${q('h' + sl.v.name)}`).join('')}${ip ? ` | exact ${ipH}.2.1` : ''})` : '(by intro sl hsl; cases hsl)'}
    ${params.length ? `(by intro sl hsl ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
        rcases hsl with ${params.map(() => 'rfl').join(' | ')} <;> first | (cases ho; done)${ip ? ` | exact ⟨${ipH}.1, ${ipH}.2.2.2.1, fun _ => by simp [ownedLocs], by simp⟩` : ''}${arrParams.filter(sl => sl !== ip).map(sl => ` | exact ⟨${q('h' + sl.v.name)}, ${q('h' + sl.v.name + '_own')}, by simp, by simp⟩`).join('')}${fnParams.map(sl => ` | exact ⟨${q('h' + sl.v.name)}.closure, ${q('h' + sl.v.name + '_own')}, by simp, by simp⟩`).join('')})` : '(by intro sl hsl; cases hsl)'}
    ${params.length ? `(by intro x hx y hy ha hb hne hwx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with ${params.map(() => 'rfl').join(' | ')} <;> rcases hy with ${params.map(() => 'rfl').join(' | ')} <;>
          first | exact absurd rfl hne | (cases ha; done) | (cases hb; done) | (simp at hwx; done)${distinctPairs.map(p => ` | exact ${p[2]} | exact Ne.symm ${p[2]}`).join('')})` : '(by intro x hx; cases hx)'}
    ${nestProof}${ts.isArrowFunction(f) ? '' : ip ? ` (by intro r hr; cases hr)
    (innerOk_single rfl rfl .${q(ip.v.name)} rfl ${ipH}.1 ${ipH}.2.2.2.2.1 (fun _ m hm => List.mem_flatMap.2 ⟨(${q(ip.v.name + 'L')}, ${sval(ip.v.ty, q(ip.v.name))}), by simp, List.mem_cons_of_mem _ hm⟩) ${slotCases('rintro y ⟨sl, hsl, rfl, hi⟩ hne', 'first | rfl | exact absurd rfl hne | (cases hi; done)')} ${slotCases('rintro y ⟨sl, hsl, rfl, hi⟩', 'first | rfl | (cases hi; done)')})
    (protosOk_single rfl .${q(ip.v.name)} _ ${ipH}.2.2.1 (by intro p hp hl; simp only [fnCtxR, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${instLocals.map(() => 'rfl').join(' | ')} <;> first | rfl | exact absurd hl (by simp [Live])))` : ` (protosOk_locals rfl ${instLocals.length ? `(by intro p hp; simp only [fnCtx, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with ${instLocals.map(() => 'rfl').join(' | ')} <;> simp [Live])` : '(fun p hp => by cases hp)'})`}
    ${frozenProof}
    ${info.random ? '(HostRep.init hro hrc)' : '(HostRep.keep s)'}
    (${q(name)}.body_sim _ henv ${hownProof} rfl rfl rfl rfl${recLink}${fnParams.map(sl => ` (by simp [${callCtx}]) ${q('h' + sl.v.name)}`).join('')}) hm ?_ ?_ ?_
· intro x s' hout L sc st' w hpre hr hrel
  cases hout
  exact ${exit} hr hpre (by simp) ${hpins} ${resultTy.k === 'unit' ? '⟨by cases x; exact hrel.1, trivial⟩' : retProof} ${exitSh}
· intro x s' hout ht L sc st' w hpre hr
  ${throwProof}
· intro s' hout${resultTy.k === 'unit' ? ` L st' hr
  cases hout
  exact ${exit} hr (by decide) (by simp) ${hpins} ⟨rfl, trivial⟩ ${exitSh}` : `
  cases hout`}`;
    // The link of a method: its receiver is the instance at `thisL`.
    const overParams = (h: string, tac: string) => params.some(sl => sl.v.name !== 'this')
      ? `(by intro sl ${h}; simp only [List.mem_cons, List.not_mem_nil, or_false] at ${h.split(' ')[0]}\n        rcases ${h.split(' ')[0]} with ${params.filter(sl => sl.v.name !== 'this').map(() => 'rfl').join(' | ')} <;> ${tac})`
      : `(by intro sl hsl; simp at hsl)`;
    const writesThis = effParams.some(sl => sl.v.name === 'this');
    const thisOwned = writesThis ? `(«thisL» :: (SVal.inst (${q(cls?.name + '_inst')} «this»)).fieldLocs s «thisL»)` : '[]';
    const wsThis = `([${writesThis ? '(.«this», «thisL»)' : ''}] : List (${q(name)}.Var × Loc))`;
    const exitM = writesThis
      ? `callPost_exitM (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) hr hpre ${wsThis} (by simp) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨.inl rfl, rfl⟩)
    (by intro p hp hne; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact absurd rfl hne) (fun x hx => by simpa [ownedLocs, SVal.fieldLocs, ${q(name)}.val_this] using hx)`
      : `callPost_exitM (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) hr hpre ${wsThis} (by simp) (by simp) (by simp) (by simp)`;
    const methodProof = `intro s «thisL»${objArgs.map(sl => ` ${q(sl.v.name + 'L')}`).join('')} hw hrw hrx henv hinst ${specHypNames.join(' ')}
obtain ⟨o, cl, ho, hk, hcode, hcenv, hkind⟩ := henv.${cls ? memberFact(cls, f) : ''}.closure hrx
subst hcenv
refine link_method (σ := ${q(name)}.State) (ρ := ${q(name)}.R) (L := (fun (v : ${q(name)}.Var) => match v with | .«this» => «thisL»${objArgs.map(sl => ` | .${q(sl.v.name)} => ${q(sl.v.name + 'L')}`).join('')}${all.length > 1 + objArgs.length ? ' | _ => 0' : ''}))
    (s₀ := (${init} : ${q(name)}.State)) (owned := ${thisOwned}) (pins := ([(.«this», «thisL»)${objArgs.map(sl => `, (.${q(sl.v.name)}, ${q(sl.v.name + 'L')})`).join('')}] : List (${q(name)}.Var × Loc)))
    (writable := [${writable.map(v => `.${q(v.name)}`).join(', ')}]) (r := .«this»)
    (frozenVars := ${fvLit}) (shared := (SVal.inst (${q(cls?.name + '_inst')} «this»)).frozen s «thisL»)
  hw hrw hrx ho hk (${scopeLit(params)} : Scope ${q(name)}.Var) (${scopeLit(lex)} : Scope ${q(name)}.Var)
    ⟨.inr hkind, ⟨_, _, by rw [hcode, ${q(name)}.fn_eq]; rfl⟩, by rfl, by rfl, by decide, by decide⟩
    (by decide) (by rfl) (by decide) (by decide) (by simp) rfl rfl rfl hinst
    ${writesThis ? `(fun _ => ⟨List.mem_cons_self .., fun m hm => List.mem_cons_of_mem _ hm⟩)` : '(by simp)'}
    ${overParams('hsl', `first | exact True.intro${params.filter(sl => sl.v.ty.k === 'int').map(sl => ` | exact ${q('h' + sl.v.name)}`).join('')}`)}
    ${overParams('hsl ho', `first | (cases ho; done)${objArgs.map(sl => ` | exact ⟨${q('h' + sl.v.name)}, ${q('h' + sl.v.name + '_own')}, by simp, by simp⟩`).join('')}`)}
    ${params.some(sl => sl.v.name !== 'this') ? `(by intro x hx y hy ha hb hne hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with ${params.filter(sl => sl.v.name !== 'this').map(() => 'rfl').join(' | ')} <;> rcases hy with ${params.filter(sl => sl.v.name !== 'this').map(() => 'rfl').join(' | ')} <;> first | exact absurd rfl hne | (cases ha; done) | (cases hb; done) | (simp at hw; done))` : '(by intro x hx; simp at hx)'}
    ${overParams('hsl fs h', '(cases h; done)')}
    ${overParams('hsl ho', `first | (cases ho; done)${objArgs.map(sl => ` | exact ⟨${q('h' + sl.v.name + '_this')}, ${q('h' + sl.v.name + '_field')}⟩`).join('')}`)}
    ${overParams('hsl k hk hk2', '(simp [Vars.val, SVal.inner] at hk2; done)')}
    ${overParams('hsl m hm', '(simp [Vars.val, SVal.inner] at hm; done)')}
    (by simp) (by simp)
    ${overParams('hsl', 'rfl')}
    (fun _ h => h)
    ${params.some(sl => sl.v.name !== 'this') ? `(by intro m hm sl hsl ho hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with ${params.filter(sl => sl.v.name !== 'this').map(() => 'rfl').join(' | ')} <;> first | (cases ho; done) | (simp at hw; done))` : '(by intro m hm sl hsl; simp at hsl)'}
    ${info.random ? '(HostRep.init hro hrc)' : '(HostRep.keep s)'}
    (${q(name)}.body_sim _ henv ⟨rfl, ⟨_, rfl, by simp [fnCtxR]⟩, rfl⟩ rfl rfl rfl rfl) hm ?_ ?_ ?_
· intro x s' hout L sc st' w hpre hr hrel
  cases hout
  exact ${exitM} ${resultTy.k === 'unit' ? '⟨by cases x; exact hrel.1, trivial⟩' : 'hrel'}
· intro x s' hout ht L sc st' w hpre hr
  exact (ht : False).elim
· intro s' hout${resultTy.k === 'unit' ? ` L st' hr
  cases hout
  exact ${exitM.replace('hr hpre', 'hr (by decide)')} ⟨rfl, trivial⟩` : `
  cases hout`}`;
    /** The proofs that the initializers give the values of the fields. */
    const closedInits = ctorAsg ? ctorAsg.inits.reduceRight((acc, i) =>
      `(List.forall_mem_cons.2 ⟨(${i.proof} : ClosedInit ${q(`${cls!.name}.${i.fl.name}_initE`)} (${i.sval})), ${acc}⟩)`, '(fun _ h => nomatch h)') : '';
    const ctorProof = ctorAsg ? `intro s hw hrw hx hctor henv ${specHypNames.join(' ')}
obtain ⟨s', hm', hr'⟩ := runModel_ctorModel (ρ := ${q(name)}.R) (s₀ := (${init} : ${q(name)}.State))
  (fs := ${q(name)}.initSteps${cls!.ctor ? ` ++ ${q(name)}.fieldSteps.map fun (p : String × Expr × (${q(name)}.State → Option ${q(name)}.State)) => p.2.2` : ''})
  (onRet := fun r _ => some r) (g := fun (s : ${q(name)}.State) => s.«this») hm
refine Total.mono ${cls!.ctor ? `(construct_inits (σ := ${q(name)}.State) (ρ := ${q(name)}.R)
    (ks := [${cls!.fields.map(fl => str(fl.name)).join(', ')}])
    (params := (${scopeLit(params)} : Scope ${q(name)}.Var)) (isteps := ${q(name)}.initSteps) (rest := ${q(name)}.fieldSteps)
    hw hrw hx hctor ${closedInits} (by rw [${q(name)}.fn_eq]; rfl) rfl (by decide) (by decide) (by decide) (fun _ => 0) (${init} : ${q(name)}.State)
    ${q(name)}.scalars (${q(name)}.oks ${pNames}${params.filter(sl => sl.v.ty.k === 'int').map(sl => ' ' + q('h' + sl.v.name)).join('')}) (fun _ => rfl)
    (fun (s : ${q(name)}.State) => ${q(cls!.name + '_inst')} s.«this») (fun _ => rfl) ${q(name)}.initSteps_ok (fun _ => ${q(name)}.steps henv) (by rw [hm']; nofun))` :
  `(construct_default (σ := ${q(name)}.State) (ρ := ${q(name)}.R) (ks := [${cls!.fields.map(fl => str(fl.name)).join(', ')}]) (isteps := ${q(name)}.initSteps)
    hw hx hctor ${closedInits} rfl (by decide) (${init} : ${q(name)}.State)
    (fun (s : ${q(name)}.State) => ${q(cls!.name + '_inst')} s.«this») (fun _ => rfl) ${q(name)}.initSteps_ok (by rw [hm']; nofun))`}
  (fun v st' ⟨s'', hm'', hv, hinst, hfl, hz, hw', hx', hh'⟩ => by
    rw [hm'] at hm''; cases hm''; rw [hr'] at hinst hfl hz
    exact ⟨_, hv, Nat.le_refl _, hinst, hfl, hz, hw', hx', hh'⟩)
  (fun _ _ h => h)` : '';
    const specArgs = isMethod ? `${q(name)}.Spec realm menv ${cLocs.join(' ')} ${pNames} r` : ctorAsg ? `${q(name)}.Spec realm ${ctorLocs.join(' ')} ${pNames} r` : `${q(name)}.Spec realm menv ${locArgs} ${pNames} r`;
    const linkLocs = ctorAsg ? ctorLocs.map(l => `{${l} : Loc}`).join(' ') : `{menv : EnvLoc} ${isMethod ? cLocs.map(l => `{${l} : Loc}`).join(' ') : locsImplicit}`;

    // The contract layer.
    const fc = contractOf(f);
    /** The contract of the function for the Lean names `xs` of its parameters and, in
    postconditions, the name `r` of its model's result. */
    const pTypes = params.map(sl => sl.v.ty);
    /** Whether the class invariant is part of the contract: assumed by a method, established by a
    constructor, and preserved by a method that writes its receiver. */
    const classInv = !!cls && cls.invariant.length > 0 && !fc.noinvariant && !fc.spec;
    function cspec(xs: string[], r: string | undefined) {
      const env = new Map<string, CV>(params.map((sl, i) => [sl.v.name, vOf(xs[i], sl.v.ty)]));
      const ok = params.flatMap((sl, i) => sl.v.ty.k === 'arr' || sl.v.ty.k === 'recs' ? [`${xs[i]}.size ≤ 4294967295`] : sl.v.ty.k === 'int' ? [`${xs[i]}.natAbs ≤ 2^53`] :
        sl.v.ty.k === 'cls' ? classes.get(sl.v.ty.name)!.fields.flatMap(fl => fl.ty.k === 'arr' || fl.ty.k === 'nest' ? [`${xs[i]}.${q(fl.name)}.size ≤ 4294967295`] : fl.ty.k === 'int' ? [`${xs[i]}.${q(fl.name)}.natAbs ≤ 2^53`] : []) : []);
      // Instances other than the receiver satisfy their class invariants, as the arrays' bounds hold.
      const instances = params.filter(sl => sl.v.name !== 'this' && sl.v.ty.k === 'cls' && classes.get(sl.v.ty.name)!.invariant.length);
      for (const sl of instances) ok.push(`${q((sl.v.ty as { name: string }).name)}.Inv ${xs[params.indexOf(sl)]}`);
      const req = fc.requires.map(t => asProp(logic(t.expr, env, undefined), t.expr));
      const reqNames = req.map((_, i) => `requires_${i + 1}`);
      if (classInv && !isCtor(f)) { req.push(`${q(cls!.name)}.Inv ${xs[0]}`); reqNames.push('invariant'); }
      let post: string[] = [];
      const sizes: { code: string; index: number }[] = [];
      const postNames = fc.ensures.map((_, i) => `ensures_${i + 1}`);
      if (r !== undefined) {
        const rv0 = effParams.length ? `${r}.1` : r;
        // A function that may throw returns `Thrown.ret` of its result, or `Thrown.throw`.
        const rv = result.throws ? `(${rv0}).result` : rv0;
        const res = resultTy.k === 'unit' ? undefined : result.nullable ? { ...vOf(`(${rv}.getD ${resultTy.k === 'int' ? '0' : 'default'})`, resultTy as Ty), opt: rv } : vOf(rv, resultTy as Ty);
        const final = new Map(env);
        final.set('thrown', { code: result.throws ? `(${rv0} = .throw)` : 'False', ty: 'prop' });
        effParams.forEach((sl, i) => final.set(sl.v.name, vOf(`${r}${'.2'.repeat(i + 1)}${i + 1 === effParams.length ? '' : '.1'}`, sl.v.ty)));
        if (res) final.set('result', res);
        if (isCtor(f)) final.set('this', res!);
        post = fc.ensures.map(t => asProp(logic(t.expr, final, env), t.expr));
        fc.ensures.forEach((t, index) => {
          const e = strip(t.expr);
          if (!ts.isCallExpression(e) || !ts.isIdentifier(e.expression) || e.expression.text !== 'permutation') return;
          const [a, b] = e.arguments.map(x => asVal(logic(x, final, env)));
          sizes.push({ code: `${a}.size = ${b}.size`, index });
        });
        const finalThis = final.get('this');
        if (classInv && (isCtor(f) || info.writes[0])) { post.push(`${q(cls!.name)}.Inv ${finalThis!.code}`); postNames.push('invariant'); }
        for (const sl of instances) if (info.writes[params.indexOf(sl)]) { post.push(`${q((sl.v.ty as { name: string }).name)}.Inv ${final.get(sl.v.name)!.code}`); postNames.push(`invariant_${sl.v.name}`); }
      } else {
        if (classInv && (isCtor(f) || info.writes[0])) postNames.push('invariant');
        for (const sl of instances) if (info.writes[params.indexOf(sl)]) postNames.push(`invariant_${sl.v.name}`);
      }
      return { ok, req, post, sizes, reqNames, postNames };
    }
    /** The execution prefix to a statement, rooted at the function or its enclosing loop's body. */
    function route(node: ts.Node): { outer?: number; models: string[] } {
      const contains = (n: ts.Node) => n.pos <= node.pos && node.end <= n.end;
      let outer: LoopInfo | undefined;
      for (let n = node.parent; n && n !== f; n = n.parent) {
        if (ts.isWhileStatement(n) || ts.isForStatement(n) || ts.isForOfStatement(n)) {
          if (!contains(n.statement)) fail(node, 'contract calls in loop heads are unsupported');
          outer = loops.find(l => l.node === n);
          if (!outer) fail(node, 'an enclosing loop needs @invariant for a nested contract');
          break;
        }
      }
      const models: string[] = [];
      const visit = (st: ts.Statement) => {
        if (st === node || (!ts.isBlock(st) && !ts.isIfStatement(st))) return;
        if (ts.isBlock(st)) {
          for (const child of st.statements) {
            if (contains(child)) { visit(child); break; }
            models.push(statementModels.get(child)!);
          }
        } else {
          if (contains(st.expression)) return;
          const yes = contains(st.thenStatement);
          models.push(`SM.step fun (s : State) => (${conditions.get(st)}).bind fun b => if b = ${yes} then some s else none`);
          visit(yes ? st.thenStatement : st.elseStatement!);
        }
      };
      if (outer?.kind === 'forOf') models.push(`SM.step fun (s : State) => some (loop_${outer.k}.set s (loop_${outer.k}.array s)[iteration]!)`);
      if (outer) visit(outer.node.statement);
      else {
        models.push(...prologue);
        for (const st of unitStmts(f)) {
          if (contains(st)) { visit(st); break; }
          models.push(statementModels.get(st)!);
        }
      }
      return { outer: outer?.k, models };
    }
    const contractInfo = { fc, cspec, pTypes, loops, callSites, route, init, classInv, recArgs: recArgs.trim(), cbBinders, cbNames, invariant: (loop: LoopInfo) => {
      const env = new Map<string, CV>(all.map(v => [v.name, vOf(isFn(v.ty) ? q(v.name) : `s.${q(v.name)}`, v.ty)]));
      for (const v of all) env.set(`@snapshot:${v.name}`, vOf(isFn(v.ty) ? q(v.name) : `snapshot.${q(v.name)}`, v.ty));
      if (loop.kind === 'forOf') env.set('iteration', { code: 'iteration', ty: 'nat' });
      return loop.tags.map((t, i) => `JS.Contract.Tag ${i + 1} (${asProp(logic(t.expr, env, new Map(params.map(sl => [sl.v.name, vOf(q(sl.v.name), sl.v.ty)]))), t.expr)})`).join(' ∧ ');
    } };
    return {
      f, name, info, decls: [...[...arrows.values()].filter(x => x.owner === name).map(x => x.cmds!), at(f, declsA.join('\n'))].join('\n\n'), declsB: at(f, lines.join('\n')), measure: recursive ? `${q(name)}.measure ${pNames}` : '',
      pBinders, pNames, recArgs, proof: isMethod ? methodProof : ctorAsg ? ctorProof : proof, specArgs, model, contractInfo, specEq, linked: linkedUnit, linkLocs,
    } as Part & { model: string };
  }

  /** The models of a component and their link theorems: for a recursive component, by induction
  on the measure, jointly. */
  function linkCommands(parts: Part[], recursive: boolean): string[] {
    const ps = parts as (Part & { model: string })[];
    const cmds: string[] = [];
    if (!recursive) {
      const p = ps[0];
      cmds.push(at(p.f, p.model));
      if (p.linked) cmds.push(at(p.f, `set_option maxRecDepth 100000 in\ntheorem ${q(p.name + '_link')} {realm : State} ${p.linkLocs} ${implicit(p.pBinders)} {r : ${p.info.outType}}
    (hm : ${q(p.name)} ${p.pNames} = some r) : ${p.specArgs} := by
${indent(p.proof, 2)}`));
      return cmds;
    }
    const models = ps.map(p => `${p.model}\ntermination_by ${p.measure}\ndecreasing_by all_goals simp_wf; assumption`);
    cmds.push(at(ps[0].f, ps.length > 1 ? `mutual\n${models.join('\n\n')}\nend` : models[0]));
    if (!ps.every(p => p.linked)) return cmds;
    // The bound of the induction, named apart from the parameters.
    const used = new Set(ps.flatMap(p => p.info.params.map(x => x.name)));
    let nb = 'n';
    while (used.has(nb)) nb += '_';
    const stmtOf = (p: Part) => `(∀ ${p.pBinders} (r : ${p.info.outType}), ${p.measure} < ${nb} → ${q(p.name)} ${p.pNames} = some r → ${p.specArgs})`;
    const lt = q(ps[0].name + '_link_lt');
    const cases = ps.map((p, i) => `  · intro ${p.pNames} r hlt hm\n    rw [${q(p.name)}] at hm\n${indent(p.proof, 4)}`);
    cmds.push(at(ps[0].f, `set_option maxRecDepth 100000 in\ntheorem ${lt} {realm : State} {menv : EnvLoc} ${locsImplicit} (${nb} : Nat) :
    ${ps.map(stmtOf).join(' ∧\n    ')} := by
  induction ${nb} with
  | zero => exact ${ps.length > 1 ? '⟨' : ''}${ps.map(p => `fun ${p.pNames} r h => absurd h (Nat.not_lt_zero _)`).join(', ')}${ps.length > 1 ? '⟩' : ''}
  | succ ${nb} ih =>
  ${ps.length > 1 ? `refine ⟨${ps.map(() => '?_').join(', ')}⟩` : 'show _'}
${cases.join('\n')}`));
    ps.forEach((p, i) => cmds.push(at(p.f, `theorem ${q(p.name + '_link')} {realm : State} {menv : EnvLoc} ${locsImplicit} ${implicit(p.pBinders)} {r : ${p.info.outType}}
    (hm : ${q(p.name)} ${p.pNames} = some r) : ${p.specArgs} :=
  ${ps.length > 1 ? projection(i + 1, ps.length, `(${lt} _)`) : `${lt} _`} ${p.pNames} r (Nat.lt_succ_self _) hm`)));
    return cmds;
  }

  /** The contract layer of a component: per contract tag an obligation, per loop with
  `@invariant` its invariant, entry and exit, per call of a function with a contract the
  obligation of its precondition, and per function its `_spec` theorem. */
  function contractCommands(parts: CPart[], recursive: boolean): string[] {
    const has = (p: CPart) => p.contractInfo.fc.requires.length + p.contractInfo.fc.ensures.length + p.contractInfo.loops.length > 0 || p.contractInfo.callSites.some(c => contractNames.has(c.g)) || p.contractInfo.classInv;
    if (!parts.some(has) || parts.some(p => p.contractInfo.fc.spec)) return [];
    const out: string[] = [];
    const file = str(tr.file);
    const prime = (p: CPart) => argNames(p.info, "'");
    const names = (p: CPart) => argNames(p.info);
    const typesOf = (p: CPart) => argTypes(p.info);
    const conj = (xs: string[]) => xs.length ? xs.join(' ∧ ') : 'True';
    const specAt = (p: CPart, xs: string[], r: string) => p.contractInfo.cspec(xs, p.info.random ? `${r}.1` : r);
    const specPost = (c: ReturnType<CPart['contractInfo']['cspec']>) => [...c.post, ...c.sizes.map(s => s.code)];
    const measureOf = (p: CPart, xs: string[]) => `${q(p.name)}.measure ${xs.join(' ')}`;
    /** `∀ xs, ok → req → measure < bound → ∃ r, f xs = some r ∧ post`. */
    const specProp = (p: CPart, xs: string[], bound: string | undefined) => {
      const c = specAt(p, xs, 'r');
      const binders = xs.map((x, i) => `(${x} : ${typesOf(p)[i]})`).join(' ');
      const hyps = [...c.ok, ...c.req, ...(bound ? [`${measureOf(p, xs)} < ${bound}`] : [])];
      return `∀ ${binders}, ${hyps.map(h => `${h} → `).join('')}∃ r, ${q(p.name)} ${xs.join(' ')} = some r ∧ ${conj(specPost(c))}`;
    };
    const factsOf = (p: CPart) => {
      const callees = [...new Set(p.contractInfo.callSites.map(c => c.g))].filter(g => !parts.some(x => x.name === g));
      const specCallees = callees.filter(g => specNames.has(g));
      const specs = specCallees.map(specOf);
      const specFns = [...calls.get(p.name)!, ...contractCalls.get(p.name)!].filter((g, i, a) => specFnNames.has(g) && a.indexOf(g) === i);
      const recursiveFn = (g: string) => imported.get(g)?.fn.recursive ?? (sccOf.get(g)!.length > 1 || calls.get(g)!.has(g));
      // The automation inlines the non-recursive `@spec` methods and getters.
      const method = (g: string) => decls.some(d => classOf.has(d) && nameOf(d) === g);
      const inline = specFns.filter(g => method(g) && !recursiveFn(g)).flatMap(g => [q(g), `${q(g)}.body`]);
      return { deps: specCallees.filter(g => !imported.has(g)).map(specOf), specs, inline, facts: [...specs, ...specFns.filter(g => !recursiveFn(g)).map(modelOf)], eqs: specFns.filter(recursiveFn).map(modelOf) };
    };
    /** The class invariants, which the automation unfolds. */
    const invs = [...classes.values()].filter(c => c.invariant.length).map(c => `${q(c.name)}.Inv`);
    const unfoldModel = (p: CPart) => [`ts_model, ${q(p.name)}.body`, ...invs].join(', ');
    for (const p of parts) {
      const ci = p.contractInfo;
      const xs = names(p);
      const c = specAt(p, xs, 'r');
      const ih = recursive ? parts.map(g => `(${q('ih_' + g.name)} : ${specProp(g, prime(g), measureOf(p, xs))})`).join(' ') : '';
      const binders = `${p.pBinders} ${c.ok.map((o, i) => `(${q('hok_' + i)} : ${o})`).join(' ')} ${c.req.map((r, i) => `(${q(c.reqNames[i])} : ${r})`).join(' ')} ${ih}`;
      const { deps, specs, facts, eqs, inline } = factsOf(p);
      const invArgs = (l: CPart['contractInfo']['loops'][number]) => {
        let old = false;
        const visit = (n: ts.Node) => {
          if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === 'old') old = true;
          if (ts.isIdentifier(n) && p.info.params.some(x => x.name === n.text && isFn(x.ty))) old = true;
          ts.forEachChild(n, visit);
        };
        l.tags.forEach(t => visit(t.expr));
        return old ? xs.join(' ') + ' ' : '';
      };
      const snapshots = (l: CPart['contractInfo']['loops'][number]) => l.tags.some(t => {
        let found = false;
        const visit = (n: ts.Node) => {
          if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === 'snapshot') found = true;
          ts.forEachChild(n, visit);
        };
        visit(t.expr);
        return found;
      });
      const inv = (l: CPart['contractInfo']['loops'][number], entry: string) => `${q(p.name)}.loop_${l.k}.invariant ${invArgs(l)}${snapshots(l) ? entry + ' ' : ''}`;
      const hypArgs = [...xs, ...c.ok.map((_, i) => q('hok_' + i)), ...c.reqNames.map(q), ...(recursive ? parts.map(g => q('ih_' + g.name)) : [])].join(' ');
      /** Runs the loops `ls` of the model, each from its entry state by its `init` and `exit`. */
      const runLoops = (ls: CPart['contractInfo']['loops']) => ls.map(l => {
        const L = `${q(p.name)}.loop_${l.k}`;
        const exits = [...(without(l, ts.SyntaxKind.BreakStatement) ? [`${L}.no_break`] : []), ...(without(l, ts.SyntaxKind.ReturnStatement) ? [`${L}.no_return`] : [])];
        const body = exits.length === 2 ? [] : [`${L}.body`];
        const initCall = `hinit_loop_${l.k}`;
        if (l.kind === 'forOf') return `all_goals try ts_loop ${L}.array (fun t h => hexit_loop_${l.k} t 0 t (${initCall} t h)) [${L}.entry, ${L}.frame, ${L}.invariant, ${L}.array, ${L}.set, ${[...exits, ...body].join(', ')}, ${unfoldModel(p)}]; `;
        return `all_goals try ts_loop ${L}.measure (fun t h => hexit_loop_${l.k} t t (${initCall} t h)) [${[`${L}.entry`, `${L}.frame`, `${L}.invariant`, `${L}.cond`, ...exits, ...body, ...(l.kind === 'for' ? [`${L}.update`] : []), unfoldModel(p)].join(', ')}]; `;
      }).join('');
      /** The obligations and theorems the runs of the loops `ls` use. */
      const loopDeps = (ls: CPart['contractInfo']['loops']) => [...deps, ...ls.flatMap(l => [`${q(p.name)}.loop_${l.k}.init`, `${q(p.name)}.loop_${l.k}.exit`])].join(', ');
      const auto = (pre: string, ls: CPart['contractInfo']['loops']) => `ts_stage "model" ${ls.length} =>\n    ${ls.map(l => `have hexit_loop_${l.k} := ${q(p.name)}.loop_${l.k}.exit ${hypArgs}\n    ${ci.route(l.node).outer ? '' : `have hinit_loop_${l.k} := ${q(p.name)}.loop_${l.k}.init ${hypArgs}\n    `}`).join('')}${pre.replace(/\n  /g, '\n    ')}simp only [${[unfoldModel(p), ...inline].join(', ')}] at *\n  ts_stage "loops" ${ls.length} =>\n    skip${ls.length ? '\n    all_goals ts_prepare [' + specs.join(', ') + ']' : ''}${ls.length ? '\n    ' + runLoops(ls).replace(/; $/, '').replace(/; all_goals/g, '\n    all_goals') : ''}\n  ts_stage "${ci.loops.length ? 'loop execution' : 'execution'}" ${ls.length} =>\n    all_goals ts_exec [${[...specs, ...(recursive ? parts.map(g => q('ih_' + g.name)) : [])].join(', ')}]\n  ts_stage "closing" ${ls.length} =>\n    all_goals ts_auto [${facts.join(', ')}] [${eqs.join(', ')}]`;
      /** The state after the top-level statements before statement `j` and the models `after`. */
      const prefixDef = (nm: string, models: string[], outer: number | undefined, doc: string) => {
        const prefix = models.reduceRight((acc, m) => `SM.seq (${m}) (${acc})`, 'SM.skip');
        const inst = recursive ? prefix.replace(/«rec_([^»]*)»/g, (_, g) => `(${ci.recArgs.split(/ (?=\(fun)/)[parts.findIndex(x => x.name === g)]})`) : prefix;
        return `namespace ${q(p.name)}\n\n/-- ${doc} -/\ndef ${nm} ${p.pBinders}${outer ? `${ci.loops.find(l => l.k === outer)?.kind === 'forOf' ? ' (iteration : Nat)' : ''} (sOuter : State)` : ''} : Option State :=\n  match ((${inst} : SM State R Unit) (${outer ? 'sOuter' : ci.init} : State) : Res State R Unit) with\n  | .ok () s => some s\n  | _ => none\n\nend ${q(p.name)}`;
      };
      /** Whether a loop's body contains a statement of kind `k`. */
      const without = (l: CPart['contractInfo']['loops'][number], k: ts.SyntaxKind) => {
        let found = false;
        const scan = (n: ts.Node) => {
          if (n.kind === k) found = true;
          ts.forEachChild(n, scan);
        };
        scan(l.node.statement);
        return !found;
      };
      const context = (node: ts.Node) => {
        const r = ci.route(node);
        const outer = ci.loops.find(l => l.k === r.outer);
        const O = `${q(p.name)}.loop_${r.outer}`;
        return { ...r, outer,
          binders: outer?.kind === 'forOf' ? ` (s₀ : ${q(p.name)}.State) (iteration : Nat) (sOuter : ${q(p.name)}.State) (hframe : ${O}.frame ${xs.join(' ')} s₀ sOuter) (hinv : ${inv(outer, 's₀')}iteration sOuter) (hcond : iteration < (${O}.array sOuter).size)` : outer ? ` (s₀ sOuter : ${q(p.name)}.State) (hframe : ${O}.frame ${xs.join(' ')} s₀ sOuter) (hinv : ${inv(outer, 's₀')}sOuter) (hcond : ${O}.cond sOuter = some true)` : '',
          unfold: outer ? `${O}.frame, ${O}.invariant, ${outer.kind === 'forOf' ? `${O}.array, ${O}.set` : `${O}.cond`}, ` : '',
          start: outer ? `${outer.kind === 'forOf' ? ' iteration' : ''} sOuter` : '',
          previous: ci.loops.filter(l => l.node.end <= node.pos && ci.route(l.node).outer === r.outer),
        };
      };
      for (const l of ci.loops) {
        const L = `${q(p.name)}.loop_${l.k}`;
        out.push(at(l.node, `/-- The invariant of the loop ${l.k} of \`${p.name}\`. -/\ndef ${L}.invariant ${invArgs(l) ? p.pBinders : ''} ${snapshots(l) ? `(snapshot : ${q(p.name)}.State) ` : ''}${l.kind === 'forOf' ? '(iteration : Nat) ' : ''}(s : ${q(p.name)}.State) : Prop :=\n  ${ci.invariant(l)}`));
      }
      // The entry theorem of an inner loop takes the enclosing loop's test `hcond` before the model stage simplifies it.
      const captureEntries = (ls: CPart['contractInfo']['loops']) => ls.filter(j => ci.route(j.node).outer).map(j => {
        const parent = ci.loops.find(l => l.k === ci.route(j.node).outer)!;
        return `all_goals try have hinit_loop_${j.k} := ${q(p.name)}.loop_${j.k}.init ${hypArgs} s₀ ${parent.kind === 'forOf' ? 'iteration ' : ''}sOuter hframe hinv hcond`;
      }).join('\n  ');
      // Loops.
      for (const l of ci.loops) {
        const L = `${q(p.name)}.loop_${l.k}`;
        const pos = str(position(l.node));
        const ctx = context(l.node);
        const children = ci.loops.filter(j => ci.route(j.node).outer === l.k);
        out.push(at(l.node, prefixDef(`loop_${l.k}.entry`, [...ctx.models, ...l.init], ctx.outer?.k, `The state at the loop ${l.k} of \`${p.name}\`${l.init.length ? ', after the declaration of its head' : ''}.`)));
        const recB = recursive ? ' ' + ci.recArgs.split(/ (?=\(fun)/).map((_, i) => `(${q('rec_' + parts[i].name)} : ${argTypes(parts[i].info).join(' → ')} → Option (${parts[i].info.outType}))`).join(' ') : '';
        if (without(l, ts.SyntaxKind.BreakStatement)) out.push(at(l.node, `/-- The body of the loop ${l.k} of \`${p.name}\` has no \`break\`. -/\ntheorem ${L}.no_break${recB}${ci.cbBinders} (s s' : ${q(p.name)}.State) (lb : Option String) : (${L}.body${recursive ? ' ' + parts.map(g => q('rec_' + g.name)).join(' ') : ''}${ci.cbNames} s = .brk lb s') = False :=\n  eq_false (by unfold ${L}.body${ci.loops.filter(j => l.node.pos < j.node.pos && j.node.end < l.node.end).map(j => ` ${q(p.name)}.loop_${j.k}.body`).join('')}; ts_no_break)`));
        if (without(l, ts.SyntaxKind.ReturnStatement)) out.push(at(l.node, `/-- The body of the loop ${l.k} of \`${p.name}\` has no \`return\`. -/\ntheorem ${L}.no_return${recB}${ci.cbBinders} (s s' : ${q(p.name)}.State) (v : ${q(p.name)}.R) : (${L}.body${recursive ? ' ' + parts.map(g => q('rec_' + g.name)).join(' ') : ''}${ci.cbNames} s = .ret v s') = False :=\n  eq_false (by unfold ${L}.body${ci.loops.filter(j => l.node.pos < j.node.pos && j.node.end < l.node.end).map(j => ` ${q(p.name)}.loop_${j.k}.body`).join('')}; ts_no_return)`));
        const body = `(${L}.body${recursive ? ' ' + ci.recArgs : ''}${ci.cbNames})`;
        if (l.kind === 'forOf') {
          const I = `(fun iteration s => ${L}.frame ${xs.join(' ')} s₀ s ∧ ${inv(l, 's₀')}iteration s)`;
          out.push(at(l.node, `ts_obligation ${L}.init ${file} ${pos} "loop invariant on entry" [${loopDeps(ctx.previous)}] ${binders}${ctx.binders} :\n  ∀ s, ${L}.entry ${xs.join(' ')}${ctx.start} = some s → ${L}.frame ${xs.join(' ')} s s ∧ ${inv(l, 's')}0 s := by\n  intro s hs\n  ${auto(`${captureEntries(ctx.previous)}\n  simp only [${ctx.unfold}${L}.entry, ${L}.frame, ${L}.invariant] at *; `, ctx.previous)}`));
          out.push(at(l.node, `ts_obligation ${L}.preserved ${file} ${pos} "loop invariant preservation" [${loopDeps(children)}] ${binders} (s₀ : ${q(p.name)}.State) (iteration : Nat) (sOuter : ${q(p.name)}.State) (hframe : ${L}.frame ${xs.join(' ')} s₀ sOuter) (hinv : ${inv(l, 's₀')}iteration sOuter) :\n  iteration ≤ (${L}.array sOuter).size ∧ SM.ForOfStep ${L}.array ${L}.set ${body} ${I} iteration sOuter := by\n  ${auto(`${children.length ? `by_cases hcond : iteration < (${L}.array sOuter).size\n  ${captureEntries(children)}\n  all_goals ` : ''}simp only [SM.ForOfStep, ${L}.array, ${L}.set, ${L}.body, ${L}.frame, ${L}.invariant] at *; `, children)}`));
          out.push(at(l.node, `ts_theorem ${L}.exit ${pos} [${L}.preserved] ${binders} :\n  ∀ s₀ iteration s, ${L}.frame ${xs.join(' ')} s₀ s ∧ ${inv(l, 's₀')}iteration s → SM.ForOfExit ${L}.array ${L}.set ${body} ${I} (SM.forOf [] ${L}.array ${L}.set ${body} iteration s) := by\n  exact fun s₀ => SM.forOf_inv (fun iteration s h => ${L}.preserved ${hypArgs} s₀ iteration s h.1 h.2)`));
          continue;
        }
        out.push(at(l.node, `ts_obligation ${L}.init ${file} ${pos} "loop invariant on entry" [${loopDeps(ctx.previous)}] ${binders}${ctx.binders} :\n  ∀ s, ${L}.entry ${xs.join(' ')}${ctx.start} = some s → ${L}.frame ${xs.join(' ')} s s ∧ ${inv(l, 's')}s := by\n  intro s hs\n  ${auto(`${captureEntries(ctx.previous)}\n  simp only [${ctx.unfold}${L}.entry, ${L}.frame, ${L}.invariant] at *; `, ctx.previous)}`));
        const I = `(fun s => ${L}.frame ${xs.join(' ')} s₀ s ∧ ${inv(l, 's₀')}s)`;
        const step = l.kind === 'while' ? `SM.LoopStep ${L}.cond ${body} ${L}.measure ${I} s` : `SM.ForStep ${L}.cond ${L}.update ${body} ${L}.measure ${I} s`;
        out.push(at(l.node, `ts_obligation ${L}.preserved ${file} ${pos} "loop invariant preservation" [${loopDeps(children)}] ${binders} (s₀ s : ${q(p.name)}.State) (hframe : ${L}.frame ${xs.join(' ')} s₀ s) (hinv : ${inv(l, 's₀')}s) :\n  ${step} := by\n  ${auto(`${children.length ? `let sOuter := s\n  by_cases hcond : ${L}.cond sOuter = some true\n  ${captureEntries(children)}\n  all_goals ` : ''}simp only [SM.LoopStep, SM.ForStep, ${L}.cond, ${L}.body, ${L}.measure, ${L}.frame, ${L}.invariant${l.kind === 'for' ? `, ${L}.update` : ''}] at *; `, children)}`));
        const loopTerm = l.kind === 'while' ? `SM.whileLoop [] ${L}.measure (SM.lift ${L}.cond) ${body} s` : `SM.forLoop [] ${L}.measure (SM.lift ${L}.cond) ${L}.update ${body} s`;
        const exit = l.kind === 'while' ? `SM.LoopExit ${L}.cond ${body} ${I} (${loopTerm})` : `SM.LoopExit ${L}.cond ${body} ${I} (${loopTerm})`;
        out.push(at(l.node, `ts_theorem ${L}.exit ${pos} [${L}.preserved] ${binders} :\n  ∀ s₀ s, ${L}.frame ${xs.join(' ')} s₀ s ∧ ${inv(l, 's₀')}s → ${exit} := by\n  exact fun s₀ => SM.${l.kind === 'while' ? 'whileLoop_inv' : 'forLoop_inv'} (fun s h => ${L}.preserved ${hypArgs} s₀ s h.1 h.2)`));
      }
      // Calls of functions with contracts. A call in a loop without invariant tags has no
      // obligation: proofs that run such a loop establish the callee's preconditions themselves.
      const counts = new Map<string, number>();
      const inUntaggedLoop = (node: ts.Node) => {
        for (let n = node.parent; n && n !== p.f; n = n.parent) {
          if ((ts.isWhileStatement(n) || ts.isForStatement(n) || ts.isForOfStatement(n)) && !ci.loops.some(l => l.node === n)) return true;
        }
        return false;
      };
      for (const cs of ci.callSites) {
        if (!contractNames.has(cs.g) || specFnNames.has(cs.g) || inUntaggedLoop(cs.node) || !specAt(parts.find(x => x.name === cs.g) ?? partOf.get(cs.g)!, cs.args, 'r').req.length) continue;
        const k = (counts.get(cs.g) ?? 0) + 1;
        counts.set(cs.g, k);
        const ctx = context(cs.node);
        const gp = parts.find(x => x.name === cs.g) ?? partOf.get(cs.g)!;
        const gc = specAt(gp, cs.args, 'r');
        const nmAt = `at_${cs.g}_${k}`;
        if (!out.some(o => o.includes(`def ${nmAt} `) && o.includes(`namespace ${q(p.name)}`))) out.push(at(p.f, prefixDef(nmAt, ctx.models, ctx.outer?.k, `The state at the call ${k} of \`${cs.g}\` in \`${p.name}\`.`)));
        const binds = cs.binds.map(b => {
          const m = /^\((.*)\)\.bind fun (\S+) =>$/s.exec(b)!;
          const model = recursive ? m[1].replace(/«rec_([^»]*)»/g, (_, g) => `(${ci.recArgs.split(/ (?=\(fun)/)[parts.findIndex(x => x.name === g)]})`) : m[1];
          return `∀ ${m[2]}, (${model}) = some ${m[2]} → `;
        }).join('');
        const N = `${q(p.name)}.${q(cs.g + '_' + k)}.requires`;
        out.push(at(cs.node, `ts_obligation ${N} ${file} ${str(position(cs.node))} "precondition of ${cs.g}" [${loopDeps(ctx.previous)}] ${binders}${ctx.binders} :\n  ∀ s, ${q(p.name)}.${nmAt} ${xs.join(' ')}${ctx.start} = some s → ${binds}${conj([...gc.ok, ...gc.req])} := by\n  intro s hs\n  ${auto(`${captureEntries(ctx.previous)}\n  simp only [${ctx.unfold}${q(p.name)}.${nmAt}] at *; `, ctx.previous)}`));
      }
      // The function's contract.
      const pos = str(position(p.f));
      out.push(at(p.f, `ts_obligation ${q(p.name)}.returns ${file} ${pos} "termination without leaving the model" [${loopDeps(ci.loops.filter(l => !ci.route(l.node).outer))}] ${binders} :\n  ∃ r, ${q(p.name)} ${xs.join(' ')} = some r := by\n  ${auto(`unfold ${q(p.name)}\n  `, ci.loops.filter(l => !ci.route(l.node).outer))}`));
      c.postNames.forEach((nmP, i) => {
        const t = ci.fc.ensures[i];
        const instance = p.info.params.find(v => `invariant_${v.name}` === nmP);
        const where = t ? t.expr : instance ? instance.node : classOf.get(p.f)!.node;
        const what = t ? 'postcondition `' + t.text + '`' : instance ? `class invariant of ${instance.name}` : 'class invariant';
        out.push(at(where, `ts_obligation ${q(p.name)}.${nmP} ${file} ${str(position(where))} ${str(what)} [${loopDeps(ci.loops.filter(l => !ci.route(l.node).outer))}] ${binders} :\n  ∀ r, ${q(p.name)} ${xs.join(' ')} = some r → ${c.post[i]} := by\n  intro r hr\n  ${auto(`unfold ${q(p.name)} at ${recursive ? 'hr' : '*'}\n  `, ci.loops.filter(l => !ci.route(l.node).outer))}`));
      });
    }
    // The `_spec` theorems.
    const oblig = (p: CPart) => [`${q(p.name)}.returns`, ...specAt(p, names(p), 'r').postNames.map(n => `${q(p.name)}.${n}`)];
    const hypNames = (p: CPart) => { const c = specAt(p, names(p), 'r'); return [...c.ok.map((_, i) => q('hok_' + i)), ...c.reqNames.map(q)]; };
    const combine = (p: CPart, ihArgs: string) => {
      const args = `${names(p).join(' ')} ${hypNames(p).join(' ')} ${ihArgs}`;
      const c = specAt(p, names(p), 'r');
      const posts = c.postNames;
      const lengths = c.sizes.map(s => `by have h := ${q(p.name)}.${posts[s.index]} ${args} r hr; simpa only [Array.length_toList] using h.length_eq`);
      return `obtain ⟨r, hr⟩ := ${q(p.name)}.returns ${args}\n  exact ⟨r, hr, ${posts.length ? [...posts.map(n => `${q(p.name)}.${n} ${args} r hr`), ...lengths].join(', ') : 'trivial'}⟩`;
    };
    if (!recursive) {
      const p = parts[0];
      const c = specAt(p, names(p), 'r');
      out.push(at(p.f, `ts_theorem ${q(p.name + '_spec')} ${str(position(p.f))} [${oblig(p).join(', ')}] ${p.pBinders} ${hypNames(p).map((h, i) => `(${h} : ${[...c.ok, ...c.req][i]})`).join(' ')} :\n  ∃ r, ${q(p.name)} ${names(p).join(' ')} = some r ∧ ${conj(specPost(c))} := by\n  ${combine(p, '')}`));
    } else {
      const lt = q(parts[0].name + '_spec_lt');
      const stmt = parts.map(p => `(${specProp(p, names(p), 'n')})`).join(' ∧\n    ');
      const cases = parts.map((p, i) => {
        const c = specAt(p, names(p), 'r');
        const ihs = parts.map((g, j) => {
          const gc = specAt(g, prime(g), 'r');
          const hs = [...gc.ok, ...gc.req].map((_, m) => `h${m}`);
          const proj = parts.length > 1 ? projection(j + 1, parts.length, 'ih') : 'ih';
          return `(fun ${prime(g).join(' ')} ${hs.join(' ')} hlt' => ${proj} ${prime(g).join(' ')} ${hs.join(' ')} (by omega))`;
        }).join(' ');
        return `  · intro ${names(p).join(' ')} ${[...c.ok, ...c.req].map((_, m) => hypNames(p)[m]).join(' ')} hlt\n  ${indent(combine(p, ihs), 2)}`;
      });
      out.push(at(parts[0].f, `ts_theorem ${lt} ${str(position(parts[0].f))} [${parts.flatMap(oblig).join(', ')}] (n : Nat) :\n    ${stmt} := by\n  induction n with\n  | zero => exact ${parts.length > 1 ? '⟨' : ''}${parts.map(p => `fun ${names(p).join(' ')} ${hypNames(p).join(' ')} h => absurd h (Nat.not_lt_zero _)`).join(', ')}${parts.length > 1 ? '⟩' : ''}\n  | succ n ih =>\n  ${parts.length > 1 ? `refine ⟨${parts.map(() => '?_').join(', ')}⟩` : 'show _'}\n${cases.join('\n')}`));
      parts.forEach((p, i) => {
        const c = specAt(p, names(p), 'r');
        out.push(at(p.f, `ts_theorem ${q(p.name + '_spec')} ${str(position(p.f))} [${lt}] ${p.pBinders} ${hypNames(p).map((h, k) => `(${h} : ${[...c.ok, ...c.req][k]})`).join(' ')} :\n  ∃ r, ${q(p.name)} ${names(p).join(' ')} = some r ∧ ${conj(specPost(c))} := by\n  exact ${parts.length > 1 ? projection(i + 1, parts.length, `(${lt} _)`) : `${lt} _`} ${names(p).join(' ')} ${hypNames(p).join(' ')} (Nat.lt_succ_self _)`));
      });
    }
    for (const p of parts) {
      specNames.add(p.name);
      contractNames.add(p.name);
      partOf.set(p.name, p);
    }
    return out;
  }

  function isAssign(k: ts.SyntaxKind) { return k >= ts.SyntaxKind.FirstAssignment && k <= ts.SyntaxKind.LastAssignment; }
}

/** Binders made implicit: the outermost parentheses become braces. */
function implicit(binders: string): string {
  let depth = 0, out = '';
  for (const ch of binders) {
    if (ch === '(') out += depth++ === 0 ? '{' : ch;
    else if (ch === ')') out += --depth === 0 ? '}' : ch;
    else out += ch;
  }
  return out;
}

/** The `i`-th component (from 1) of a conjunction of `n`. */
function projection(i: number, n: number, h: string): string {
  return i === n ? `${h}${'.2'.repeat(i - 1)}` : `${h}${'.2'.repeat(i - 1)}.1`;
}

/** `Array(n).fill(v)` or `new Array(n).fill(v)`, and `….map(() => row)` of it. */
function fillOf(e: ts.Expression): { length: ts.Expression; value: ts.Expression; isNew: boolean; map?: ts.Expression } | undefined {
  e = strip(e);
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'map' && e.arguments.length === 1) {
    const inner = fillOf(e.expression.expression);
    const cb = strip(e.arguments[0]);
    if (!inner || inner.map || !ts.isArrowFunction(cb) || cb.parameters.length || ts.isBlock(cb.body)) return undefined;
    return { ...inner, map: cb.body as ts.Expression };
  }
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression) || e.expression.name.text !== 'fill' || e.arguments.length !== 1) return undefined;
  const a = strip(e.expression.expression);
  if (!(ts.isCallExpression(a) || ts.isNewExpression(a)) || !ts.isIdentifier(a.expression) || a.expression.text !== 'Array' || a.arguments?.length !== 1) return undefined;
  return { length: a.arguments[0], value: e.arguments[0], isNew: ts.isNewExpression(a) };
}

/** The Lean syntax of a deep expression node. */
function leanExpr(node: unknown): string {
  if (node === null) return 'none';
  if (Array.isArray(node)) return `[${node.map(leanExpr).join(', ')}]`;
  if (typeof node === 'string') return str(node);
  if (typeof node === 'boolean') return String(node);
  if (typeof node === 'object') {
    const n = node as { tag: string; args: unknown[] };
    if (n.tag === 'num') return `(.num ⟨0x${(n.args[0] as string)}⟩)`;
    return `(.${n.tag}${n.args.map(a => ' ' + leanExpr(a)).join('')})`;
  }
  return String(node);
}

/** Whether an expression reads only variables (`envOnly` in Lean). */
function envOnlyTs(e: ts.Expression): boolean {
  e = strip(e);
  if (ts.isIdentifier(e) || ts.isNumericLiteral(e) || e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return true;
  if (ts.isBinaryExpression(e)) return envOnlyTs(e.left) && envOnlyTs(e.right);
  if (ts.isPrefixUnaryExpression(e)) return envOnlyTs(e.operand);
  return false;
}

/** Whether `evalPure` and `evalP` compute an expression alike (`pureSyntax` in Lean). */
function pureSyntaxTs(e: ts.Expression): boolean {
  e = strip(e);
  if (ts.isIdentifier(e) || ts.isNumericLiteral(e) || ts.isStringLiteral(e) || e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword || e.kind === ts.SyntaxKind.NullKeyword) return true;
  if (ts.isPropertyAccessExpression(e)) return pureSyntaxTs(e.expression);
  if (ts.isElementAccessExpression(e)) return pureSyntaxTs(e.expression) && pureSyntaxTs(e.argumentExpression);
  return false;
}

function strip(e: ts.Expression): ts.Expression {
  while (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e)) e = e.expression;
  return e;
}

if (import.meta.url === pathToFileURL(resolve(process.argv[1] ?? '')).href) {
  try {
    const verified: Verified = new Map(process.argv.slice(3).map(a => {
      const m = /^--verified=(.*)=([^=]*)$/.exec(a);
      if (!m) throw new Error(`usage: verify.ts FILE [--verified=FILE=NAMESPACE ...], not ${a}`);
      return [m[1], m[2]];
    }));
    process.stdout.write(generate(process.argv[2], verified));
  } catch (e) {
    process.stderr.write(`${(e as Error).message}\n`);
    process.exit(1);
  }
}
