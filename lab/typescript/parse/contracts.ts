import ts from 'typescript';
import { dirname, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { translateModule } from './ts2ast.ts';

/** A contract tag with its expression, parsed in place: the expression's node positions are positions in the module. */
export type Tag = { kind: 'requires' | 'ensures' | 'invariant' | 'decreases'; expr: ts.Expression; text: string };
export type FunctionContract = { requires: Tag[]; ensures: Tag[]; decreases: Tag | undefined; spec: boolean; noinvariant: boolean };
/** A function declaration or arrow, or a constructor, method or getter of a class. */
export type Callable = ts.ArrowFunction | ts.FunctionDeclaration | ts.MethodDeclaration | ts.ConstructorDeclaration | ts.GetAccessorDeclaration;
export type LoopContract = { invariant: Tag[]; decreases: Tag | undefined };
export type Loop = ts.WhileStatement | ts.ForStatement | ts.ForOfStatement;
export type Contracts = { functions: Map<ts.Node, FunctionContract>; loops: Map<Loop, LoopContract>; classes: Map<ts.ClassDeclaration, Tag[]> };
type Fail = (node: ts.Node, message: string) => never;

/** The ambient declaration of the contract vocabulary. */
export const specFile = resolve(dirname(fileURLToPath(import.meta.url)), 'spec.d.ts');

const options: ts.CompilerOptions = { strict: true, noEmit: true, types: [], target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleDetection: ts.ModuleDetectionKind.Force };

/** Parses a tag's text as a TypeScript expression at its position in the module: everything before it is blanked, and the JSDoc line prefixes inside it become spaces. */
function parseTag(source: ts.SourceFile, tag: ts.JSDocTag, kind: Tag['kind'], fail: Fail): Tag {
  const start = tag.tagName.end;
  const region = source.text.slice(start, tag.end).replace(/(\n[ \t]*)\*(?!\/)/g, '$1 ').replace(/\*\//g, '  ');
  if (!/^\s/.test(region) || !region.trim()) fail(tag, `@${kind} requires an expression`);
  const text = source.text.slice(0, start).replace(/[^\n]/g, ' ') + '(' + region.slice(1) + ')';
  const file = ts.createSourceFile(source.fileName, text, ts.ScriptTarget.ESNext, true, ts.ScriptKind.TS);
  const s = file.statements[0];
  const diagnostics = (file as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics;
  if (diagnostics.length || file.statements.length !== 1 || !ts.isExpressionStatement(s) || !ts.isParenthesizedExpression(s.expression)) return fail(tag, `@${kind} requires one TypeScript expression`);
  return { kind, expr: s.expression.expression, text: region.trim().replace(/\s+/g, ' ') };
}

/** Reads the contract tags of a module's functions, classes and loops. */
export function readContracts(source: ts.SourceFile, fail: Fail): Contracts {
  const functions = new Map<ts.Node, FunctionContract>(), loops = new Map<Loop, LoopContract>(), classes = new Map<ts.ClassDeclaration, Tag[]>();
  const visit = (node: ts.Node) => {
    const target = ts.isVariableStatement(node) && node.declarationList.declarations.length === 1
      ? node.declarationList.declarations[0].initializer : node;
    const callable = target && isCallable(target) ? target : undefined;
    for (const doc of (node as { jsDoc?: ts.JSDoc[] }).jsDoc ?? []) for (const tag of doc.tags ?? []) {
      const name = tag.tagName.text;
      if (!['requires', 'ensures', 'invariant', 'decreases', 'spec', 'noinvariant'].includes(name)) continue;
      if (ts.isClassDeclaration(node)) {
        if (name !== 'invariant') fail(tag, `@${name} annotates functions and methods`);
        classes.set(node, [...(classes.get(node) ?? []), parseTag(source, tag, 'invariant', fail)]);
      } else if (callable) {
        const c = functions.get(callable) ?? { requires: [], ensures: [], decreases: undefined, spec: false, noinvariant: false };
        functions.set(callable, c);
        if (name === 'spec' || name === 'noinvariant') {
          if (tag.comment) fail(tag, `@${name} takes no expression`);
          if (name === 'spec') c.spec = true;
          else if (!ts.isMethodDeclaration(node) || !(ts.getCombinedModifierFlags(node) & (ts.ModifierFlags.Private | ts.ModifierFlags.Protected))) fail(tag, '@noinvariant annotates private and protected methods');
          else c.noinvariant = true;
        } else if (name === 'invariant') fail(tag, '@invariant annotates classes and while, for and for-of loops');
        else if (name === 'decreases') {
          if (c.decreases) fail(tag, 'a function has at most one @decreases');
          c.decreases = parseTag(source, tag, name, fail);
        } else c[name as 'requires' | 'ensures'].push(parseTag(source, tag, name as 'requires' | 'ensures', fail));
      } else if (ts.isWhileStatement(node) || ts.isForStatement(node) || ts.isForOfStatement(node)) {
        if (name !== 'invariant' && name !== 'decreases') fail(tag, `@${name} annotates functions and methods`);
        const c = loops.get(node) ?? { invariant: [], decreases: undefined };
        loops.set(node, c);
        if (name === 'decreases') {
          if (c.decreases) fail(tag, 'a loop has at most one @decreases');
          c.decreases = parseTag(source, tag, name, fail);
        } else c.invariant.push(parseTag(source, tag, name, fail));
      } else fail(tag, `@${name} annotates functions, arrows, classes, methods and while, for and for-of loops`);
    }
    ts.forEachChild(node, visit);
  };
  visit(source);
  return { functions, loops, classes };
}

export function isCallable(node: ts.Node): node is Callable {
  return ts.isArrowFunction(node) || ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node) || ts.isConstructorDeclaration(node) || ts.isGetAccessorDeclaration(node);
}

/** The variables a contract expression binds with `forall` and `exists`. */
function binders(e: ts.Node): string[] {
  const names = new Set<string>();
  const visit = (n: ts.Node) => {
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && ['forall', 'exists'].includes(n.expression.text) && n.arguments[0] && ts.isIdentifier(n.arguments[0])) names.add(n.arguments[0].text);
    ts.forEachChild(n, visit);
  };
  visit(e);
  return [...names];
}

/** Type-checks every contract expression with `tsc`: each becomes a block in a copy of the module, at the start of its function's body, before its loop, or at the start of the body of a loop whose head declares variables, with `result` and the quantified variables declared, under the ambient `spec.d.ts`; a class invariant becomes a method at the start of its class's body, and an expression arrow wraps its result in checking blocks. */
export function checkContracts(file: string, source: ts.SourceFile, contracts: Contracts): void {
  type Check = { at: number; tag: Tag; prefix: string; suffix: string; start: number };
  const checks: Check[] = [];
  const closings: { at: number; text: string }[] = [];
  const add = (at: number, tag: Tag, result: string, method = false, expressionEnd?: number) => {
    const declared = [...(result ? [`let result!: ${result};`] : []), ...binders(tag.expr).map(b => `let ${b}!: number;`)];
    checks.push({ at, tag, prefix: `${expressionEnd === undefined ? '' : '(() => '}${method ? `__invariant${checks.length}() ` : ''}{ ${declared.join(' ')} const contract: ${tag.kind === 'decreases' ? 'number' : 'boolean'} = (`, suffix: expressionEnd === undefined ? '); }' : '); return ', start: 0 });
    if (expressionEnd !== undefined) closings.push({ at: expressionEnd, text: '; })()' });
  };
  for (const [f, c] of contracts.functions) {
    if (!isCallable(f) || !f.body) continue;
    if (ts.isFunctionDeclaration(f) && !f.type) continue;
    // A constructor's postconditions are checked where its body ends, with its fields assigned.
    for (const t of [...c.requires, ...c.ensures, ...(c.decreases ? [c.decreases] : [])]) add(t.kind === 'ensures' && ts.isConstructorDeclaration(f) ? f.body.end - 1 : f.body.getStart() + (ts.isBlock(f.body) ? 1 : 0), t, t.kind === 'ensures' && f.type ? f.type.getText(source) : '', false, ts.isBlock(f.body) ? undefined : f.body.end);
  }
  for (const [k, tags] of contracts.classes) for (const t of tags) add(k.members.pos, t, '', true);
  // The head of a `for (let …)` loop declares variables its invariant may mention: those tags are
  // checked at the start of the body, where they are in scope.
  const loopStart = (l: ts.Node) => ts.isForStatement(l) && l.initializer && ts.isVariableDeclarationList(l.initializer)
    ? l.statement.getStart() + (ts.isBlock(l.statement) ? 1 : 0) : l.getStart();
  for (const [l, c] of contracts.loops) for (const t of [...c.invariant, ...(c.decreases ? [c.decreases] : [])]) add(loopStart(l), t, '');
  checks.sort((a, b) => a.at - b.at);
  let text = '', last = 0;
  for (const c of [...checks, ...closings].sort((a, b) => a.at - b.at)) {
    if ('text' in c) { text += source.text.slice(last, c.at) + c.text; last = c.at; continue; }
    const expr = c.tag.expr.getSourceFile().text.slice(c.tag.expr.getStart(), c.tag.expr.end);
    text += source.text.slice(last, c.at) + c.prefix;
    c.start = text.length;
    text += expr + c.suffix;
    last = c.at;
  }
  text += source.text.slice(last);
  const host = ts.createCompilerHost(options);
  const read = host.getSourceFile;
  host.getSourceFile = (name, language, ...rest) => resolve(name) === file ? ts.createSourceFile(name, text, language) : read.call(host, name, language, ...rest);
  const program = ts.createProgram([file, specFile], options, host);
  const errors: string[] = [];
  for (const d of ts.getPreEmitDiagnostics(program)) {
    if (!d.file || resolve(d.file.fileName) !== file || d.start === undefined) continue;
    const c = checks.find(c => c.start - c.prefix.length <= d.start! && d.start! < c.start + c.tag.expr.end - c.tag.expr.getStart() + c.suffix.length);
    if (!c) continue;
    const offset = Math.min(Math.max(d.start - c.start, 0), c.tag.expr.end - c.tag.expr.getStart() - 1);
    const p = source.getLineAndCharacterOfPosition(c.tag.expr.getStart() + offset);
    errors.push(`${file}:${p.line + 1}:${p.character + 1}: @${c.tag.kind}: ${ts.flattenDiagnosticMessageText(d.messageText, '\n')}`);
  }
  if (errors.length) throw new Error(errors.join('\n'));
}

/** The module with its contracts, each with the encoding of its expression in the module's syntax. */
export function contractsJson(file: string): unknown {
  const tr = translateModule(file);
  const contracts = readContracts(tr.source, tr.fail);
  checkContracts(tr.file, tr.source, contracts);
  const position = (n: ts.Node) => {
    const p = tr.source.getLineAndCharacterOfPosition(n.getStart());
    return [p.line + 1, p.character + 1];
  };
  const entry = (on: string, t: Tag, loop?: ts.Node) => ({ kind: t.kind, on, ...(loop ? { loop: position(loop) } : {}), position: position(t.expr), text: t.text, expr: tr.expression(t.expr) });
  const callableName = (f: ts.Node): string => ts.isArrowFunction(f) && ts.isVariableDeclaration(f.parent) ? f.parent.name.getText() : ts.isConstructorDeclaration(f) ? `${callableName(f.parent)}.constructor` : (ts.isFunctionDeclaration(f) || ts.isClassDeclaration(f)) && f.name ? f.name.text : `${callableName(f.parent)}.${(f as ts.MethodDeclaration).name.getText()}`;
  const enclosing = (n: ts.Node): string => isCallable(n) ? callableName(n) : enclosing(n.parent);
  return {
    file: tr.file,
    module: tr.module,
    contracts: [
      ...[...contracts.classes].flatMap(([k, tags]) => tags.map(t => entry(k.name!.text, t))),
      ...[...contracts.functions].flatMap(([f, c]) => [...c.requires, ...c.ensures, ...(c.decreases ? [c.decreases] : [])].map(t => entry(callableName(f), t))),
      ...[...contracts.loops].flatMap(([l, c]) => [...c.invariant, ...(c.decreases ? [c.decreases] : [])].map(t => entry(enclosing(l), t, l))),
    ],
    spec: [...contracts.functions].filter(([, c]) => c.spec).map(([f]) => callableName(f)),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    if (process.argv.length !== 3) throw new Error('usage: node contracts.ts FILE.ts');
    console.log(JSON.stringify(contractsJson(process.argv[2])));
  } catch (e) {
    console.error(e instanceof Error ? e.message : String(e)); process.exitCode = 1;
  }
}
