import ts from 'typescript';
import { numberBits } from './serialize.mjs';
import { spawnSync } from 'node:child_process';
import { existsSync, statSync, realpathSync } from 'node:fs';
import { dirname, relative, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { translateTyped } from './typed.ts';
import { compilerOptions, erasedDeclaration, formatDiagnostics, projectArgs } from './project.ts';

type Node = { tag: string; args: unknown[] };
type Chain = ts.PropertyAccessExpression | ts.ElementAccessExpression | ts.CallExpression;
const n = (tag: string, ...args: unknown[]): Node => ({ tag, args });
const units = (s: string): number[] => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const binary = new Map<string, string>(Object.entries({
  '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'rem', '**': 'exp',
  '<': 'lt', '>': 'gt', '<=': 'le', '>=': 'ge', '===': 'strictEq', '!==': 'strictNe',
  '==': 'looseEq', '!=': 'looseNe', '&': 'bitAnd', '|': 'bitOr', '^': 'bitXor',
  '<<': 'shl', '>>': 'sar', '>>>': 'shr', 'instanceof': 'instanceof', 'in': 'in',
}));

type ImportEntry = { moduleRequest: string; importName: Node; localName: string };
type IndirectExport = { exportName: string; moduleRequest: string; importName: Node };
type Module = { body: Node[]; requests: string[]; imports: ImportEntry[]; exports: string[][]; indirectExports: IndirectExport[]; starExports: string[] };

/** A translated module with what typed mode needs: the TypeScript node each syntax node comes
from, the declaration naming each request first, and the program; and the expression translator,
for contract expressions. */
export type Translation = { module: Module; origins: Map<Node, ts.Node>; requestNodes: ts.Node[]; checker: ts.TypeChecker; program: ts.Program; source: ts.SourceFile; file: string; fail: (node: ts.Node, message: string) => never; expression: (node: ts.Expression) => Node };

/** A translated module graph: its modules, the entry first, and for each module the index of the
module each of its requests resolves to. */
export type ProgramTranslation = { modules: Translation[]; resolved: [string, number][][] };

/** The program encoding of `JS.Program`, with paths relative to the entry module's directory. */
export function translate(file: string, project?: string) {
  const p = translateProgram(file, project);
  const root = dirname(p.modules[0].file);
  return { modules: p.modules.map((t, i) => ({ file: relative(root, t.file), module: t.module, resolved: p.resolved[i] })) };
}

/** The entry module of a file's module graph. */
export function translateModule(file: string, project?: string): Translation {
  return translateProgram(file, project).modules[0];
}

function location(source: ts.SourceFile, node: ts.Node): string {
  const p = source.getLineAndCharacterOfPosition(node.getStart(source));
  return `${source.fileName}:${p.line + 1}:${p.character + 1}`;
}

/** The module a relative specifier of a JavaScript module names: exactly the file it denotes. */
function resolveSpecifier(source: ts.SourceFile, specifier: ts.StringLiteral): string {
  const spec = specifier.text;
  if (!spec.startsWith('./') && !spec.startsWith('../')) throw new Error(`${location(source, specifier)}: only relative module specifiers are supported`);
  const target = resolve(dirname(source.fileName), spec);
  if (!existsSync(target) || !statSync(target).isFile() || !/\.(ts|js)$/.test(target) || /\.d\.ts$/.test(target)) throw new Error(`${location(source, specifier)}: cannot find module '${spec}'`);
  return realpathSync(target);
}

/** The module specifiers of a module's import and export declarations that are evaluated. */
function specifiers(source: ts.SourceFile, runtime: (node: ts.Node) => boolean): ts.StringLiteral[] {
  return source.statements.flatMap(s => (ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && runtime(s) && s.moduleSpecifier && ts.isStringLiteral(s.moduleSpecifier) ? [s.moduleSpecifier] : []);
}

/** The nodes of a program's modules that TypeScript emits as ECMAScript module syntax: in
TypeScript modules, the import and export declarations and specifiers it does not erase as types or
as unused; in JavaScript modules, every node. */
function emittedNodes(program: ts.Program, options: ts.CompilerOptions): (node: ts.Node) => boolean {
  const emitter = ts.createProgram(program.getRootFileNames(), { ...options, noEmit: false, noEmitOnError: false, emitDeclarationOnly: false, declaration: false, module: ts.ModuleKind.ESNext }, undefined, program);
  const kept = new Set<string>();
  const key = (node: ts.Node) => `${node.getSourceFile().fileName}:${node.kind}:${node.pos}:${node.end}`;
  const visit = (node: ts.Node): void => {
    const original = ts.getOriginalNode(node);
    if (original.pos >= 0 && original.getSourceFile()) kept.add(key(original));
    ts.forEachChild(node, visit);
  };
  for (const source of emitter.getSourceFiles()) {
    if (source.isDeclarationFile || !source.fileName.endsWith('.ts')) continue;
    emitter.emit(source, () => {}, undefined, false, { after: [() => file => { file.statements.forEach(visit); return file; }] });
  }
  return node => node.getSourceFile().fileName.endsWith('.js') || kept.has(key(node));
}

/** Translates a file and the modules it evaluates, transitively. A TypeScript entry module is
checked with its project, as one TypeScript program whose module resolution resolves the imports;
the import and export declarations TypeScript erases have no runtime meaning. A JavaScript entry
module and the modules it imports, by relative specifiers naming files exactly, get syntax and
ECMAScript module early-error checks. */
export function translateProgram(file: string, project?: string): ProgramTranslation {
  const entry = resolve(file);
  if (!/\.(ts|js)$/.test(entry) || /\.d\.ts$/.test(entry)) throw new Error(`${entry}:1:1: expected a .ts or .js module`);
  if (!existsSync(entry)) throw new Error(`${entry}:1:1: cannot read module`);
  const options = compilerOptions(entry, project);
  const typescript = entry.endsWith('.ts');
  const files = [realpathSync(entry)];
  const resolvedFiles: [string, string][][] = [];
  let program: ts.Program;
  let runtime: (node: ts.Node) => boolean;
  if (typescript) {
    program = ts.createProgram(files, options);
    const diagnostics = ts.getPreEmitDiagnostics(program);
    if (diagnostics.length) throw new Error(formatDiagnostics(diagnostics, entry));
    runtime = emittedNodes(program, options);
  } else {
    runtime = () => true;
    for (let i = 0; i < files.length; i++) {
      const source = ts.createSourceFile(files[i], ts.sys.readFile(files[i]) ?? '', ts.ScriptTarget.ESNext, true);
      for (const spec of specifiers(source, runtime)) {
        const target = resolveSpecifier(source, spec);
        if (!files.includes(target)) files.push(target);
      }
    }
    program = ts.createProgram(files, { ...options, allowJs: true, checkJs: false, noLib: true, noResolve: true });
    const diagnostics = files.flatMap(f => program.getSyntacticDiagnostics(program.getSourceFile(f)));
    if (diagnostics.length) throw new Error(formatDiagnostics(diagnostics, entry));
  }
  const sources: ts.SourceFile[] = [];
  for (let i = 0; i < files.length; i++) {
    const source = program.getSourceFile(files[i]) ?? (() => { throw new Error(`${files[i]}:1:1: cannot read module`); })();
    sources.push(source);
    const resolved: [string, string][] = [];
    for (const spec of specifiers(source, runtime)) {
      if (resolved.some(([s]) => s === spec.text)) continue;
      let target: string;
      if (typescript) {
        const module = ts.resolveModuleName(spec.text, source.fileName, options, ts.sys, undefined, undefined, ts.getModeForUsageLocation(source, spec, options)).resolvedModule;
        if (!module || module.isExternalLibraryImport || !/^\.(ts|js)$/.test(module.extension) || !program.getSourceFile(module.resolvedFileName)) throw new Error(`${location(source, spec)}: '${spec.text}' does not resolve to a .ts or .js module of the program`);
        target = realpathSync(module.resolvedFileName);
      } else target = resolveSpecifier(source, spec);
      resolved.push([spec.text, target]);
      if (!files.includes(target)) files.push(target);
    }
    resolvedFiles.push(resolved);
  }
  const checker = program.getTypeChecker();
  return {
    modules: sources.map(source => translateSource(source, checker, program, options, runtime)),
    resolved: resolvedFiles.map(r => r.map(([spec, target]) => [spec, files.indexOf(target)])),
  };
}

function translateSource(source: ts.SourceFile, checker: ts.TypeChecker, program: ts.Program, options: ts.CompilerOptions, runtime: (node: ts.Node) => boolean): Translation {
  const file = source.fileName;
  const origins = new Map<Node, ts.Node>();
  const at = <T extends Node>(origin: ts.Node, node: T): T => { origins.set(node, origin); return node; };
  function fail(node: ts.Node, message: string): never {
    throw new Error(`${location(source, node)}: ${message}`);
  }
  if (file.endsWith('.js')) {
    const check = spawnSync(process.execPath, ['--check', '--input-type=module'], { input: source.text, encoding: 'utf8' });
    if (check.error) throw check.error;
    if (check.status !== 0) {
      const location = /^\[stdin\]:(\d+)\n[^\n]*\n([ \t]*)\^/m.exec(check.stderr);
      const message = /SyntaxError: ([^\n]*)/.exec(check.stderr)?.[1] ?? 'invalid JavaScript module';
      throw new Error(`${file}:${location?.[1] ?? 1}:${(location?.[2].length ?? 0) + 1}: ${message}`);
    }
  }
  const isDefault = (node: ts.Node) => !!(ts.canHaveModifiers(node) && ts.getModifiers(node)?.some(m => m.kind === ts.SyntaxKind.DefaultKeyword));
  function modifiers(node: ts.Node) {
    if (ts.canHaveModifiers(node)) for (const m of ts.getModifiers(node) ?? []) {
      const member = ts.isPropertyDeclaration(node) || ts.isMethodDeclaration(node) || ts.isAccessor(node) || ts.isConstructorDeclaration(node);
      if (ts.isClassLike(node) && m.kind === ts.SyntaxKind.AbstractKeyword) continue;
      if (member && (m.kind === ts.SyntaxKind.PublicKeyword || m.kind === ts.SyntaxKind.PrivateKeyword || m.kind === ts.SyntaxKind.ProtectedKeyword || m.kind === ts.SyntaxKind.OverrideKeyword)) continue;
      if (ts.isPropertyDeclaration(node) && m.kind === ts.SyntaxKind.ReadonlyKeyword) continue;
      if (member && m.kind === ts.SyntaxKind.StaticKeyword) continue;
      if (m.kind === ts.SyntaxKind.AsyncKeyword && (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node))) continue;
      if (m.kind === ts.SyntaxKind.DefaultKeyword && (ts.isFunctionDeclaration(node) || ts.isClassDeclaration(node) || ts.isInterfaceDeclaration(node))) continue;
      if (m.kind !== ts.SyntaxKind.ExportKeyword) fail(m, `unsupported modifier ${m.getText(source)}`);
    }
    if (ts.canHaveDecorators(node) && ts.getDecorators(node)?.length) fail(node, 'decorators are unsupported');
  }
  function id(node: ts.Identifier): string {
    if (node.text === 'eval') fail(node, `${node.text} is unsupported`);
    return node.text;
  }
  function key(node: ts.PropertyName): Node {
    if (ts.isComputedPropertyName(node)) return n('computed', expr(node.expression));
    if (ts.isIdentifier(node) || ts.isStringLiteral(node)) return n('lit', units(node.text));
    if (ts.isNumericLiteral(node)) return n('lit', units(String(Number(node.text))));
    return fail(node, ts.isPrivateIdentifier(node) ? 'private names are unsupported' : 'unsupported property name');
  }
  function pattern(node: ts.Node): Node {
    return at(node, patternNode(node));
  }
  function patternNode(node: ts.Node): Node {
    if (ts.isIdentifier(node)) return n('ident', id(node));
    if (ts.isArrayBindingPattern(node) || ts.isArrayLiteralExpression(node)) {
      const elems: (Node | null)[] = []; let rest: Node | null = null;
      for (const e of node.elements) {
        if (ts.isOmittedExpression(e)) elems.push(null);
        else if (ts.isBindingElement(e)) {
          let p = pattern(e.name);
          if (e.initializer) p = n('default', p, expr(e.initializer));
          if (e.dotDotDotToken) rest = p; else elems.push(p);
        } else if (ts.isSpreadElement(e)) rest = pattern(e.expression);
        else elems.push(pattern(e));
      }
      return n('array', elems, rest);
    }
    if (ts.isObjectBindingPattern(node) || ts.isObjectLiteralExpression(node)) {
      const props: unknown[] = []; let rest: string | null = null;
      for (const e of ts.isObjectBindingPattern(node) ? node.elements : node.properties) {
        if (ts.isBindingElement(e)) {
          if (e.dotDotDotToken) {
            if (!ts.isIdentifier(e.name)) fail(e, 'object rest requires an identifier');
            rest = id(e.name); continue;
          }
          const k = e.propertyName ?? (ts.isIdentifier(e.name) ? e.name : fail(e, 'missing property name'));
          let p = pattern(e.name);
          if (e.initializer) p = n('default', p, expr(e.initializer));
          props.push([key(k), p]);
        } else if (ts.isShorthandPropertyAssignment(e)) {
          const p = at(e.name, n('ident', id(e.name)));
          props.push([key(e.name), e.objectAssignmentInitializer ? n('default', p, expr(e.objectAssignmentInitializer)) : p]);
        } else if (ts.isPropertyAssignment(e)) props.push([key(e.name), pattern(e.initializer)]);
        else if (ts.isSpreadAssignment(e) && ts.isIdentifier(e.expression)) rest = id(e.expression);
        else fail(e, 'unsupported binding property');
      }
      return n('object', props, rest);
    }
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken)
      return n('default', pattern(node.left), expr(node.right));
    return fail(node, 'unsupported binding pattern');
  }
  function func(node: ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration | ts.ConstructorDeclaration | ts.AccessorDeclaration): Node {
    return at(node, funcNode(node));
  }
  function funcNode(node: ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration | ts.ConstructorDeclaration | ts.AccessorDeclaration): Node {
    modifiers(node);
    const generator = 'asteriskToken' in node && !!node.asteriskToken;
    const async = !!(ts.canHaveModifiers(node) && ts.getModifiers(node)?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword));
    if (generator && async) fail(node, 'async generators are unsupported');
    if (!node.body) fail(node, 'a function must have a body');
    const params: Node[] = []; let rest: Node | null = null;
    for (const p of node.parameters) {
      modifiers(p);
      if (ts.isIdentifier(p.name) && p.name.text === 'this') continue;
      let pat = pattern(p.name);
      if (p.initializer) pat = n('default', pat, expr(p.initializer));
      if (p.dotDotDotToken) rest = pat; else params.push(pat);
    }
    const name = node.name && ts.isIdentifier(node.name) && (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node)) ? id(node.name) : null;
    const kind = ts.isArrowFunction(node) ? async ? 'asyncArrow' : 'arrow'
      : ts.isMethodDeclaration(node) ? generator ? 'generatorMethod' : async ? 'asyncMethod' : 'method'
      : ts.isAccessor(node) ? 'method'
      : ts.isConstructorDeclaration(node) ? isStatic(node) ? 'method' : 'classConstructor'
      : generator ? 'generator' : async ? 'async' : 'normal';
    return n('mk', name, params, rest, ts.isBlock(node.body) ? statements(node.body.statements) : [n('return', expr(node.body))], n(kind));
  }
  function elem(node: ts.Expression): Node {
    if (ts.isOmittedExpression(node)) return n('hole');
    return ts.isSpreadElement(node) ? n('spread', expr(node.expression)) : n('expr', expr(node));
  }
  function target(node: ts.Expression): Node {
    if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node) || ts.isSatisfiesExpression(node)) return target(node.expression);
    if (ts.isIdentifier(node)) return n('ident', id(node));
    if (ts.isOptionalChain(node) || (!ts.isPropertyAccessExpression(node) && !ts.isElementAccessExpression(node))) fail(node, 'expected a simple assignment target');
    return expr(node);
  }
  function isStatic(m: ts.Node) { return !!(ts.canHaveModifiers(m) && ts.getModifiers(m)?.some(x => x.kind === ts.SyntaxKind.StaticKeyword)); }
  function cls(node: ts.ClassLikeDeclaration): Node {
    modifiers(node);
    const ext = node.heritageClauses?.find(h => h.token === ts.SyntaxKind.ExtendsKeyword);
    let ctor: Node | null = null; const elems: Node[] = [];
    for (const m of node.members) {
      if (ts.canHaveDecorators(m) && ts.getDecorators(m)?.length) fail(m, 'decorators are unsupported');
      if (erasedDeclaration(m) || ts.isIndexSignatureDeclaration(m)) continue;
      modifiers(m);
      if (ts.isConstructorDeclaration(m)) {
        if (isStatic(m)) elems.push(n('method', true, n('method'), n('lit', units('constructor')), func(m)));
        else ctor = func(m);
        continue;
      }
      if (ts.isSemicolonClassElement(m)) continue;
      if (ts.isMethodDeclaration(m)) elems.push(n('method', isStatic(m), n('method'), key(m.name), func(m)));
      else if (ts.isGetAccessorDeclaration(m)) elems.push(n('method', isStatic(m), n('get'), key(m.name), func(m)));
      else if (ts.isSetAccessorDeclaration(m)) elems.push(n('method', isStatic(m), n('set'), key(m.name), func(m)));
      else if (ts.isPropertyDeclaration(m)) {
        if (ts.isPrivateIdentifier(m.name)) fail(m.name, 'private names are unsupported');
        const defineFields = file.endsWith('.js') || (options.useDefineForClassFields ?? (options.target ?? ts.ScriptTarget.ES5) >= ts.ScriptTarget.ES2022);
        if (!defineFields) {
          if (m.initializer) fail(m, 'assignment-style class field initialization is unsupported');
          if (ts.isComputedPropertyName(m.name)) fail(m, 'assignment-style computed class fields are unsupported');
          continue;
        }
        elems.push(n('field', isStatic(m), key(m.name), m.initializer ? expr(m.initializer) : null));
      }
      else fail(m, 'unsupported class element');
    }
    return n('mk', ext ? expr(ext.types[0].expression) : null, ctor, elems);
  }
  function assignTarget(node: ts.Expression): Node {
    while (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node) || ts.isSatisfiesExpression(node)) node = node.expression;
    if (ts.isArrayLiteralExpression(node)) return n('array', node.elements.map(e => {
      if (ts.isOmittedExpression(e)) return n('hole');
      if (ts.isSpreadElement(e)) return n('spread', assignTarget(e.expression));
      return n('expr', assignElement(e));
    }));
    if (ts.isObjectLiteralExpression(node)) return n('object', node.properties.map(p => {
      if (ts.isSpreadAssignment(p)) return n('spread', target(p.expression));
      if (ts.isPropertyAssignment(p)) return n('init', key(p.name), assignElement(p.initializer));
      if (ts.isShorthandPropertyAssignment(p)) return n('init', key(p.name), p.objectAssignmentInitializer ? n('assign', null, n('ident', id(p.name)), expr(p.objectAssignmentInitializer)) : n('ident', id(p.name)));
      return fail(p, 'unsupported assignment property');
    }));
    return target(node);
  }
  function assignElement(e: ts.Expression): Node {
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken) return n('assign', null, assignTarget(e.left), expr(e.right));
    return assignTarget(e);
  }
  function superContext(node: ts.Node, call: boolean): void {
    let child = node;
    for (let parent = node.parent; parent; child = parent, parent = parent.parent) {
      if (ts.isArrowFunction(parent)) continue;
      if (ts.isFunctionDeclaration(parent) || ts.isFunctionExpression(parent)) break;
      if ((ts.isMethodDeclaration(parent) || ts.isAccessor(parent) || ts.isConstructorDeclaration(parent)) && child !== parent.name) {
        if (!call) return;
        if (ts.isConstructorDeclaration(parent) && ts.isClassLike(parent.parent) && parent.parent.heritageClauses?.some(h => h.token === ts.SyntaxKind.ExtendsKeyword)) return;
        break;
      }
      if (ts.isPropertyDeclaration(parent) && child === parent.initializer) {
        if (!call) return;
        break;
      }
    }
    fail(node, call ? 'super calls require a derived constructor' : 'super properties require a method or field initializer');
  }
  function link(node: Chain): Node {
    if (ts.isPropertyAccessExpression(node)) {
      if (!ts.isIdentifier(node.name)) fail(node.name, 'private names are unsupported');
      return n('member', node.name.text);
    }
    if (ts.isElementAccessExpression(node)) return n('index', expr(node.argumentExpression));
    return n('call', node.arguments.map(elem));
  }
  function chain(node: Chain): Node {
    const links: Node[] = [];
    let cur = node;
    for (;;) {
      links.unshift(link(cur));
      if (cur.questionDotToken) return n('optionalChain', expr(cur.expression), links);
      let base: ts.Expression = cur.expression;
      while (ts.isNonNullExpression(base)) base = base.expression;
      if (!ts.isPropertyAccessExpression(base) && !ts.isElementAccessExpression(base) && !ts.isCallExpression(base)) fail(cur, 'expected an optional chain link');
      cur = base;
    }
  }
  function expr(node: ts.Expression): Node {
    return at(node, exprNode(node));
  }
  function exprNode(node: ts.Expression): Node {
    if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node) || ts.isSatisfiesExpression(node)) return expr(node.expression);
    if (ts.isOptionalChain(node) && !ts.isNonNullExpression(node)) return chain(node);
    if (ts.isClassExpression(node)) return n('class', node.name ? id(node.name) : null, cls(node));
    if (ts.isPropertyAccessExpression(node) && node.expression.kind === ts.SyntaxKind.SuperKeyword) {
      superContext(node, false);
      if (!ts.isIdentifier(node.name)) fail(node.name, 'private names are unsupported');
      return n('superMember', node.name.text);
    }
    if (ts.isElementAccessExpression(node) && node.expression.kind === ts.SyntaxKind.SuperKeyword) { superContext(node, false); return n('superIndex', expr(node.argumentExpression)); }
    if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.SuperKeyword) { superContext(node, true); return n('superCall', node.arguments.map(elem)); }
    if (ts.isNumericLiteral(node)) return n('num', numberBits(Number(node.text)));
    if (ts.isStringLiteral(node)) return n('str', units(node.text));
    if (ts.isNoSubstitutionTemplateLiteral(node)) return n('template', [units(node.text)], []);
    if (ts.isRegularExpressionLiteral(node)) {
      const slash = node.text.lastIndexOf('/');
      return n('regexp', units(node.text.slice(1, slash)), units(node.text.slice(slash + 1)));
    }
    if (ts.isTemplateExpression(node)) return n('template', [units(node.head.text), ...node.templateSpans.map(s => units(s.literal.text))], node.templateSpans.map(s => expr(s.expression)));
    if (ts.isIdentifier(node)) {
      if (node.text === 'undefined' && !checker.getSymbolAtLocation(node)?.declarations?.length) return n('undefined');
      return n('ident', id(node));
    }
    if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return n('bool', node.kind === ts.SyntaxKind.TrueKeyword);
    if (node.kind === ts.SyntaxKind.NullKeyword) return n('null');
    if (node.kind === ts.SyntaxKind.ThisKeyword) return n('this');
    if (ts.isVoidExpression(node)) return n('unary', n('void'), expr(node.expression));
    if (ts.isTypeOfExpression(node)) return n('unary', n('typeof'), expr(node.expression));
    if (ts.isArrayLiteralExpression(node)) return n('array', node.elements.map(elem));
    if (ts.isObjectLiteralExpression(node)) return n('object', node.properties.map(p => {
      if (ts.isSpreadAssignment(p)) return n('spread', expr(p.expression));
      if (ts.isPropertyAssignment(p)) return n('init', key(p.name), expr(p.initializer));
      if (ts.isShorthandPropertyAssignment(p) && !p.objectAssignmentInitializer) return n('init', key(p.name), n('ident', id(p.name)));
      if (ts.isMethodDeclaration(p)) return n('method', n('method'), key(p.name), func(p));
      if (ts.isGetAccessorDeclaration(p)) return n('method', n('get'), key(p.name), func(p));
      if (ts.isSetAccessorDeclaration(p)) return n('method', n('set'), key(p.name), func(p));
      return fail(p, 'unsupported object property');
    }));
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return n('function', func(node));
    if (ts.isPrefixUnaryExpression(node)) {
      const op = ts.tokenToString(node.operator)!;
      if (op === '++' || op === '--') return n('update', op === '++', true, target(node.operand));
      return n('unary', n(({ '-': 'neg', '+': 'plus', '!': 'not', '~': 'bitNot' } as Record<string,string>)[op] ?? fail(node, 'unsupported unary operator')), expr(node.operand));
    }
    if (ts.isPostfixUnaryExpression(node)) return n('update', node.operator === ts.SyntaxKind.PlusPlusToken, false, target(node.operand));
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.getText();
      if (op === ',') return n('seq', expr(node.left), expr(node.right));
      if (op === '=') return n('assign', null, assignTarget(node.left), expr(node.right));
      if (!binary.has(op) && op.endsWith('=') && binary.has(op.slice(0, -1))) return n('assign', n(binary.get(op.slice(0, -1))!), target(node.left), expr(node.right));
      if (binary.has(op)) return n('binary', n(binary.get(op)!), expr(node.left), expr(node.right));
      const logical = ({ '&&': 'and', '||': 'or', '??': 'nullish' } as Record<string,string>)[op];
      if (logical) return n('logical', n(logical), expr(node.left), expr(node.right));
      return fail(node, `unsupported operator ${op}`);
    }
    if (ts.isConditionalExpression(node)) return n('cond', expr(node.condition), expr(node.whenTrue), expr(node.whenFalse));
    if (ts.isPropertyAccessExpression(node)) {
      if (!ts.isIdentifier(node.name)) fail(node, 'private names are unsupported');
      return n('member', expr(node.expression), node.name.text);
    }
    if (ts.isElementAccessExpression(node)) return n('index', expr(node.expression), expr(node.argumentExpression));
    if (ts.isCallExpression(node)) return n('call', expr(node.expression), node.arguments.map(elem));
    if (ts.isNewExpression(node)) return n('new', expr(node.expression), (node.arguments ?? []).map(elem));
    if (ts.isYieldExpression(node)) {
      if (node.asteriskToken) return n('yieldStar', expr(node.expression!));
      return n('yield', node.expression ? expr(node.expression) : null);
    }
    if (ts.isAwaitExpression(node)) return n('await', expr(node.expression));
    return fail(node, `unsupported expression ${ts.SyntaxKind[node.kind]}`);
  }
  function decl(node: ts.VariableDeclarationList): unknown[] {
    if (node.flags & (ts.NodeFlags.Using)) fail(node, 'using declarations are unsupported');
    const kind = node.flags & ts.NodeFlags.Const ? 'const' : node.flags & ts.NodeFlags.Let ? 'let' : 'var';
    return [n(kind), node.declarations.map(d => [pattern(d.name), d.initializer ? expr(d.initializer) : null])];
  }
  function statements(nodes: ts.NodeArray<ts.Statement>): Node[] {
    return nodes.flatMap(s => erasedDeclaration(s) || ts.isExportAssignment(s) && !runtime(s) ? [] : ts.isInterfaceDeclaration(s) || ts.isTypeAliasDeclaration(s) ? (modifiers(s), []) : ts.isExportDeclaration(s) || ts.isImportDeclaration(s) ? [] : [stmt(s)]);
  }
  function stmt(s: ts.Statement): Node {
    return at(s, stmtNode(s));
  }
  function stmtNode(s: ts.Statement): Node {
    modifiers(s);
    if (ts.isVariableStatement(s)) return n('decl', ...decl(s.declarationList));
    if (ts.isFunctionDeclaration(s)) {
      if (!s.name && !isDefault(s)) fail(s, 'function declarations require a name');
      return n('funDecl', s.name ? id(s.name) : 'default', func(s));
    }
    if (ts.isClassDeclaration(s)) {
      if (!s.name && !isDefault(s)) fail(s, 'class declarations require a name');
      return n('classDecl', s.name ? id(s.name) : 'default', cls(s));
    }
    if (ts.isExportAssignment(s)) {
      if (s.isExportEquals) fail(s, 'export = is unsupported');
      return n('decl', n('let'), [[at(s, n('ident', 'default')), expr(s.expression)]]);
    }
    if (ts.isExpressionStatement(s)) return n('expr', expr(s.expression));
    if (ts.isBlock(s)) return n('block', statements(s.statements));
    if (ts.isEmptyStatement(s)) return n('empty');
    if (ts.isIfStatement(s)) return n('if', expr(s.expression), stmt(s.thenStatement), s.elseStatement ? stmt(s.elseStatement) : null);
    if (ts.isWhileStatement(s)) return n('while', expr(s.expression), stmt(s.statement));
    if (ts.isDoStatement(s)) return n('doWhile', stmt(s.statement), expr(s.expression));
    if (ts.isForStatement(s)) return n('for', s.initializer ? ts.isVariableDeclarationList(s.initializer) ? n('decl', ...decl(s.initializer)) : n('expr', expr(s.initializer)) : null, s.condition ? expr(s.condition) : null, s.incrementor ? expr(s.incrementor) : null, stmt(s.statement));
    if (ts.isForOfStatement(s)) {
      if (s.awaitModifier) fail(s, 'for await is unsupported');
      if (ts.isVariableDeclarationList(s.initializer)) {
        const [kind] = decl(s.initializer);
        if (s.initializer.declarations.length !== 1) fail(s, 'for-of requires one binding');
        return n('forOf', kind, pattern(s.initializer.declarations[0].name), expr(s.expression), stmt(s.statement));
      }
      return n('forOf', null, pattern(s.initializer), expr(s.expression), stmt(s.statement));
    }
    if (ts.isReturnStatement(s)) return n('return', s.expression ? expr(s.expression) : null);
    if (ts.isBreakStatement(s)) return n('break', s.label?.text ?? null);
    if (ts.isContinueStatement(s)) return n('continue', s.label?.text ?? null);
    if (ts.isThrowStatement(s)) return n('throw', expr(s.expression));
    if (ts.isTryStatement(s)) return n('try', statements(s.tryBlock.statements), s.catchClause ? [s.catchClause.variableDeclaration ? pattern(s.catchClause.variableDeclaration.name) : null, statements(s.catchClause.block.statements)] : null, s.finallyBlock ? statements(s.finallyBlock.statements) : null);
    if (ts.isLabeledStatement(s)) return n('labeled', s.label.text, stmt(s.statement));
    if (ts.isSwitchStatement(s)) return n('switch', expr(s.expression), s.caseBlock.clauses.map(c => [ts.isCaseClause(c) ? expr(c.expression) : null, statements(c.statements)]));
    return fail(s, `unsupported statement ${ts.SyntaxKind[s.kind]}`);
  }
  // ParseModule (§16.2.1.7.1): the requests, the import entries, and the export entries sorted into
  // local, indirect and star exports.
  const requests: string[] = [];
  const requestNodes: ts.Node[] = [];
  const request = (spec: ts.Expression) => {
    if (!ts.isStringLiteral(spec)) fail(spec, 'expected a module specifier');
    if (!requests.includes(spec.text)) { requests.push(spec.text); requestNodes.push(spec.parent); }
    return spec.text;
  };
  const imports: ImportEntry[] = [];
  type ExportEntry = { exportName: string | null; moduleRequest: string | null; importName: Node | null; localName: string | null };
  const entries: ExportEntry[] = [];
  const local = (exportName: string, localName: string) => entries.push({ exportName, moduleRequest: null, importName: null, localName });
  for (const s of source.statements) {
    if (erasedDeclaration(s)) continue;
    if (ts.isImportDeclaration(s)) {
      if (!runtime(s)) continue;
      if (s.attributes) fail(s.attributes, 'import attributes are unsupported');
      const moduleRequest = request(s.moduleSpecifier);
      const c = s.importClause;
      if (c?.name && runtime(c.name)) imports.push({ moduleRequest, importName: n('name', 'default'), localName: id(c.name) });
      const bindings = c?.namedBindings;
      if (bindings && ts.isNamespaceImport(bindings)) {
        if (runtime(bindings)) imports.push({ moduleRequest, importName: n('namespaceObject'), localName: id(bindings.name) });
      } else if (bindings) for (const e of bindings.elements) {
        if (runtime(e)) imports.push({ moduleRequest, importName: n('name', (e.propertyName ?? e.name).text), localName: id(e.name) });
      }
    } else if (ts.isImportEqualsDeclaration(s)) {
      fail(s, 'import = is unsupported');
    } else if (ts.isExportDeclaration(s)) {
      if (!runtime(s)) continue;
      if (s.attributes) fail(s.attributes, 'import attributes are unsupported');
      const moduleRequest = s.moduleSpecifier ? request(s.moduleSpecifier) : null;
      if (!s.exportClause) entries.push({ exportName: null, moduleRequest, importName: null, localName: null });
      else if (ts.isNamespaceExport(s.exportClause)) entries.push({ exportName: s.exportClause.name.text, moduleRequest, importName: n('namespaceObject'), localName: null });
      else for (const e of s.exportClause.elements) {
        if (!runtime(e)) continue;
        const name = (e.propertyName ?? e.name).text;
        if (moduleRequest) entries.push({ exportName: e.name.text, moduleRequest, importName: n('name', name), localName: null });
        else local(e.name.text, name);
      }
    } else if (ts.isExportAssignment(s)) {
      if (runtime(s)) local('default', 'default');
    } else if (ts.canHaveModifiers(s) && ts.getModifiers(s)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) {
      if ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && isDefault(s)) local('default', s.name ? s.name.text : 'default');
      else if ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && s.name) local(s.name.text, s.name.text);
      else if (ts.isVariableStatement(s)) {
        const names = (p: ts.BindingName): string[] => ts.isIdentifier(p) ? [id(p)] : p.elements.flatMap(e => ts.isOmittedExpression(e) ? [] : names(e.name));
        for (const d of s.declarationList.declarations) for (const name of names(d.name)) local(name, name);
      } else if (!ts.isInterfaceDeclaration(s) && !ts.isTypeAliasDeclaration(s)) fail(s, 'unsupported export');
    }
  }
  const exports: string[][] = [];
  const indirectExports: IndirectExport[] = [];
  const starExports: string[] = [];
  for (const e of entries) {
    if (e.moduleRequest === null) {
      const ie = imports.find(i => i.localName === e.localName);
      if (!ie || ie.importName.tag === 'namespaceObject') exports.push([e.exportName!, e.localName!]);
      else indirectExports.push({ exportName: e.exportName!, moduleRequest: ie.moduleRequest, importName: ie.importName });
    } else if (e.exportName === null) starExports.push(e.moduleRequest);
    else indirectExports.push({ exportName: e.exportName, moduleRequest: e.moduleRequest, importName: e.importName! });
  }
  return { module: { body: statements(source.statements), requests, imports, exports, indirectExports, starExports }, origins, requestNodes, checker, program, source, file, fail, expression: expr };
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const args = process.argv.slice(2);
    const typed = args[0] === '--typed';
    const { file, project } = projectArgs(typed ? args.slice(1) : args);
    console.log(JSON.stringify(typed ? translateTyped(file, project) : translate(file, project)));
  } catch (e) {
    console.error(e instanceof Error ? e.message : String(e)); process.exitCode = 1;
  }
}
