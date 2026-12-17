import ts from '../parse/node_modules/typescript/lib/typescript.js';
import { readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { resolve, relative, join } from 'node:path';

export function filesAt(root: string, includes: string[]): string[] {
  const files: string[] = [];
  const visit = (path: string) => {
    for (const entry of readdirSync(path, { withFileTypes: true })) {
      if (entry.isDirectory()) {
        if (!/^(?:node_modules|\.git|test|tests|__tests__|benchmark|benchmarks)$/.test(entry.name)) visit(join(path, entry.name));
      } else if (/\.ts$/.test(entry.name) && !/(?:\.d|\.test|\.spec)\.ts$/.test(entry.name) && !/^(?:jest|vitest)\.config\.ts$/.test(entry.name)) files.push(join(path, entry.name));
    }
  };
  for (const part of includes) {
    if (part.endsWith('.ts')) files.push(resolve(root, part)); else visit(resolve(root, part));
  }
  return files.sort();
}

function names(node: ts.Node): Set<string> {
  const out = new Set<string>();
  const visit = (n: ts.Node) => { if (ts.isIdentifier(n)) out.add(n.text); ts.forEachChild(n, visit); };
  visit(node);
  return out;
}

function bindings(s: ts.Statement): Set<string> {
  const out = new Set<string>();
  const bind = (n: ts.BindingName) => {
    if (ts.isIdentifier(n)) out.add(n.text); else for (const e of n.elements) if (ts.isBindingElement(e)) bind(e.name);
  };
  if (ts.isVariableStatement(s)) for (const d of s.declarationList.declarations) bind(d.name);
  else if (ts.isImportDeclaration(s) && s.importClause) {
    if (s.importClause.name) bind(s.importClause.name);
    const n = s.importClause.namedBindings;
    if (n && ts.isNamespaceImport(n)) bind(n.name);
    else if (n) for (const e of n.elements) bind(e.name);
  } else if ('name' in s && s.name && ts.isIdentifier(s.name as ts.Node)) out.add((s.name as ts.Identifier).text);
  return out;
}

/** A conservative same-file declaration closure. Identifier spelling deliberately overapproximates dependencies. */
export function closure(source: ts.SourceFile, root: ts.Statement): ts.Statement[] {
  const selected = new Set([root]);
  for (const s of source.statements) if (ts.isImportDeclaration(s) && !s.importClause) selected.add(s);
  for (;;) {
    const used = new Set([...selected].flatMap(s => [...names(s)]));
    const added = source.statements.filter(s => !selected.has(s) && [...bindings(s)].some(n => used.has(n)));
    if (!added.length) return source.statements.filter(s => selected.has(s));
    for (const s of added) selected.add(s);
  }
}

/** Blanking preserves every retained token's line and column, including CRLF and astral characters. */
export function sliceText(source: ts.SourceFile, selected: ts.Statement[]): string {
  const keep = new Set(selected);
  let pos = 0, out = '';
  for (const s of source.statements) {
    const end = s.end;
    const text = source.text.slice(pos, end);
    out += keep.has(s) ? text : text.replace(/[^\r\n]/g, ' ');
    pos = end;
  }
  return out + source.text.slice(pos);
}

export function features(nodes: readonly ts.Node[], source: ts.SourceFile) {
  const cats = new Set<string>(), builtins = new Set<string>(), forms = new Set<string>();
  const add = (s: string) => cats.add(s);
  function visit(n: ts.Node) {
    if (ts.isImportDeclaration(n) || (ts.isExportDeclaration(n) && n.moduleSpecifier)) add('module-linking');
    if (ts.isClassLike(n) || ts.isNewExpression(n) && n.expression.getText(source) === 'this') add('classes');
    if ('typeParameters' in n && (n.typeParameters as ts.NodeArray<ts.TypeParameterDeclaration> | undefined)?.length) add('generics');
    if (ts.isFunctionTypeNode(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) add('higher-order');
    if (ts.isIdentifier(n) && /^(Map|Set|WeakMap|WeakSet|ReadonlyMap|ReadonlySet)$/.test(n.text)) add('map-set');
    if (ts.isIdentifier(n) && /^(?:Uint|Int|Float|BigInt|BigUint)\d+(?:Clamped)?Array$|^(?:ArrayBuffer|DataView|TextEncoder|TextDecoder)$/.test(n.text)) add('typed-arrays');
    if (ts.isNumericLiteral(n) && !Number.isSafeInteger(Number(n.text))) add('numeric-model');
    if (ts.isBinaryExpression(n) && [ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.SlashToken, ts.SyntaxKind.PercentToken, ts.SyntaxKind.AsteriskAsteriskToken, ts.SyntaxKind.LessThanLessThanToken, ts.SyntaxKind.GreaterThanGreaterThanToken, ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken, ts.SyntaxKind.AmpersandToken, ts.SyntaxKind.BarToken, ts.SyntaxKind.CaretToken].includes(n.operatorToken.kind)) add('numeric-model');
    if (ts.isConditionalTypeNode(n) || ts.isMappedTypeNode(n) || ts.isIndexedAccessTypeNode(n) || ts.isTypeOperatorNode(n) || ts.isTypeQueryNode(n) || ts.isTypePredicateNode(n) || ts.isTypeAssertionExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n) || ts.isIndexSignatureDeclaration(n) || n.kind === ts.SyntaxKind.AnyKeyword) add('type-features');
    if (ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n)) { add('loop-invariants'); forms.add(ts.SyntaxKind[n.kind]); }
    if (ts.isCallExpression(n) || ts.isNewExpression(n)) {
      const c = n.expression;
      if (ts.isPropertyAccessExpression(c)) {
        const receiver = c.expression.getText(source);
        const builtin = /^(?:Math|Number|String|Object|Array|JSON|Reflect|Promise|BigInt|Symbol|RegExp|Date|Uint8Array)$/.test(receiver);
        if (builtin || !ts.isIdentifier(c.expression)) builtins.add(c.getText(source));
        else builtins.add(`*.${c.name.text}`);
      } else if (ts.isIdentifier(c) && /^(?:parseInt|parseFloat|isNaN|isFinite|BigInt|Symbol|RegExp|Date|Map|Set|Error|TypeError|RangeError|Uint8Array|TextEncoder|TextDecoder)$/.test(c.text)) builtins.add(c.text);
    }
    if (ts.isRegularExpressionLiteral(n) || ts.isBigIntLiteral(n) || ts.isForInStatement(n) || ts.isEnumDeclaration(n)) add('frontend-syntax');
    ts.forEachChild(n, visit);
  }
  nodes.forEach(visit);
  if (builtins.size) add('builtins');
  return { categories: [...cats].sort(), calls: [...builtins].sort(), loops: [...forms].sort() };
}

export function inventory(root: string, includes: string[]) {
  const files = filesAt(root, includes);
  const program = ts.createProgram(files, { strict: true, types: [], target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext });
  const checker = program.getTypeChecker();
  return files.map(file => {
    const source = program.getSourceFile(file)!;
    const symbol = checker.getSymbolAtLocation(source);
    const exports = symbol ? checker.getExportsOfModule(symbol) : [];
    const functions: object[] = [];
    const reexports: string[] = [];
    for (const exp of exports) {
      if (exp.flags & ts.SymbolFlags.Alias && (exp.declarations ?? []).some(d => ts.isExportSpecifier(d) && ts.isExportDeclaration(d.parent.parent) && d.parent.parent.moduleSpecifier)) { reexports.push(exp.name); continue; }
      const sym = exp.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(exp) : exp;
      const declarations = sym.declarations ?? [];
      const d = declarations.find(d => d.getSourceFile() === source && 'body' in d && d.body) ?? declarations.find(d => d.getSourceFile() === source);
      if (!d || exp.flags & ts.SymbolFlags.TypeAlias || ts.isInterfaceDeclaration(d)) continue;
      let stmt: ts.Node = d;
      while (stmt.parent && stmt.parent !== source) stmt = stmt.parent;
      if (!ts.isStatement(stmt)) continue;
      const selected = closure(source, stmt);
      const type = checker.getTypeOfSymbolAtLocation(sym, d);
      const add = (name: string, kind: string, at: ts.Node) => {
        const p = source.getLineAndCharacterOfPosition(at.getStart(source));
        functions.push({ name, kind, line: p.line + 1, column: p.character + 1,
          start: stmt.getStart(source), statements: selected.map(s => source.statements.indexOf(s)), complete: selected.length === source.statements.length,
          features: features([stmt], source), dependencies: features(selected, source) });
      };
      if (type.getCallSignatures().length) add(exp.name, 'function', d);
      else {
        const memberType = ts.isClassDeclaration(d) ? checker.getDeclaredTypeOfSymbol(sym) : type;
        for (const prop of checker.getPropertiesOfType(memberType)) {
          if (!prop.declarations?.some(n => !program.isSourceFileDefaultLibrary(n.getSourceFile()))) continue;
          const pt = checker.getTypeOfSymbolAtLocation(prop, d);
          if (!pt.getCallSignatures().length) continue;
          const local = prop.declarations?.find(n => n.getSourceFile() === source && n.pos >= stmt.pos && n.end <= stmt.end);
          add(`${exp.name}.${prop.name}`, ts.isClassDeclaration(d) ? 'instance-method' : 'callable-member', local ?? d);
        }
      }
    }
    return { file: relative(root, file), functions, reexports, features: features(source.statements, source) };
  });
}

if (process.argv[1]?.endsWith('/inventory.ts')) {
  const [root, manifest, output] = process.argv.slice(2);
  const spec = JSON.parse(readFileSync(manifest, 'utf8'));
  writeFileSync(output, JSON.stringify(inventory(resolve(root, spec.name), spec.include)));
}
