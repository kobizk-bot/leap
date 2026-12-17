import ts from 'typescript';
import { numberBits } from './serialize.mjs';
import { translateProgram, type Translation } from './ts2ast.ts';
import { erasedDeclaration } from './project.ts';

// The typed-program encoding of `JS.Types.TypedProgram`: the module graph of a TypeScript module,
// the entry first, each module with the index of the module each request resolves to, the declared
// types TypeScript gives its functions, bindings and literals, the type arguments of generic calls,
// the types of the assertions on expressions, and source positions, keyed by the path of each node
// in the module's JSON encoding, and the positions of its requests. `any` is read as `unknown`, the
// top type, so the checker checks every use of an `any` value; type assertions are checked as
// up-casts of the expression's narrowed type.

type Node = { tag: string; args: unknown[] };
type Ty = Node;
type Path = number[];
const n = (tag: string, ...args: unknown[]): Node => ({ tag, args });
const units = (s: string): number[] => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
const isNode = (v: unknown): v is Node => typeof v === 'object' && v !== null && !Array.isArray(v) && 'tag' in v && 'args' in v;

/** Each node of a JSON value with its path: indices through constructor arguments, list elements
and pair components. */
function* nodes(v: unknown, path: Path): Generator<[Node, Path]> {
  if (isNode(v)) {
    yield [v, path];
    for (let i = 0; i < v.args.length; i++) yield* nodes(v.args[i], [...path, i]);
  } else if (Array.isArray(v)) {
    for (let i = 0; i < v.length; i++) yield* nodes(v[i], [...path, i]);
  }
}

function withoutUndefined(t: Ty): Ty {
  if (t.tag !== 'union') return t;
  const rest = (t.args[0] as Ty[]).filter(m => m.tag !== 'undefined');
  return rest.length === 1 ? rest[0] : n('union', rest);
}

const patternTags = new Set(['ident', 'array', 'object', 'default']);

export function translateTyped(file: string, project?: string) {
  const p = translateProgram(file, project);
  return { modules: p.modules.map((t, i) => ({ ...typedModule(t), resolved: p.resolved[i] })) };
}

function typedModule(t: Translation) {
  const { checker, source, fail } = t;
  if (!t.file.endsWith('.ts')) throw new Error(`${t.file}:1:1: typed mode needs a .ts module`);
  rejectTypeSyntax(source, fail);

  const stack: ts.Type[] = [];
  function tyOf(type: ts.Type, at: ts.Node): Ty {
    const f = type.flags;
    if (f & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) return n('unknown');
    if (f & ts.TypeFlags.Never) return n('never');
    if (f & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) return n('undefined');
    if (f & ts.TypeFlags.Null) return n('null');
    if (f & ts.TypeFlags.Boolean) return n('boolean');
    if (f & ts.TypeFlags.BooleanLiteral) return n('lit', n('bool', (type as { intrinsicName?: string }).intrinsicName === 'true'));
    if (f & ts.TypeFlags.Number) return n('number');
    if (f & ts.TypeFlags.NumberLiteral) {
      const v = (type as ts.NumberLiteralType).value;
      return n('lit', n('num', numberBits(Object.is(v, -0) ? 0 : v)));
    }
    if (f & ts.TypeFlags.String) return n('string');
    if (f & ts.TypeFlags.StringLiteral) return n('lit', n('str', units((type as ts.StringLiteralType).value)));
    if (f & ts.TypeFlags.TypeParameter) {
      if ((type as { isThisType?: boolean }).isThisType) fail(at, `the 'this' type is unsupported in typed code`);
      return n('var', type.symbol.name);
    }
    if (f & ts.TypeFlags.Union) return n('union', (type as ts.UnionType).types.map(m => tyOf(m, at)));
    if (f & ts.TypeFlags.Intersection) {
      if (!(type as ts.IntersectionType).types.every(m => m.flags & ts.TypeFlags.Object)) fail(at, 'intersections other than of object types are unsupported in typed code');
      return objectTy(type, at);
    }
    if (f & ts.TypeFlags.Object) return objectTy(type, at);
    if (f & ts.TypeFlags.Conditional) fail(at, 'conditional types are unsupported in typed code');
    if (f & ts.TypeFlags.NonPrimitive) fail(at, `the type 'object' is unsupported in typed code`);
    return fail(at, `type '${checker.typeToString(type)}' is unsupported in typed code`);
  }
  function objectTy(type: ts.Type, at: ts.Node): Ty {
    if (stack.includes(type)) fail(at, `recursive type '${checker.typeToString(type)}' is unsupported in typed code`);
    stack.push(type);
    try {
      const o = type as ts.ObjectType;
      if (o.objectFlags & ts.ObjectFlags.Mapped) fail(at, 'mapped types are unsupported in typed code');
      if (checker.isArrayType(type)) {
        const readonly = (type as ts.TypeReference).target.symbol?.name === 'ReadonlyArray';
        return n('array', tyOf(checker.getTypeArguments(type as ts.TypeReference)[0], at), readonly);
      }
      if (checker.isTupleType(type)) {
        const target = (type as ts.TypeReference).target as ts.TupleType;
        if (target.elementFlags.some(e => !(e & ts.ElementFlags.Required))) fail(at, 'optional and rest tuple elements are unsupported in typed code');
        return n('tuple', checker.getTypeArguments(type as ts.TypeReference).map(e => tyOf(e, at)), target.readonly);
      }
      const symbol = type.aliasSymbol ?? type.symbol;
      if (symbol && symbol.flags & ts.SymbolFlags.Class) fail(at, 'classes are unsupported in typed code');
      if (symbol?.declarations?.some(d => t.program.isSourceFileDefaultLibrary(d.getSourceFile())))
        fail(at, `type '${checker.typeToString(type)}' from the standard library is unsupported in typed code`);
      if (checker.getIndexInfosOfType(type).length) fail(at, 'index signatures are unsupported in typed code');
      if (type.getConstructSignatures().length) fail(at, 'construct signatures are unsupported in typed code');
      const calls = type.getCallSignatures();
      const props = checker.getPropertiesOfType(type);
      if (calls.length) {
        if (calls.length > 1 || props.length) fail(at, 'overloaded functions and functions with properties are unsupported in typed code');
        return signatureTy(calls[0], at, false);
      }
      return n('object', props.map(p => {
        const decls = p.declarations ?? [];
        if (decls.some(d => ts.isGetAccessor(d) || ts.isSetAccessor(d))) fail(at, 'accessor properties are unsupported in typed code');
        const optional = !!(p.flags & ts.SymbolFlags.Optional);
        const readonly = decls.some(d => ts.canHaveModifiers(d) && ts.getModifiers(d)?.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword));
        const pt = tyOf(checker.getTypeOfSymbolAtLocation(p, at), at);
        // The type of an optional property includes the undefined of its absence.
        return [p.name, [n('mk', readonly, optional), optional ? withoutUndefined(pt) : pt]];
      }));
    } finally { stack.pop(); }
  }
  /** A signature as a function type: its type parameters, receiver, parameters (an optional or
  defaulted one accepting undefined), rest element and result. */
  function signatureTy(sig: ts.Signature, at: ts.Node, arrow: boolean): Ty {
    const tparams = (sig.typeParameters ?? []).map(tp => {
      if (tp.getConstraint()) fail(at, 'constrained type parameters are unsupported in typed code');
      return tp.symbol.name;
    });
    const recv = sig.thisParameter && !arrow ? tyOf(checker.getTypeOfSymbol(sig.thisParameter), at) : n('unknown');
    const params: Ty[] = []; let rest: Ty | null = null;
    for (const p of sig.parameters) {
      const decl = p.valueDeclaration as ts.ParameterDeclaration | undefined;
      const pt = checker.getTypeOfSymbol(p);
      if (decl?.dotDotDotToken) {
        if (!checker.isArrayType(pt)) fail(at, 'a rest parameter must have an array type');
        rest = tyOf(checker.getTypeArguments(pt as ts.TypeReference)[0], at);
      } else {
        const ty = tyOf(pt, at);
        params.push(decl && (decl.initializer || decl.questionToken) && !(pt.flags & ts.TypeFlags.Union && (pt as ts.UnionType).types.some(m => m.flags & ts.TypeFlags.Undefined)) ? n('union', [ty, n('undefined')]) : ty);
      }
    }
    return n('fn', tparams, recv, params, rest, tyOf(checker.getReturnTypeOfSignature(sig), at));
  }

  const types: [Path, Ty][] = [];
  const typeArgs: [Path, Ty[]][] = [];
  const casts: [Path, Ty[]][] = [];
  const positions: [Path, [number, number]][] = [];
  const patternNodes = new Set<Node>();
  for (const [node, path] of nodes(t.module.body, [])) {
    if (node.tag === 'decl' || node.tag === 'forOf' || node.tag === 'mk' || node.tag === 'try') markPatterns(node, patternNodes);
    const origin = t.origins.get(node);
    if (!origin) continue;
    const p = source.getLineAndCharacterOfPosition(origin.getStart(source));
    positions.push([path, [p.line + 1, p.character + 1]]);
    // An expression node's origin is its outermost parentheses or assertion.
    const { inner, assertions } = unwrap(origin);
    if (assertions.length) casts.push([path, assertions.map(a => tyOf(checker.getTypeAtLocation(a), a)).reverse()]);
    if (node.tag === 'mk' && ts.isFunctionLike(origin)) {
      const sig = checker.getSignatureFromDeclaration(origin as ts.SignatureDeclaration);
      if (!sig) return fail(origin, 'a function without a signature');
      types.push([path, signatureTy(sig, origin, ts.isArrowFunction(origin))]);
    } else if (node.tag === 'ident' && patternNodes.has(node)) {
      types.push([path, tyOf(checker.getTypeAtLocation(origin), origin)]);
    } else if ((node.tag === 'array' || node.tag === 'object') && !patternNodes.has(node) && ts.isExpression(origin)) {
      // A literal under assertions has the type of the innermost one, its contextual type.
      const typed = assertions.at(-1) ?? inner;
      types.push([path, tyOf(checker.getTypeAtLocation(typed), typed)]);
    } else if (node.tag === 'call' && ts.isCallExpression(inner)) {
      const sig = checker.getResolvedSignature(inner);
      const args = sig && checker.getTypeArgumentsForResolvedSignature(sig);
      if (args?.length) typeArgs.push([path, args.map(a => tyOf(a, inner))]);
    }
  }
  const requestPositions = t.requestNodes.map(node => {
    const p = source.getLineAndCharacterOfPosition(node.getStart(source));
    return [p.line + 1, p.character + 1];
  });
  return { file: t.file, module: t.module, types, typeArgs, casts, positions, requestPositions };
}

/** An expression without its parentheses, `satisfies` and assertions (`as`, `<T>` and the non-null
`!`), with the assertions, outermost first. */
function unwrap(node: ts.Node): { inner: ts.Node; assertions: ts.Expression[] } {
  const assertions: ts.Expression[] = [];
  while (ts.isParenthesizedExpression(node) || ts.isSatisfiesExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node)) {
    if (!ts.isParenthesizedExpression(node) && !ts.isSatisfiesExpression(node)) assertions.push(node);
    node = node.expression;
  }
  return { inner: node, assertions };
}

/** Marks the pattern nodes in binding positions: declarators, `for-of` heads, parameters and
`catch` parameters. */
function markPatterns(node: Node, marks: Set<Node>) {
  const markShallow = (p: unknown) => {
    // A default's expression is not a pattern.
    if (!isNode(p) || !patternTags.has(p.tag)) return;
    marks.add(p);
    if (p.tag === 'default') { markShallow(p.args[0]); return; }
    if (p.tag === 'array') { for (const e of p.args[0] as unknown[]) markShallow(e); markShallow(p.args[1]); }
    if (p.tag === 'object') for (const [, q] of p.args[0] as [unknown, unknown][]) markShallow(q);
  };
  if (node.tag === 'decl') for (const [p] of node.args[1] as [unknown, unknown][]) markShallow(p);
  if (node.tag === 'forOf') markShallow(node.args[1]);
  if (node.tag === 'mk') { for (const p of node.args[1] as unknown[]) markShallow(p); markShallow(node.args[2]); }
  if (node.tag === 'try' && node.args[1]) markShallow((node.args[1] as unknown[])[0]);
}

/** Rejects type syntax outside the admitted fragment. */
function rejectTypeSyntax(source: ts.SourceFile, fail: (node: ts.Node, message: string) => never) {
  const visit = (node: ts.Node): void => {
    if (erasedDeclaration(node) || ts.isImportDeclaration(node) && node.importClause?.isTypeOnly || ts.isExportDeclaration(node) && node.isTypeOnly) return;
    switch (node.kind) {
      case ts.SyntaxKind.ClassDeclaration: case ts.SyntaxKind.ClassExpression: fail(node, 'classes are unsupported in typed code');
      case ts.SyntaxKind.ConditionalType: fail(node, 'conditional types are unsupported in typed code');
      case ts.SyntaxKind.MappedType: fail(node, 'mapped types are unsupported in typed code');
      case ts.SyntaxKind.IndexedAccessType: fail(node, 'indexed access types are unsupported in typed code');
      case ts.SyntaxKind.TypeQuery: fail(node, `'typeof' types are unsupported in typed code`);
      case ts.SyntaxKind.TypePredicate:
        if ((node as ts.TypePredicateNode).assertsModifier) fail(node, 'assertion signatures are unsupported in typed code');
        break;
      case ts.SyntaxKind.InferType: fail(node, `'infer' types are unsupported in typed code`);
      case ts.SyntaxKind.TemplateLiteralType: fail(node, 'template literal types are unsupported in typed code');
      case ts.SyntaxKind.TypeOperator:
        if ((node as ts.TypeOperatorNode).operator !== ts.SyntaxKind.ReadonlyKeyword) fail(node, `'keyof' and 'unique' types are unsupported in typed code`);
    }
    ts.forEachChild(node, visit);
  };
  visit(source);
}
