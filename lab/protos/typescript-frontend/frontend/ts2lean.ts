// Translates a TypeScript module of the supported subset into Lean declarations.
// Usage: node ts2lean.ts FILE.ts NAMESPACE
// Prints Lean commands on stdout; on input outside the subset or a TypeScript
// type error, prints `file:line:col: message` on stderr and exits 1.
//
// Statements become one Lean term: each assignment rebinds the variable with `let`, each
// branch of an `if` continues with the statements after it, and each `while` loop becomes a
// recursive helper definition over the variables it reads and assigns.
import ts from "typescript";

type LType =
  | { tag: "number" }
  | { tag: "nat" } // array lengths, indices and counters: exact non-negative integers
  | { tag: "boolean" }
  | { tag: "array"; elem: LType };

interface LExpr {
  code: string;
  type: LType;
  // For booleans that are decidable propositions in Lean, the proposition, so that `if`
  // can name it as a hypothesis in the form proofs use.
  prop?: string;
}

interface FnSig {
  lean: string;
  params: LType[];
  result: LType;
}

interface Var {
  type: LType;
  mutable: boolean; // declared with `let`
  local: boolean; // an array created by a literal in this function, which may be pushed to
}

// One TypeScript function being translated, with the helper definitions its loops need.
interface FnContext {
  name: string;
  sig: FnSig;
  recursive: boolean;
  calls: Set<string>;
  helpers: string[];
  pushed: Set<string>; // arrays this function pushes to
  counter: { hyps: number; loops: number };
}

interface Scope {
  vars: Map<string, Var>;
  fn: FnContext;
  inLoop: boolean;
  canReturn: boolean;
}

class Unsupported extends Error {}

const [file, namespace] = process.argv.slice(2);
if (!file || !namespace) {
  console.error("usage: node ts2lean.ts FILE.ts NAMESPACE");
  process.exit(2);
}

const program = ts.createProgram([file], { strict: true, noEmit: true, target: ts.ScriptTarget.ES2022 });
const source = program.getSourceFile(file)!;
const fns = new Map<string, FnSig>();

function where(node: ts.Node): string {
  const { line, character } = source.getLineAndCharacterOfPosition(node.getStart(source));
  return `${file}:${line + 1}:${character + 1}`;
}

function fail(node: ts.Node, message: string): never {
  throw new Unsupported(`${where(node)}: ${message}`);
}

const quote = (name: string) => `«${name}»`;
const leanName = (name: string) => `${quote(namespace)}.${quote(name)}`;
const NUMBER: LType = { tag: "number" };
const NAT: LType = { tag: "nat" };
const BOOLEAN: LType = { tag: "boolean" };

function leanType(t: LType): string {
  switch (t.tag) {
    case "number": return "TsFrontend.JSNumber";
    case "nat": return "Nat";
    case "boolean": return "Bool";
    case "array": return `(Array ${leanType(t.elem)})`;
  }
}

function sameType(a: LType, b: LType): boolean {
  if (a.tag === "array" && b.tag === "array") return sameType(a.elem, b.elem);
  return a.tag === b.tag;
}

function show(t: LType): string {
  return t.tag === "array" ? `${show(t.elem)}[]` : t.tag;
}

function typeOf(node: ts.TypeNode): LType {
  if (node.kind === ts.SyntaxKind.NumberKeyword) return NUMBER;
  if (node.kind === ts.SyntaxKind.BooleanKeyword) return BOOLEAN;
  if (ts.isArrayTypeNode(node)) return { tag: "array", elem: typeOf(node.elementType) };
  return fail(node, `type '${node.getText(source)}' is not supported`);
}

// The exact value of a finite double, as a Lean rational.
function exactRational(value: number): string {
  const bits = new DataView(new ArrayBuffer(8));
  bits.setFloat64(0, Math.abs(value));
  const raw = bits.getBigUint64(0);
  const exponent = Number((raw >> 52n) & 0x7ffn);
  const fraction = raw & ((1n << 52n) - 1n);
  let mantissa = exponent === 0 ? fraction : fraction | (1n << 52n);
  const power = (exponent === 0 ? 1 : exponent) - 1075;
  if (value < 0) mantissa = -mantissa;
  if (power >= 0) return `(${mantissa * (1n << BigInt(power))} : Rat)`;
  return `(mkRat (${mantissa}) ${1n << BigInt(-power)})`;
}

// Converts an expression to the expected type where the subset allows it.
function coerce(e: LExpr, expected: LType, node: ts.Node): string {
  if (sameType(e.type, expected)) return e.code;
  if (e.type.tag === "nat" && expected.tag === "number") return `(TsFrontend.JSNumber.ofNat ${e.code})`;
  return fail(node, `expected ${show(expected)}, found ${show(e.type)}`);
}

function bind(scope: Scope, name: string, v: Var): Scope {
  return { ...scope, vars: new Map(scope.vars).set(name, v) };
}

function freshHyp(scope: Scope): string {
  scope.fn.counter.hyps += 1;
  return `h_${scope.fn.counter.hyps}`;
}

const tuple = (names: string[]) => (names.length === 1 ? quote(names[0]) : `(${names.map(quote).join(", ")})`);
const letTuple = (names: string[]) => `let ${tuple(names)} := `;

function tupleType(names: string[], scope: Scope): string {
  return names.map((n) => leanType(scope.vars.get(n)!.type)).join(" × ");
}

// An array operand that does not create a second reference to it: the target of `.length`,
// indexing, `.slice`, `.push` or a spread. Arrays the function pushes to may only be used so.
function arrayOperand(node: ts.Expression, scope: Scope, what: string): { code: string; type: Extract<LType, { tag: "array" }> } {
  const e = ts.isIdentifier(node) && scope.vars.has(node.text)
    ? { code: quote(node.text), type: scope.vars.get(node.text)!.type }
    : expr(node, scope);
  if (e.type.tag !== "array") return fail(node, `${what} is supported on arrays only`);
  return { code: e.code, type: e.type };
}

function expr(node: ts.Expression, scope: Scope, expected?: LType): LExpr {
  if (ts.isParenthesizedExpression(node)) return expr(node.expression, scope, expected);
  if (ts.isNumericLiteral(node)) {
    const value = Number(node.text);
    if (Number.isInteger(value) && expected?.tag !== "number") return { code: `${value}`, type: NAT };
    return { code: `(TsFrontend.JSNumber.finite ${exactRational(value)})`, type: NUMBER };
  }
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) {
    return { code: `(TsFrontend.JSNumber.finite ${exactRational(-Number(node.operand.text))})`, type: NUMBER };
  }
  if (node.kind === ts.SyntaxKind.TrueKeyword) return { code: "true", type: BOOLEAN };
  if (node.kind === ts.SyntaxKind.FalseKeyword) return { code: "false", type: BOOLEAN };
  if (ts.isIdentifier(node)) {
    const v = scope.vars.get(node.text);
    if (v) {
      if (scope.fn.pushed.has(node.text)) {
        fail(node, `'${node.text}' is pushed to, so it cannot be shared; copy it with [...${node.text}]`);
      }
      return { code: quote(node.text), type: v.type };
    }
    if (node.text === "NaN") return { code: "TsFrontend.JSNumber.nan", type: NUMBER };
    if (node.text === "Infinity") return { code: "TsFrontend.JSNumber.posInf", type: NUMBER };
    return fail(node, `'${node.text}' is not supported here`);
  }
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
    const operand = expr(node.operand, scope);
    if (operand.type.tag !== "boolean") fail(node.operand, `expected a boolean, found ${show(operand.type)}`);
    return { code: `(! ${operand.code})`, type: BOOLEAN, prop: `¬${condition(operand)}` };
  }
  if (ts.isBinaryExpression(node)) return binary(node, scope);
  if (ts.isConditionalExpression(node)) {
    const cond = condition(expr(node.condition, scope));
    const h = freshHyp(scope);
    const yes = expr(node.whenTrue, scope, expected);
    const no = expr(node.whenFalse, scope, expected ?? yes.type);
    const type = expected ?? yes.type;
    return {
      code: `(if ${h} : ${cond} then ${coerce(yes, type, node.whenTrue)} else ${coerce(no, type, node.whenFalse)})`,
      type,
    };
  }
  if (ts.isCallExpression(node)) return call(node, scope);
  if (ts.isArrayLiteralExpression(node)) return arrayLiteral(node, scope, expected);
  if (ts.isPropertyAccessExpression(node) && node.name.text === "length") {
    return { code: `${arrayOperand(node.expression, scope, "'.length'").code}.size`, type: NAT };
  }
  if (ts.isElementAccessExpression(node)) {
    const target = arrayOperand(node.expression, scope, "indexing");
    const index = expr(node.argumentExpression, scope, NAT);
    if (index.type.tag !== "nat") fail(node.argumentExpression, "array indices must be lengths, counters or integer literals");
    return { code: `(${target.code}[${index.code}]'(by ts_bound ${JSON.stringify(where(node))}))`, type: target.type.elem };
  }
  return fail(node, `expression '${node.getText(source)}' is not supported`);
}

// The proposition a boolean expression asserts, for `if h : … then … else …`.
function condition(e: LExpr): string {
  if (e.type.tag !== "boolean") throw new Error("condition of a non-boolean");
  return e.prop ? `(${e.prop})` : `${e.code} = true`;
}

function boolean(node: ts.Expression, scope: Scope): LExpr {
  const e = expr(node, scope);
  if (e.type.tag !== "boolean") fail(node, `expected a boolean, found ${show(e.type)}`);
  return e;
}

function binary(node: ts.BinaryExpression, scope: Scope): LExpr {
  const op = node.operatorToken.kind;
  if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
    const [l, r] = [boolean(node.left, scope), boolean(node.right, scope)];
    const [bop, pop] = op === ts.SyntaxKind.AmpersandAmpersandToken ? ["&&", "∧"] : ["||", "∨"];
    const prop = l.prop && r.prop ? `(${l.prop}) ${pop} (${r.prop})` : undefined;
    return { code: `(${l.code} ${bop} ${r.code})`, type: BOOLEAN, prop };
  }
  if (op === ts.SyntaxKind.PlusToken) {
    const [l, r] = [expr(node.left, scope, NAT), expr(node.right, scope, NAT)];
    if (l.type.tag !== "nat" || r.type.tag !== "nat") fail(node, "arithmetic on 'number' is not modelled yet");
    return { code: `(${l.code} + ${r.code})`, type: NAT };
  }
  const comparisons: Partial<Record<ts.SyntaxKind, [string, boolean]>> = {
    [ts.SyntaxKind.LessThanEqualsToken]: ["le", false],
    [ts.SyntaxKind.LessThanToken]: ["lt", false],
    [ts.SyntaxKind.GreaterThanEqualsToken]: ["le", true],
    [ts.SyntaxKind.GreaterThanToken]: ["lt", true],
    [ts.SyntaxKind.EqualsEqualsEqualsToken]: ["strictEq", false],
  };
  const negated = op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
  const comparison = negated ? (["strictEq", false] as [string, boolean]) : comparisons[op];
  if (!comparison) return fail(node.operatorToken, `operator '${node.operatorToken.getText(source)}' is not supported`);
  const [name, swap] = comparison;
  let left = expr(node.left, scope);
  let right = expr(node.right, scope, left.type);
  if (left.type.tag === "nat" && right.type.tag !== "nat") left = expr(node.left, scope, right.type);
  if (swap) [left, right] = [right, left];
  let code: string;
  let prop: string | undefined;
  if (left.type.tag === "nat" && right.type.tag === "nat") {
    const natOps: Record<string, string> = { le: "≤", lt: "<", strictEq: "=" };
    prop = `${left.code} ${natOps[name]} ${right.code}`;
    code = `(decide (${prop}))`;
  } else if (left.type.tag === "boolean" && right.type.tag === "boolean" && name === "strictEq") {
    code = `(${left.code} == ${right.code})`;
  } else {
    code = `(TsFrontend.JSNumber.${name} ${coerce(left, NUMBER, node.left)} ${coerce(right, NUMBER, node.right)})`;
  }
  if (negated) return { code: `(! ${code})`, type: BOOLEAN, prop: prop && `¬(${prop})` };
  return { code, type: BOOLEAN, prop };
}

function natArg(node: ts.Expression, scope: Scope): string {
  const e = expr(node, scope, NAT);
  if (e.type.tag !== "nat") fail(node, "expected a length, counter or integer literal");
  return e.code;
}

function call(node: ts.CallExpression, scope: Scope): LExpr {
  const callee = node.expression;
  if (ts.isPropertyAccessExpression(callee)) {
    const method = callee.name.text;
    if (ts.isIdentifier(callee.expression) && callee.expression.text === "Math" && method === "floor") {
      const [arg] = node.arguments;
      if (node.arguments.length === 1 && ts.isBinaryExpression(arg) && arg.operatorToken.kind === ts.SyntaxKind.SlashToken) {
        return { code: `(${natArg(arg.left, scope)} / ${natArg(arg.right, scope)})`, type: NAT };
      }
      return fail(node, "only Math.floor(a / b) on lengths, counters and integer literals is supported");
    }
    if (method === "slice") {
      const target = arrayOperand(callee.expression, scope, "'.slice'");
      const [start, stop] = node.arguments;
      const from = start ? natArg(start, scope) : "0";
      const to = stop ? natArg(stop, scope) : `${target.code}.size`;
      return { code: `(${target.code}.extract ${from} ${to})`, type: target.type };
    }
    return fail(callee.name, `method '${method}' is not supported here`);
  }
  if (!ts.isIdentifier(callee)) return fail(callee, "only calls to functions of this module are supported");
  const name = callee.text;
  const sig = fns.get(name);
  if (!sig) return fail(callee, `'${name}' is not a function of this module`);
  if (name === scope.fn.name) {
    if (scope.inLoop) fail(callee, "recursive calls inside loops are not supported yet");
    scope.fn.recursive = true;
  } else {
    scope.fn.calls.add(name);
  }
  if (node.arguments.length !== sig.params.length) fail(node, `'${name}' takes ${sig.params.length} arguments`);
  const args = node.arguments.map((arg, i) => coerce(expr(arg, scope, sig.params[i]), sig.params[i], arg));
  return { code: `(${sig.lean} ${args.join(" ")})`, type: sig.result };
}

function arrayLiteral(node: ts.ArrayLiteralExpression, scope: Scope, expected?: LType): LExpr {
  const parts: string[] = [];
  let type = expected;
  for (const element of node.elements) {
    if (ts.isSpreadElement(element)) {
      const spread = arrayOperand(element.expression, scope, "spreading");
      type ??= spread.type;
      parts.push(coerce(spread, type, element));
    } else {
      const elem = type?.tag === "array" ? type.elem : undefined;
      const e = expr(element, scope, elem);
      type ??= { tag: "array", elem: e.type };
      if (type.tag !== "array") fail(element, "expected an array");
      parts.push(`#[${coerce(e, type.elem, element)}]`);
    }
  }
  if (!type) return fail(node, "the element type of this array is unknown");
  if (parts.length === 0) return { code: `(#[] : ${leanType(type)})`, type };
  return { code: `(${parts.join(" ++ ")} : ${leanType(type)})`, type };
}

function alwaysReturns(stmt: ts.Statement): boolean {
  if (ts.isReturnStatement(stmt)) return true;
  if (ts.isBlock(stmt)) return stmt.statements.some(alwaysReturns);
  if (ts.isIfStatement(stmt)) return !!stmt.elseStatement && alwaysReturns(stmt.thenStatement) && alwaysReturns(stmt.elseStatement);
  return false;
}

const statementsOf = (stmt: ts.Statement): readonly ts.Statement[] => (ts.isBlock(stmt) ? stmt.statements : [stmt]);

function declaredIn(node: ts.Node): Set<string> {
  const names = new Set<string>();
  const visit = (n: ts.Node) => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) names.add(n.name.text);
    ts.forEachChild(n, visit);
  };
  visit(node);
  return names;
}

// The variables of the enclosing scope that `node` assigns or pushes to, in order of appearance.
function assignedIn(node: ts.Node, scope: Scope): string[] {
  const names: string[] = [];
  const inner = declaredIn(node);
  const add = (target: ts.Expression) => {
    if (ts.isIdentifier(target) && scope.vars.has(target.text) && !inner.has(target.text) && !names.includes(target.text)) names.push(target.text);
  };
  const visit = (n: ts.Node) => {
    if ((ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) &&
        (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) add(n.operand);
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) add(n.left);
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "push") add(n.expression.expression);
    ts.forEachChild(n, visit);
  };
  visit(node);
  return names;
}

// The variables of the enclosing scope that `node` reads or writes, in order of appearance.
function usedIn(node: ts.Node, scope: Scope): string[] {
  const names: string[] = [];
  const inner = declaredIn(node);
  const visit = (n: ts.Node) => {
    if (ts.isPropertyAccessExpression(n)) return visit(n.expression);
    if (ts.isIdentifier(n) && scope.vars.has(n.text) && !inner.has(n.text) && !names.includes(n.text)) names.push(n.text);
    ts.forEachChild(n, visit);
  };
  visit(node);
  return names;
}

// A statement that changes one variable: `x++`, `x += e`, `x = e` or `xs.push(e)`.
function update(stmt: ts.ExpressionStatement, scope: Scope): { name: string; code: string } {
  const e = stmt.expression;
  const variable = (target: ts.Expression, mustBeLet: boolean): [string, Var] => {
    if (!ts.isIdentifier(target) || !scope.vars.has(target.text)) return fail(target, "only local variables can be assigned");
    const v = scope.vars.get(target.text)!;
    if (mustBeLet && !v.mutable) fail(target, `'${target.text}' is not declared with 'let'`);
    return [target.text, v];
  };
  if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && e.operator === ts.SyntaxKind.PlusPlusToken) {
    const [name, v] = variable(e.operand, true);
    if (v.type.tag !== "nat") fail(e, "arithmetic on 'number' is not modelled yet");
    return { name, code: `${quote(name)} + 1` };
  }
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
    const [name, v] = variable(e.left, true);
    return { name, code: coerce(expr(e.right, scope, v.type), v.type, e.right) };
  }
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken) {
    const [name, v] = variable(e.left, true);
    if (v.type.tag !== "nat") fail(e, "arithmetic on 'number' is not modelled yet");
    return { name, code: `${quote(name)} + ${natArg(e.right, scope)}` };
  }
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "push") {
    const [name, v] = variable(e.expression.expression, false);
    if (!v.local || v.type.tag !== "array") fail(e.expression.expression, "only arrays created in this function can be pushed to");
    const elem = v.type.elem;
    const code = e.arguments.reduce((acc, arg) => `(${acc}.push ${coerce(expr(arg, scope, elem), elem, arg)})`, quote(name));
    return { name, code };
  }
  return fail(stmt, `statement '${stmt.getText(source)}' is not supported`);
}

// The termination measure of a loop: for each conjunct `i < bound` (or `i <= bound`) of its
// condition where the loop assigns the counter `i` but nothing in `bound`, the distance left.
function measure(cond: ts.Expression, assigned: string[], scope: Scope): string {
  const terms: string[] = [];
  const visit = (e: ts.Expression) => {
    if (ts.isParenthesizedExpression(e)) return visit(e.expression);
    if (!ts.isBinaryExpression(e)) return;
    const op = e.operatorToken.kind;
    if (op === ts.SyntaxKind.AmpersandAmpersandToken) { visit(e.left); visit(e.right); return; }
    const [counter, bound, strict] =
      op === ts.SyntaxKind.LessThanToken ? [e.left, e.right, true] :
      op === ts.SyntaxKind.LessThanEqualsToken ? [e.left, e.right, false] :
      op === ts.SyntaxKind.GreaterThanToken ? [e.right, e.left, true] :
      op === ts.SyntaxKind.GreaterThanEqualsToken ? [e.right, e.left, false] : [];
    if (!counter || !bound || !ts.isIdentifier(counter) || !assigned.includes(counter.text)) return;
    if (usedIn(bound, scope).some((n) => assigned.includes(n))) return;
    if (scope.vars.get(counter.text)!.type.tag !== "nat") return;
    terms.push(`(${natArg(bound, scope)}${strict ? "" : " + 1"} - ${quote(counter.text)})`);
  };
  visit(cond);
  if (terms.length === 0) {
    fail(cond, "cannot find a termination measure: the condition should compare a counter the loop increases with a bound it does not change");
  }
  return terms.join(" + ");
}

// Translates statements into one Lean term; `end` gives the term for falling off the end.
function block(stmts: readonly ts.Statement[], scope: Scope, at: ts.Node, end: (scope: Scope) => string): string {
  const [stmt, ...rest] = stmts;
  if (!stmt) return end(scope);
  const next = (s: Scope = scope) => block(rest, s, at, end);
  if (ts.isReturnStatement(stmt)) {
    if (!scope.canReturn) fail(stmt, "'return' inside a loop or a branch that falls through is not supported yet");
    if (rest.length > 0) fail(rest[0], "unreachable code");
    if (!stmt.expression) fail(stmt, "a value must be returned");
    const result = scope.fn.sig.result;
    const value = ts.isIdentifier(stmt.expression) && scope.vars.has(stmt.expression.text)
      ? { code: quote(stmt.expression.text), type: scope.vars.get(stmt.expression.text)!.type }
      : expr(stmt.expression, scope, result);
    return coerce(value, result, stmt.expression);
  }
  if (ts.isVariableStatement(stmt)) {
    const mutable = !(stmt.declarationList.flags & ts.NodeFlags.Const);
    if (mutable && !(stmt.declarationList.flags & ts.NodeFlags.Let)) fail(stmt, "'var' is not supported");
    let code = "";
    let inner = scope;
    for (const decl of stmt.declarationList.declarations) {
      if (!decl.initializer) fail(decl, "a declaration needs an initializer");
      const declared = decl.type ? typeOf(decl.type) : undefined;
      const value = expr(decl.initializer, inner, declared);
      if (ts.isIdentifier(decl.name)) {
        const type = declared ?? value.type;
        code += `let ${quote(decl.name.text)} := ${coerce(value, type, decl.initializer)};\n  `;
        inner = bind(inner, decl.name.text, { type, mutable, local: ts.isArrayLiteralExpression(decl.initializer) });
      } else if (ts.isArrayBindingPattern(decl.name)) {
        if (value.type.tag !== "array") fail(decl.initializer, "only arrays can be destructured");
        const arrayType = value.type;
        let array = value.code;
        if (!ts.isIdentifier(decl.initializer)) {
          array = quote(`array_${freshHyp(inner)}`);
          code += `let ${array} := ${value.code};\n  `;
        }
        decl.name.elements.forEach((element, index) => {
          if (ts.isOmittedExpression(element)) return;
          if (!ts.isIdentifier(element.name) || element.initializer) fail(element, "only plain names can be destructured");
          if (element.dotDotDotToken) {
            code += `let ${quote(element.name.text)} := ${array}.extract ${index} ${array}.size;\n  `;
            inner = bind(inner, element.name.text, { type: arrayType, mutable, local: true });
          } else {
            code += `let ${quote(element.name.text)} := ${array}[${index}]'(by ts_bound ${JSON.stringify(where(element))});\n  `;
            inner = bind(inner, element.name.text, { type: arrayType.elem, mutable, local: false });
          }
        });
      } else {
        fail(decl.name, "this binding pattern is not supported");
      }
    }
    return code + next(inner);
  }
  if (ts.isExpressionStatement(stmt)) {
    const { name, code } = update(stmt, scope);
    return `let ${quote(name)} := ${code};\n  ${next()}`;
  }
  if (ts.isIfStatement(stmt)) {
    // Each branch continues with the statements after the `if`, unless it always returns.
    const cond = condition(boolean(stmt.expression, scope));
    const h = freshHyp(scope);
    const branch = (b: ts.Statement | undefined): string => {
      const own = b ? statementsOf(b) : [];
      const shadowed = b && [...declaredIn(b)].find((n) => scope.vars.has(n));
      if (shadowed) fail(b, `'${shadowed}' shadows a variable of the enclosing scope, which is not supported`);
      return block(b && alwaysReturns(b) ? own : [...own, ...rest], scope, b ?? stmt, end);
    };
    return `if ${h} : ${cond} then\n  ${branch(stmt.thenStatement)}\n  else\n  ${branch(stmt.elseStatement)}`;
  }
  if (ts.isWhileStatement(stmt)) {
    // A loop becomes a recursive helper over the variables it reads (unchanged) and assigns.
    const assigned = assignedIn(stmt, scope);
    if (assigned.length === 0) fail(stmt, "a loop that assigns no variable either does nothing or never ends");
    const read = usedIn(stmt, scope).filter((n) => !assigned.includes(n));
    const params = [...read, ...assigned];
    scope.fn.counter.loops += 1;
    const helper = `${scope.fn.sig.lean}.«loop_${scope.fn.counter.loops}»`;
    const vars = new Map(params.map((n) => [n, scope.vars.get(n)!] as const));
    const loopScope: Scope = { ...scope, vars, inLoop: true, canReturn: false };
    const cond = condition(boolean(stmt.expression, loopScope));
    const h = freshHyp(loopScope);
    const recurse = () => `(${helper} ${params.map(quote).join(" ")})`;
    const body = block(statementsOf(stmt.statement), loopScope, stmt.statement, recurse);
    const binders = params.map((n) => `(${quote(n)} : ${leanType(vars.get(n)!.type)})`).join(" ");
    scope.fn.helpers.push(
      `def ${helper} ${binders} : ${tupleType(assigned, scope)} :=\n  if ${h} : ${cond} then\n  ${body}\n  else\n  ${tuple(assigned)}\n` +
      `termination_by ${measure(stmt.expression, assigned, loopScope)}\ndecreasing_by all_goals ts_decreasing\n`);
    return `${letTuple(assigned)}${recurse()};\n  ${next()}`;
  }
  return fail(stmt, `statement '${stmt.getText(source).split("\n")[0]}' is not supported`);
}

function pushedIn(node: ts.Node): Set<string> {
  const names = new Set<string>();
  const visit = (n: ts.Node) => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "push" &&
        ts.isIdentifier(n.expression.expression)) names.add(n.expression.expression.text);
    ts.forEachChild(n, visit);
  };
  visit(node);
  return names;
}

function translate(): string {
  const diagnostics = ts.getPreEmitDiagnostics(program).filter((d) => d.file === source);
  if (diagnostics.length > 0) {
    const d = diagnostics[0];
    const { line, character } = source.getLineAndCharacterOfPosition(d.start ?? 0);
    throw new Unsupported(`${file}:${line + 1}:${character + 1}: TypeScript: ${ts.flattenDiagnosticMessageText(d.messageText, "\n")}`);
  }
  const decls: { node: ts.FunctionDeclaration & { name: ts.Identifier; body: ts.Block }; params: { name: string; type: LType }[] }[] = [];
  for (const stmt of source.statements) {
    if (!ts.isFunctionDeclaration(stmt) || !stmt.name || !stmt.body) return fail(stmt, "only function declarations are supported at the top level");
    if (stmt.typeParameters) fail(stmt.typeParameters[0], "generic functions are not supported yet");
    const params = stmt.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || !p.type || p.initializer || p.dotDotDotToken) return fail(p, "parameters need a name and a type");
      return { name: p.name.text, type: typeOf(p.type) };
    });
    if (!stmt.type) fail(stmt.name, "functions need a return type");
    fns.set(stmt.name.text, { lean: leanName(stmt.name.text), params: params.map((p) => p.type), result: typeOf(stmt.type) });
    decls.push({ node: stmt as ts.FunctionDeclaration & { name: ts.Identifier; body: ts.Block }, params });
  }
  const translated = new Map<string, { code: string; calls: Set<string>; node: ts.Node }>();
  for (const { node, params } of decls) {
    const sig = fns.get(node.name.text)!;
    const fn: FnContext = {
      name: node.name.text, sig, recursive: false, calls: new Set(), helpers: [],
      pushed: pushedIn(node.body), counter: { hyps: 0, loops: 0 },
    };
    const vars = new Map(params.map((p) => [p.name, { type: p.type, mutable: false, local: false }] as const));
    const scope: Scope = { vars, fn, inLoop: false, canReturn: true };
    const body = block(node.body.statements, scope, node.body, () => fail(node.body, "the function may finish without returning a value"));
    const binders = params.map((p) => `(${quote(p.name)} : ${leanType(p.type)})`).join(" ");
    // Recursion must terminate: the measure is the total size of the array arguments.
    const arrays = params.filter((p) => p.type.tag === "array").map((p) => `${quote(p.name)}.size`);
    if (fn.recursive && arrays.length === 0) fail(node.name, "recursive functions need an array argument to measure termination");
    const termination = fn.recursive ? `termination_by ${arrays.join(" + ")}\ndecreasing_by all_goals ts_decreasing\n` : "";
    const code = [...fn.helpers, `def ${sig.lean} ${binders} : ${leanType(sig.result)} :=\n  ${body}\n${termination}`].join("\n");
    translated.set(node.name.text, { code, calls: fn.calls, node: node.name });
  }
  // Lean needs each definition before its uses.
  const out: string[] = [];
  const state = new Map<string, "visiting" | "done">();
  const visit = (name: string) => {
    if (state.get(name) === "done") return;
    const t = translated.get(name)!;
    if (state.get(name) === "visiting") fail(t.node, "mutually recursive functions are not supported yet");
    state.set(name, "visiting");
    t.calls.forEach(visit);
    state.set(name, "done");
    out.push(t.code);
  };
  for (const name of translated.keys()) visit(name);
  return out.join("\n");
}

try {
  process.stdout.write(translate());
} catch (e) {
  if (!(e instanceof Unsupported)) throw e;
  console.error(e.message);
  process.exit(1);
}
