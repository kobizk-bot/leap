import ts from '../../../parse/node_modules/typescript/lib/typescript.js';

const parse = source => ts.createSourceFile('candidate.js', source, ts.ScriptTarget.ESNext, true, ts.ScriptKind.JS);
const replace = (source, start, end, text) => source.slice(0, start) + text + source.slice(end);

/** A reduction never edits a loop's progress/exit controls or a recursive function's body. */
function protectedNodes(root) {
  const protectedSet = new Set();
  function protect(node) { protectedSet.add(node); ts.forEachChild(node, protect); }
  function visit(node) {
    if (ts.isMethodDeclaration(node) && node.name.getText(root) === 'next') { protect(node); return; }
    if (ts.isFunctionDeclaration(node) && node.name) {
      let recursive = false;
      function calls(n) {
        if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === node.name.text) recursive = true;
        ts.forEachChild(n, calls);
      }
      calls(node.body);
      if (recursive) { protect(node); return; }
    }
    if (ts.isWhileStatement(node) || ts.isDoStatement(node)) {
      // while/do progress may be in the body, so only remove the complete loop.
      protect(node); return;
    }
    if (ts.isForStatement(node)) {
      for (const part of [node.initializer, node.condition, node.incrementor]) if (part) protect(part);
    }
    ts.forEachChild(node, visit);
  }
  visit(root);
  return protectedSet;
}

/** Ordered source edits: chunk deletion, individual statements, lists, then expression trees. */
function* reductions(source) {
  const root = parse(source);
  const protectedSet = protectedNodes(root);
  const statements = [], expressions = [], lists = [];
  function visit(node) {
    if (protectedSet.has(node)) return;
    if ((ts.isBlock(node) || ts.isSourceFile(node) || ts.isCaseClause(node) || ts.isDefaultClause(node)) && node.statements.length) lists.push([...node.statements]);
    if (ts.isStatement(node) && !ts.isSourceFile(node) && !(ts.isFunctionDeclaration(node) && node.name?.text === 'main')) statements.push(node);
    if (ts.isExpression(node) && !ts.isIdentifier(node) && node.parent && !ts.isExpressionStatement(node.parent)) expressions.push(node);
    ts.forEachChild(node, visit);
  }
  visit(root);
  for (const list of lists) {
    for (let size = 2 ** Math.floor(Math.log2(list.length)); size >= 2; size /= 2) {
      for (let i = 0; i + size <= list.length; i += size) {
        const chunk = list.slice(i, i + size);
        if (chunk.some(n => ts.isFunctionDeclaration(n) && n.name?.text === 'main')) continue;
        yield replace(source, chunk[0].getStart(root), chunk.at(-1).end, '');
      }
    }
  }
  for (const node of statements) {
    if (ts.isTryStatement(node)) yield replace(source, node.getStart(root), node.end, node.tryBlock.getText(root));
    if (ts.isBlock(node) && (ts.isBlock(node.parent) || ts.isSourceFile(node.parent))) yield replace(source, node.getStart(root), node.end, node.statements.map(n => n.getText(root)).join('\n'));
    // A block or loop body requires a statement in its parent's grammar.
    yield replace(source, node.getStart(root), node.end, ts.isBlock(node.parent) || ts.isSourceFile(node.parent) || ts.isCaseClause(node.parent) || ts.isDefaultClause(node.parent) ? '' : ';');
  }
  for (const node of expressions) {
    const start = node.getStart(root), original = source.slice(start, node.end);
    const choices = ['0', '1', 'null', 'false', '""'];
    if (ts.isBinaryExpression(node)) choices.push(node.left.getText(root), node.right.getText(root));
    if (ts.isConditionalExpression(node)) choices.push(node.whenTrue.getText(root), node.whenFalse.getText(root));
    if (ts.isParenthesizedExpression(node) || ts.isPrefixUnaryExpression(node)) choices.push((node.expression ?? node.operand).getText(root));
    if (ts.isArrayLiteralExpression(node)) {
      if (node.elements.length === 1 && !ts.isSpreadElement(node.elements[0])) choices.push('(' + node.elements[0].getText(root) + ')');
      for (let i = 0; i < node.elements.length; i++) choices.push('[' + node.elements.filter((_, j) => i !== j).map(n => n.getText(root)).join(',') + ']');
    }
    for (const choice of choices) if (choice.length < original.length) yield replace(source, start, node.end, choice);
  }
}

/** Greedy hierarchical delta debugging to a fixed point, preserving an observable mismatch. */
export async function minimize(source, evaluate) {
  const originalBytes = source.length;
  let result = await evaluate(source), attempts = 0;
  if (result.category !== 'mismatch') throw new Error('minimization requires a mismatch');
  for (;;) {
    let changed = false;
    const seen = new Set();
    for (const candidate of reductions(source)) {
      if (candidate.length >= source.length || seen.has(candidate)) continue;
      seen.add(candidate); attempts++;
      const outcome = await evaluate(candidate);
      if (outcome.category !== 'mismatch') continue;
      source = candidate; result = outcome; changed = true;
      break;
    }
    if (!changed) break;
  }
  source = ts.createPrinter({ newLine: ts.NewLineKind.LineFeed }).printFile(parse(source));
  // Printing inserts whitespace only; validate the exact persisted source too.
  result = await evaluate(source);
  if (result.category !== 'mismatch') throw new Error('printed witness lost its mismatch');
  return { source, ...result, originalBytes, minimizedBytes: source.length, attempts };
}
