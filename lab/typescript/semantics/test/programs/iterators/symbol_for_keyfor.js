export function main() {
  const a = Symbol.for("app"), b = Symbol.for("app"), c = Symbol("app");
  const r = [a === b, a === c, Symbol.keyFor(a), Symbol.keyFor(c), Symbol.keyFor(Symbol.iterator), a.description, Symbol.for().description, Symbol.for(1) === Symbol.for("1")];
  try { Symbol.keyFor("app"); } catch (e) { r.push(e.name); }
  return r;
}
