export function main() {
  const s = Symbol("x");
  return [String(s), s.toString(), Symbol().toString(), Symbol.prototype.toString.call(Object(s)), String(Symbol.iterator)];
}
