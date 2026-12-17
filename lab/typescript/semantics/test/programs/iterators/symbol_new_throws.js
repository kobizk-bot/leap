export function main() {
  const r = [];
  try { new Symbol(); } catch (e) { r.push(e.name); }
  class S extends Symbol {}
  try { new S(); } catch (e) { r.push(e.name); }
  r.push(Symbol.length, Symbol.name, typeof Symbol.prototype, Object.getPrototypeOf(Symbol()) === Symbol.prototype);
  return r;
}
