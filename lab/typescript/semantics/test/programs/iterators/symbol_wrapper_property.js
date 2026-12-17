export function main() {
  const s = Symbol("p");
  const r = [s.constructor === Symbol, s.toString === Symbol.prototype.toString, typeof s.valueOf()];
  try { s.x = 1; r.push("assigned"); } catch (e) { r.push(e.name); }
  return r;
}
