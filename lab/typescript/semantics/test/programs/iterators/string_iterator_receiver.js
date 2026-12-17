export function main() {
  const r = [];
  const strNext = ""[Symbol.iterator]().next;
  try { strNext.call([].values()); } catch (e) { r.push(e.name); }
  try { String.prototype[Symbol.iterator].call(null); } catch (e) { r.push(e.name); }
  r.push([...String.prototype[Symbol.iterator].call(12)]);
  return r;
}
