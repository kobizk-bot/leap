export function main() {
  const a = [1, 2, 3];
  a.constructor = { [Symbol.species]: null };
  const b = [4, 5];
  b.constructor = undefined;
  const c = [6];
  c.constructor = {};
  const r = [Array.isArray(a.map(x => x)), b.filter(x => x > 4), c.slice(), Array[Symbol.species] === Array];
  const d = [7];
  d.constructor = { [Symbol.species]: 1 };
  try { d.map(x => x); } catch (e) { r.push(e.name); }
  return r;
}
