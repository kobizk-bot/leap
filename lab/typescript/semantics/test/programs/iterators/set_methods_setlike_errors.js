export function main() {
  const s = new Set([1]);
  const r = [];
  for (const other of [1, {}, { size: NaN }, { size: -1, has() {}, keys() {} }, { size: 1, has: 1, keys() {} }, { size: 1, has() {}, keys: 1 }]) {
    try { s.union(other); r.push("ok"); } catch (e) { r.push(e.name); }
  }
  return r;
}
