export function main() {
  const s = new Set([1, 2, 3]);
  const seen = [];
  const like = { size: 10, has(x) { seen.push(x); if (x === 1) s.add(4); return true; }, keys() { return [].values(); } };
  const r = s.intersection(like);
  return [[...r], seen];
}
