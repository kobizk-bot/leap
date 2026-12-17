export function main() {
  const m = new Map([[1, "a"], [2, "b"], [3, "c"], [4, "d"]]);
  const seen = [];
  for (const [k] of m) { seen.push(k); if (k === 1) { m.delete(2); m.delete(1); } }
  return [seen, m.size];
}
