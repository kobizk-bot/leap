export function main() {
  const m = new Map([[1, 1]]);
  const seen = [];
  for (const [k] of m) { seen.push(k); if (k < 5) m.set(k + 1, 0); }
  return seen;
}
