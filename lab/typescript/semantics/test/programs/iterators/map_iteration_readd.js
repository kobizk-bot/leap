export function main() {
  const m = new Map([["a", 1], ["b", 2]]);
  const seen = [];
  for (const [k] of m) { seen.push(k); if (seen.length < 5) { m.delete(k); m.set(k, 0); } }
  return seen;
}
