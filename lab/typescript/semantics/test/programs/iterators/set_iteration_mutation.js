export function main() {
  const s = new Set([1, 2, 3]);
  const seen = [];
  for (const x of s) { seen.push(x); if (x === 1) { s.delete(2); s.add(4); } if (x === 4) s.add(5); }
  return [seen, [...s]];
}
