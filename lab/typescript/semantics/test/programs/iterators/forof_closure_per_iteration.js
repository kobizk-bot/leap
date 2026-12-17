export function main() {
  const fs = [];
  for (const x of new Set([1, 2, 3])) fs.push(() => x);
  return fs.map(f => f());
}
