export function main() {
  const a = [1, 2];
  const seen = [];
  for (const x of a) { seen.push(x); if (a.length < 5) a.push(x * 10); }
  const b = [1, 2, 3, 4];
  const it = b.values();
  it.next();
  b.length = 1;
  return [seen, it.next(), it.next()];
}
