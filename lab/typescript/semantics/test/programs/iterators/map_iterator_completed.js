export function main() {
  const m = new Map([[1, 1]]);
  const it = m.keys();
  const a = it.next(), b = it.next();
  m.set(2, 2);
  return [a.done, b.done, it.next().done, it.next().value];
}
