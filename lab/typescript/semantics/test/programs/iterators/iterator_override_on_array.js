export function main() {
  const a = [1, 2, 3];
  a[Symbol.iterator] = function () { let i = 3; return { next: () => ({ value: i, done: i-- === 0 }) }; };
  const [x, y] = a;
  return [[...a], x, y, Array.from(a), [...[4, 5]]];
}
