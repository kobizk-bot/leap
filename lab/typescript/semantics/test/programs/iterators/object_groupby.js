export function main() {
  const g = Object.groupBy([1, 2, 3, 4, 5], x => (x % 2 ? "odd" : "even"));
  return [Object.getPrototypeOf(g) === null, Object.keys(g), g.odd, g.even];
}
