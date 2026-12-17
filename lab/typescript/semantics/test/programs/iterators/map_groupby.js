export function main() {
  const g = Map.groupBy([1, 2, 3, 4, 5, 6], x => x % 3);
  const z = Map.groupBy([0, -0, 1], x => x);
  return [[...g.keys()], g.get(0), g.get(1), g.get(2), z.size, Object.is([...z.keys()][0], 0)];
}
