export function main() {
  const a = new Set([1, 2, 3, 4]);
  const b = new Set([3, 4, 5]);
  return [[...a.union(b)], [...a.intersection(b)], [...a.difference(b)], [...a.symmetricDifference(b)],
    [...b.intersection(a)], [...b.difference(a)], a.union(b) instanceof Set];
}
