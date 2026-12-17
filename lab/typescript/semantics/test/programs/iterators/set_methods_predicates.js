export function main() {
  const a = new Set([1, 2]);
  const big = new Set([1, 2, 3]);
  const like = { size: 2, has: x => x === 2 || x === 9, keys: () => [9, 2][Symbol.iterator]() };
  return [a.isSubsetOf(big), big.isSubsetOf(a), big.isSupersetOf(a), a.isSupersetOf(big),
    a.isDisjointFrom(new Set([3])), a.isDisjointFrom(big), a.isSubsetOf(like), [...a.union(like)], [...a.intersection(like)], a.isDisjointFrom(like)];
}
