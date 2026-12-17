export function count(xs: number[], bound: number): number {
  if (xs.length === 0) return 0;
  const [head, ...tail] = xs;
  const rest = count(tail, bound);
  return head < bound ? rest + 1 : rest;
}
