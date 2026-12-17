/** @ensures same(result, xs) */
export function copy(xs: number[]): number[] {
  if (xs.length === 0) return [];
  const [head, ...tail] = xs;
  return [head, ...copy(tail)];
}
