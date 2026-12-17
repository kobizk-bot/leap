export function insert(x: number, xs: number[]): number[] {
  if (xs.length === 0) return [x];
  const [head, ...tail] = xs;
  return x <= head ? [x, ...xs] : [head, ...insert(x, tail)];
}

export function sort(xs: number[]): number[] {
  if (xs.length === 0) return [];
  const [head, ...tail] = xs;
  return insert(head, sort(tail));
}
