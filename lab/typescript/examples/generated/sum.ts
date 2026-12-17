export function sum(xs: number[]): number {
  if (xs.length === 0) return 0;
  const [head, ...tail] = xs;
  const rest = sum(tail);
  return head + rest;
}
