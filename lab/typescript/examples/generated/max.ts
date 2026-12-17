export function max(xs: number[]): number {
  if (xs.length === 0) return 0;
  const [head, ...tail] = xs;
  if (tail.length === 0) return head;
  const rest = max(tail);
  return head >= rest ? head : rest;
}
