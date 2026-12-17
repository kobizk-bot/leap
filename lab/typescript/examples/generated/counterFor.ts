export function counterFor(xs: number[]): number {
  let i = 0;
  let count = 0;
  for (; i < xs.length; i++) {
    if (xs[i] < 0) continue;
    if (xs[i] === 0) break;
    count += 1;
  }
  return count;
}
