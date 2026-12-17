function isPositive(x: number): boolean {
  return x > 0
}

/** Counts by calls and truthiness tests in conditions, removes the last element and throws on overflow. */
export function countMarked(xs: number[]): number {
  let c = 0
  for (let i = 0; i < xs.length; i++) {
    if (isPositive(xs[i])) c = c + 1
    if (xs[i]) c = c + 1
    if (!xs[i] || c) c = c + 1
  }
  xs.pop()
  if (c > 100) throw new Error('many')
  return c
}
