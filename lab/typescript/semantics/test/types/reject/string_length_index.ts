// expect: 4:29: type 'number | undefined' is not assignable to type 'number'
export function at(xs: number[], s: string): number {
  const n = s.length;
  if (n < xs.length) return xs[n];
  return 0;
}
