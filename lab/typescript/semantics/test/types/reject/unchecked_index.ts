// expect: 3:10: type 'number | undefined' is not assignable to type 'number'
export function first(xs: number[]): number {
  return xs[0];
}
