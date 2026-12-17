// expect: 3:3: 'a': type 'number | undefined' is not assignable to type 'number'
export function firstOf(xs: number[], a: number): number {
  [a] = xs;
  return a;
}
