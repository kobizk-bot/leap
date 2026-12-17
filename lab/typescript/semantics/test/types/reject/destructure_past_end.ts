// expect: 3:14: 'third': type 'number | undefined' is not assignable to type 'number'
export function pickThird(xs: number[]): number {
  const [, , third] = xs;
  return third;
}
