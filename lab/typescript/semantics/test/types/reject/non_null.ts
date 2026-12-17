// expect: 4:10: the type assertion to 'number' is not justified: type 'number | undefined' is not assignable to type 'number'
export function main(xs: number[]): number {
  const first: number | undefined = xs[0];
  return first! + 1;
}
