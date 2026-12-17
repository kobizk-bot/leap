// expect: 3:10: the type assertion to 'number' is not justified: type 'unknown' is not assignable to type 'number'
export function main(u: unknown): number {
  return (u as number) * 2;
}
