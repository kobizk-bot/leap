// expect: 3:10: loose equality is supported only with an operand of type null or undefined; use === or !==
export function main(x: number | string): boolean {
  return x == 0;
}
