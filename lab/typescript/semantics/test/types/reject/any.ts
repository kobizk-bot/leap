// expect: 4:10: operator cannot be applied to types '"not a number"' and '2'
export function main(): number {
  const x: any = "not a number";
  return x * 2;
}
