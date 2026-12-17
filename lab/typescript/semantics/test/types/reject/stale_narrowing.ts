// expect: 7:12: operator cannot be applied to types 'string | number' and '2'
export function main(): number {
  let x: number | string = 1;
  const reset = () => { x = "one"; };
  if (typeof x === "number") {
    reset();
    return x * 2;
  }
  return 0;
}
