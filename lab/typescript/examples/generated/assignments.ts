export function assignments(x: number, y: number): number {
  let a = x;
  a = y;
  const b = (a += x);
  return (a -= y) + b;
}
