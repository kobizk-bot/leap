/** @ensures same(result, xs) */
export function stringCopy(xs: string[]): string[] {
  return xs.slice(0);
}

export function stringSame(a: string, b: string): boolean {
  return a === b;
}

export function stringJoin(a: string, b: string): string {
  return a + b;
}
