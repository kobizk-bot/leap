export function orZero(x: number | null | undefined): number {
  if (x == null) return 0;
  return x + 1;
}

export function present(x: string | undefined): boolean {
  return x != undefined && x.length > 0;
}

export function isNullish(x: { n: number } | null): boolean {
  return x == null;
}
