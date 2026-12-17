export function isWhole(x: number): boolean {
  return Number.isInteger(x) && x <= Number.MAX_SAFE_INTEGER;
}

export function checks(x: unknown): number {
  let n = 0;
  if (Number.isNaN(x)) n++;
  if (Number.isFinite(x)) n++;
  if (Number.isSafeInteger(x)) n++;
  return n + Number.EPSILON + Number(1);
}

export function first(x: number | number[]): number {
  if (Array.isArray(x)) {
    return x.length;
  }
  return x;
}

export function count(x: string | readonly string[] | undefined): number {
  if (!Array.isArray(x)) return 0;
  return x.length;
}
