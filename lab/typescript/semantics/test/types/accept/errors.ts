export function checked(n: number): number {
  if (n < 0) throw new RangeError('The number must be non-negative');
  if (!Number.isInteger(n)) throw new TypeError(`not an integer: ${n}`);
  if (n > 100) throw new Error();
  return n;
}

export function guarded(xs: readonly number[]): number {
  try {
    return checked(xs.length);
  } catch (e) {
    return -1;
  }
}
