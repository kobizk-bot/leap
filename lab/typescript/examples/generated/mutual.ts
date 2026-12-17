/** @ensures result === !oddLength(xs) */
export function evenLength(xs: number[]): boolean {
  if (xs.length === 0) return true;
  return oddLength(xs.slice(1));
}

export function oddLength(xs: number[]): boolean {
  if (xs.length === 0) return false;
  return evenLength(xs.slice(1));
}
