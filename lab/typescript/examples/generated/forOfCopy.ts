/** @ensures same(result, xs) */
export function forOfCopy(xs: number[]): number[] {
  const result: number[] = [];
  let item: number = 0;
  /** @invariant iteration <= xs.length && same(result, xs.slice(0, iteration)) */
  for (item of xs) {
    result.push(item);
  }
  return result;
}
