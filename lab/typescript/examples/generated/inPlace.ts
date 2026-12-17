/**
 * @requires xs.length < 4294967295
 * @ensures same(result, [...old(xs), value])
 */
export function appendInPlace(xs: number[], value: number): number[] {
  xs.push(value);
  return xs;
}
