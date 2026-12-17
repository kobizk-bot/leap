/**
 * @requires left.length + right.length <= 4294967295
 * @ensures same(result, [...left, ...right])
 */
export function append(left: number[], right: number[]): number[] {
  return [...left, ...right];
}
