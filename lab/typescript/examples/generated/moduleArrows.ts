/** @ensures same(result, n + 1) */
export const arrowIncrement = (n: number): number => n + 1;

/** @ensures result.length === a.length */
export const arrowCopy = (a: number[]): number[] => { return a.slice(0); };

/** @requires a.length < 4294967295
 * @ensures a.length === old(a.length) + 1
 */
export const arrowPush = (a: number[], n: number): void => { a.push(n); };

export const arrowFirst = (n: number): number => n,
  arrowSecond = (n: number): number => arrowFirst(n);

export function callModuleArrow(n: number): number { return arrowIncrement(n); }

export const arrowRows = (rows: number[][]): number => rows.length;

/** @requires i >= 0 && i < a.length */
export const arrowAt = (a: number[], i: number): number => a[i];

/** @decreases n */
export const arrowCountDown = (n: number): number => n <= 0 ? 0 : arrowCountDown(n - 1);
