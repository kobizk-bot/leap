import type { Shape } from './ts_types_erased/types.ts';
import { type Options, area, defaults } from './ts_types_erased/geometry.ts';
export function main(): number[] {
  const s: Shape = { w: 2, h: 3 };
  const o: Options = defaults;
  return [area(s), o.scale];
}
