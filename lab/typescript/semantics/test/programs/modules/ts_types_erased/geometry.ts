import type { Shape } from './types.ts';
export type Options = { scale: number };
export const defaults: Options = { scale: 1 };
export function area(s: Shape): number { return s.w * s.h; }
