import triple, { limit, double, maybe } from '../modules/lib.ts';
import { twice, limit as bound } from '../modules/reexport.ts';

export function scale(x: number): number {
  if (maybe !== undefined) return maybe + x;
  if (x < limit) return double(x) + twice(bound);
  return triple(x);
}

export { limit } from '../modules/lib.ts';
export * from '../modules/reexport.ts';
