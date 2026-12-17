import { a } from '../reject/import_cycle.ts';

export function b(): number {
  return a;
}
