// expect: 2:1: an import cycle; typed modules import acyclically
import { b } from '../modules/cycle.ts';

export const a: number = 1;

export function getB(): number {
  return b();
}
