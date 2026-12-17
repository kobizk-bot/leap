// expect: 2:1: namespace imports are unsupported in typed code
import * as lib from '../modules/lib.ts';

export const l: number = lib.limit;
