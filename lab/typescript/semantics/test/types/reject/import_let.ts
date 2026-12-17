// expect: 2:1: 'counter' is imported from a 'let' binding, which its module may assign; typed code imports 'const' bindings and functions
import { counter } from '../modules/lib.ts';

export const c: number = counter;
