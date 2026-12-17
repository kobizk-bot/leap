import { fromLib } from './cycle_entry/lib.js';
export const name = 'entry';
console.log('entry', fromLib());
export function main() { return fromLib(); }
