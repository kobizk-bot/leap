import Stack from './ts_default_export/stack.ts';
export function main(): number[] { const s = new Stack<number>(); s.push(1); s.push(2); return [s.pop() ?? -1, s.size()]; }
