import { f, swap } from './live_binding_function/lib.js';
export function main() { const a = f(); swap(); return [a, f()]; }
