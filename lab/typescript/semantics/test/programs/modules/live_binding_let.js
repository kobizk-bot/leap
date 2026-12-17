import { n, step } from './live_binding_let/counter.js';
export function main() { const seen = [n]; step(); seen.push(n); step(); step(); seen.push(n); return seen; }
