import { a } from './cycle_three/a.js';
import { c } from './cycle_three/c.js';
export function main() { return [a(), c()]; }
