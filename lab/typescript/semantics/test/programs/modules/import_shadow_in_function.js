import { x } from './import_shadow_in_function/lib.js';
function inner() { const x = 'inner'; return x; }
export function main() { return [x, inner(), (x => x)('param')]; }
