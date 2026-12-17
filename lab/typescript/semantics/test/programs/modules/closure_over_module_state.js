import { makeCounter, total } from './closure_over_module_state/lib.js';
export function main() { const c = makeCounter(); c(); c(); const d = makeCounter(); d(); return total; }
