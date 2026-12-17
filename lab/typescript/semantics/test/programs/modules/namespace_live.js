import * as ns from './namespace_live/lib.js';
export function main() { const before = ns.count; ns.bump(); ns.bump(); return [before, ns.count]; }
