import * as ns from './namespace_in/lib.js';
export function main() { return ['x' in ns, 'y' in ns, 'default' in ns, Symbol.toStringTag in ns, 'toString' in ns]; }
