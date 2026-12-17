import * as ns from './namespace_frozen_empty/lib.js';
export function main() { return [Object.isFrozen(ns), Object.freeze(ns) === ns, Object.keys(ns).length]; }
