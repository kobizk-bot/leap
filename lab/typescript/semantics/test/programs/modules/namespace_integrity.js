import * as ns from './namespace_integrity/lib.js';
export function main() {
  let frozen = 'no error';
  try { Object.freeze(ns); } catch (e) { frozen = e.constructor.name; }
  return [Object.isExtensible(ns), Object.isSealed(ns), Object.isFrozen(ns), Object.preventExtensions(ns) === ns, Object.seal(ns) === ns, frozen];
}
