import * as ns from './namespace_tostringtag/lib.js';
export function main() {
  const d = Object.getOwnPropertyDescriptor(ns, Symbol.toStringTag);
  return [ns[Symbol.toStringTag], Object.prototype.toString.call(ns), d.writable, d.enumerable, d.configurable, Object.getOwnPropertySymbols(ns).length];
}
