import * as ns from './namespace_descriptor/lib.js';
export function main() {
  const d = Object.getOwnPropertyDescriptor(ns, 'x');
  return [d.value, d.writable, d.enumerable, d.configurable, Object.getOwnPropertyDescriptor(ns, 'nope'), Object.hasOwn(ns, 'x'), ns.hasOwnProperty === undefined];
}
