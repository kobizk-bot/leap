import * as ns from './namespace_prototype/lib.js';
export function main() {
  const out = [Object.getPrototypeOf(ns) === null, ns instanceof Object, typeof ns.toString];
  try { Object.setPrototypeOf(ns, {}); out.push('set'); } catch (e) { out.push(e.constructor.name); }
  out.push(Object.setPrototypeOf(ns, null) === ns);
  return out;
}
