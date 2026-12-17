import * as ns from './namespace_define/lib.js';
export function main() {
  const out = [];
  Object.defineProperty(ns, 'x', { value: 1 });
  Object.defineProperty(ns, 'x', { value: 1, writable: true, enumerable: true, configurable: false });
  out.push('same ok');
  for (const d of [{ value: 2 }, { writable: false }, { enumerable: false }, { configurable: true }, { get() { return 1; } }]) {
    try { Object.defineProperty(ns, 'x', d); out.push('defined'); } catch (e) { out.push(e.constructor.name); }
  }
  try { Object.defineProperty(ns, 'y', { value: 1 }); } catch (e) { out.push(e.constructor.name); }
  return out;
}
