import * as ns from './namespace_set_throws/lib.js';
export function main() {
  const out = [];
  try { ns.x = 2; } catch (e) { out.push(e.constructor.name); }
  try { ns.fresh = 2; } catch (e) { out.push(e.constructor.name); }
  try { ns[Symbol.iterator] = 2; } catch (e) { out.push(e.constructor.name); }
  out.push(ns.x, ns.fresh);
  return out;
}
