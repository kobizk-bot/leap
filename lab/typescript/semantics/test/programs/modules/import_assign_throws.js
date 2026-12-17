import { x } from './import_assign_throws/lib.js';
import * as ns from './import_assign_throws/lib.js';
export function main() {
  const out = [];
  try { x = 2; } catch (e) { out.push(e.constructor.name); }
  try { ns = 2; } catch (e) { out.push(e.constructor.name); }
  out.push(x);
  return out;
}
