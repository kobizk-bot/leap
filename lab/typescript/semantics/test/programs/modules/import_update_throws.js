import { x } from './import_update_throws/lib.js';
export function main() {
  const out = [];
  try { x++; } catch (e) { out.push(e.constructor.name); }
  try { x += 1; } catch (e) { out.push(e.constructor.name); }
  try { [x] = [5]; } catch (e) { out.push(e.constructor.name); }
  out.push(x);
  return out;
}
