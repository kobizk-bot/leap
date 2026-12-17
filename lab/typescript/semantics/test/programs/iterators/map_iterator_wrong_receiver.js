export function main() {
  const r = [];
  const mapNext = new Map().entries().next;
  try { mapNext.call(new Set().values()); } catch (e) { r.push(e.name); }
  try { mapNext.call({}); } catch (e) { r.push(e.name); }
  try { Map.prototype.entries.call(new Set()); } catch (e) { r.push(e.name); }
  return r;
}
