export function main() {
  const r = [];
  try { Map(); } catch (e) { r.push(e.name); }
  try { Set(); } catch (e) { r.push(e.name); }
  return r;
}
