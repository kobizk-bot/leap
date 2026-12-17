export function main() {
  const r = [];
  try { new Map().forEach(1); } catch (e) { r.push(e.name); }
  try { Map.prototype.forEach.call({}, () => {}); } catch (e) { r.push(e.name); }
  try { new Map([[1, 1]]).forEach(() => { throw new RangeError(); }); } catch (e) { r.push(e.name); }
  return r;
}
