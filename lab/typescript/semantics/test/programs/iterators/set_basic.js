export function main() {
  const s = new Set();
  const r = [s.add(1) === s, s.add(2).add(1).size, s.has(1), s.has(3), s.delete(1), s.delete(1), s.size];
  s.clear();
  r.push(s.size);
  return r;
}
