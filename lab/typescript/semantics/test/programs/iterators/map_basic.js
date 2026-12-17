export function main() {
  const m = new Map();
  const r = [m.set("a", 1) === m, m.set("b", 2).get("b"), m.size, m.has("a"), m.has("z"), m.get("z")];
  r.push(m.delete("a"), m.delete("a"), m.size, m.get("a"));
  m.clear();
  r.push(m.size, m.has("b"));
  return r;
}
