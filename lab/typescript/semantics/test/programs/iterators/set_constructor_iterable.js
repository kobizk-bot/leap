export function main() {
  const log = [];
  class S extends Set { add(v) { log.push(v); return super.add(v); } }
  const s = new S("hello");
  return [[...new Set("hello")], [...s], log, new Set(new Map([[1, 2]])).size];
}
