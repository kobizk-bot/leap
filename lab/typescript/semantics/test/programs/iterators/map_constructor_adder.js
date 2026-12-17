export function main() {
  const log = [];
  class M extends Map { set(k, v) { log.push([k, v]); return this; } }
  const m = new M([[1, 2], [3, 4]]);
  return [log, m.size];
}
