export function main() {
  const log = [];
  class S extends Set { add(v) { if (v === 2) throw new RangeError(); return super.add(v); } }
  let i = 0;
  const it = { next() { i++; log.push("next"); return { value: i, done: i > 3 }; }, return() { log.push("return"); return {}; } };
  try { new S({ [Symbol.iterator]: () => it }); } catch (e) { log.push(e.name); }
  return log;
}
