export function main() {
  const log = [];
  const entry = { get 0() { log.push("get 0"); return "k"; }, get 1() { log.push("get 1"); throw new RangeError(); } };
  const it = { next() { log.push("next"); return { value: entry, done: false }; }, return() { log.push("return"); return {}; } };
  try { new Map({ [Symbol.iterator]: () => it }); } catch (e) { log.push(e.name); }
  return log;
}
