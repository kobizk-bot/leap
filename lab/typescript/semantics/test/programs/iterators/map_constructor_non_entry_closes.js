export function main() {
  const log = [];
  let i = 0;
  const it = { next() { log.push("next"); return { value: [[1, 2], 5][i++], done: false }; }, return() { log.push("return"); return {}; } };
  try { new Map({ [Symbol.iterator]: () => it }); } catch (e) { log.push(e.name); }
  return log;
}
