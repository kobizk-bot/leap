export function main() {
  const log = [];
  const it = { next() { log.push("next"); return { value: 1, done: false }; }, get return() { log.push("get return"); return () => { log.push("call return"); return {}; }; } };
  for (const x of { [Symbol.iterator]: () => it }) { log.push("body"); if (log.length > 4) break; }
  return log;
}
