export function main() {
  const log = [];
  let n = 0;
  const it = { get next() { log.push("get next"); return () => ({ value: n, done: n++ > 2 }); } };
  const out = [...{ [Symbol.iterator]: () => it }];
  return [out, log];
}
