export function main() {
  const log = [];
  let n = 0;
  const it = { next() { n++; return { get done() { log.push("done" + n); return n > 2; }, get value() { log.push("value" + n); return n; } }; } };
  const out = [...{ [Symbol.iterator]: () => it }];
  return [out, log];
}
