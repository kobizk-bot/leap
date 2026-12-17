export function main() {
  const log = [];
  let n = 0;
  const it = { next() { n++; if (n === 1) it.next = () => ({ done: true }); return { value: n, done: n > 3 }; } };
  for (const x of { [Symbol.iterator]: () => it }) log.push(x);
  return log;
}
