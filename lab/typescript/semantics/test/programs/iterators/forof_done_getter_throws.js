function logging(values, log, extra) {
  let i = 0;
  const it = {
    next() { log.push("next"); return i < values.length ? { value: values[i++], done: false } : { value: undefined, done: true }; },
    return() { log.push("return"); return {}; },
  };
  if (extra) extra(it);
  return { [Symbol.iterator]() { log.push("iter"); return it; } };
}
export function main() {
  const log = [];
  const it = logging([], log, it => { it.next = () => ({ get done() { log.push("done"); throw 1; } }); });
  try { for (const x of it) log.push(x); } catch (e) { log.push("caught"); }
  return log;
}
