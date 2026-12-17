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
  const it = logging([], log, it => { it.next = () => 5; });
  try { for (const x of it) log.push(x); } catch (e) { log.push(e instanceof TypeError); }
  return log;
}
