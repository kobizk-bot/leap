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
  const it = logging([1], log, it => { it.next = () => { log.push("next"); throw new RangeError(); }; });
  try { const [a] = it; } catch (e) { log.push(e.name); }
  return log;
}
