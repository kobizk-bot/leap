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
  function f() { log.push("default"); throw new RangeError(); }
  try { const [a = f()] = logging([undefined, 1], log); } catch (e) { log.push(e.name); }
  return log;
}
