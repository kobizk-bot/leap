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
  outer: for (const a of logging([1, 2], log)) {
    for (const b of logging(["x", "y"], log)) { log.push(a + b); break outer; }
  }
  return log;
}
