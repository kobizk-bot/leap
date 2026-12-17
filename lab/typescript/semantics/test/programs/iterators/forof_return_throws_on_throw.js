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
  const it = logging([1, 2], log, it => { it.return = () => { log.push("return"); throw new SyntaxError("r"); }; });
  try { for (const x of it) throw new RangeError("body"); } catch (e) { log.push(e instanceof RangeError); }
  return log;
}
