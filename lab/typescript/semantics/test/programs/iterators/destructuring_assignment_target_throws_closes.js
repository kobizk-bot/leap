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
  function key() { log.push("key"); throw new RangeError(); }
  const o = {};
  try { [o.a, o[key()]] = logging([1, 2, 3], log); } catch (e) { log.push(e.name); }
  return [o, log];
}
