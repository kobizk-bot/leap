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
  const o = Object.fromEntries(logging([["a", 1], ["b", 2]], log));
  const m = Object.fromEntries(new Map([["x", 1], [Symbol.iterator, 2]]));
  return [o, log, Object.keys(m), m[Symbol.iterator]];
}
