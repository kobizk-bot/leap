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
  const it = logging([1, 2], log, it => { it.return = 1; });
  try { for (const x of it) break; } catch (e) { log.push(e.name); }
  try { for (const x of it) throw "body"; } catch (e) { log.push(e); }
  return log;
}
