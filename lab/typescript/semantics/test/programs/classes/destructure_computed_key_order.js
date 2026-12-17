export function main() {
  const log = [];
  const k = (s) => { log[log.length] = "key " + s; return s; };
  const t = {};
  const src = { get a() { log[log.length] = "get a"; return 1; } };
  ({ [k("a")]: t[(log[log.length] = "target", "x")] } = src);
  return [log, t.x];
}
