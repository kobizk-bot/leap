export function main() {
  const log = [];
  const t = { set x(v) { log[log.length] = "set x " + v; }, set y(v) { log[log.length] = "set y " + v; } };
  const target = (name) => { log[log.length] = "target " + name; return t; };
  const src = { get a() { log[log.length] = "get a"; return 1; }, get b() { log[log.length] = "get b"; return 2; } };
  ({ a: target("x").x, b: target("y").y } = src);
  return log;
}
