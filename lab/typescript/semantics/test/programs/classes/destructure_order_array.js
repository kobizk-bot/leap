export function main() {
  const log = [];
  const o = { set p(v) { log[log.length] = "set " + v; } };
  const get = () => { log[log.length] = "base"; return o; };
  const d = () => { log[log.length] = "default"; return "d"; };
  [get().p, get().p = d()] = ["x"];
  return log;
}
