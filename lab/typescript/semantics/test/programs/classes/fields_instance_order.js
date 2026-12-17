export function main() {
  const log = [];
  class A { a = (log[log.length] = "a", 1); constructor() { log[log.length] = "ctor"; } b = (log[log.length] = "b", 2); }
  const x = new A();
  return [log, x.a, x.b];
}
