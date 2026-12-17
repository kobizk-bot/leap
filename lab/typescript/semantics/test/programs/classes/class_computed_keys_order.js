export function main() {
  const log = [];
  const k = (s) => { log[log.length] = s; return s; };
  class A { [k("a")]() { return 1; } static [k("b")]() { return 2; } [k("c")] = k("init"); }
  log[log.length] = "defined";
  new A();
  return log;
}
