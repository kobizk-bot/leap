export function main() {
  const log = [];
  class A { a = (log[log.length] = "A.field", 1); constructor() { log[log.length] = "A.ctor"; } }
  class B extends A { b = (log[log.length] = "B.field:" + this.a, 2); constructor() { log[log.length] = "B.before"; super(); log[log.length] = "B.after"; } }
  new B();
  return log;
}
