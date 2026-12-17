class LoggingMap extends Map {
  constructor(entries, log) { super(); this.log = log; for (const [k, v] of entries) this.set(k, v); }
  set(k, v) { if (this.log) this.log.push("set " + k); return super.set(k, v); }
}
export function main() {
  const log = [];
  const m = new LoggingMap([["a", 1], ["b", 2]], log);
  return [log, m.size, m instanceof Map, m.get("b"), Object.prototype.toString.call(m)];
}
