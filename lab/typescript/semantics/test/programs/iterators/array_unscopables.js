export function main() {
  const u = Array.prototype[Symbol.unscopables];
  const d = Object.getOwnPropertyDescriptor(Array.prototype, Symbol.unscopables);
  return [Object.keys(u), Object.getPrototypeOf(u), d.writable, d.enumerable, d.configurable, u.values];
}
