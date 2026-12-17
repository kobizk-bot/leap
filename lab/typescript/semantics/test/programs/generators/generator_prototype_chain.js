function* g() {}
export function main() { const it = g(); const GP = Object.getPrototypeOf(g.prototype);
  return [Object.getPrototypeOf(it) === g.prototype, typeof GP.next, Object.getPrototypeOf(GP) === Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]())), it[Symbol.iterator]() === it]; }
