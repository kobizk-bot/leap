export function main() {
  const m = new Map([["a", 1]]);
  const it = m.entries();
  const first = it.next(), second = it.next();
  m.set("b", 2);
  const third = it.next();
  return [first, second, third, Object.prototype.toString.call(it), it[Symbol.iterator]() === it, typeof it.next];
}
