class Counter {
  constructor(n) { this.n = n; this.closed = false; }
  [Symbol.iterator]() { return this; }
  next() { return this.n > 0 ? { value: this.n--, done: false } : { value: undefined, done: true }; }
  return() { this.closed = true; return { done: true }; }
}
export function main() {
  const c = new Counter(5);
  const got = [];
  for (const x of c) { got.push(x); if (x === 3) break; }
  const rest = [...c];
  return [got, rest, c.closed];
}
