class Range {
  lo: number;
  hi: number;
  constructor(lo: number, hi: number) { this.lo = lo; this.hi = hi; }
  [Symbol.iterator](): Iterator<number> {
    let i = this.lo;
    const hi = this.hi;
    return { next: (): IteratorResult<number> => (i < hi ? { value: i++, done: false } : { value: undefined, done: true }) };
  }
}
export function main() {
  let sum = 0;
  for (const x of new Range(1, 5)) sum += x;
  const [a, b] = new Range(10, 20);
  return [sum, [...new Range(0, 3)], a, b, Array.from(new Range(2, 4))];
}
