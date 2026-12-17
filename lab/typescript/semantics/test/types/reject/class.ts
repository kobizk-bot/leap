// expect: 2:1: classes are unsupported in typed code
class Counter {
  n = 0;
  inc(): number { return ++this.n; }
}

export function main(): number {
  return new Counter().inc();
}
