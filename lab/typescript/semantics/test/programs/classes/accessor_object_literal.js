export function main() {
  let store = 1;
  const o = { get v() { return store * 10; }, set v(x) { store = x; } };
  const before = o.v; o.v = 4;
  return [before, o.v, store];
}
