export function main() {
  const a = {}, b = {};
  const m = new Map([[a, 1], [b, 2], ["1", 3], [1, 4], [true, 5], [null, 6], [undefined, 7]]);
  return [m.get(a), m.get(b), m.get({}), m.get("1"), m.get(1), m.get(true), m.get(null), m.get(undefined), m.size];
}
