export function main() {
  const m1 = new Map([[1, "a"], [2, "b"]]);
  const m2 = new Map(m1);
  m1.set(3, "c");
  const m3 = new Map(null), m4 = new Map(undefined);
  const m5 = new Map([["k", 1], ["k", 2]]);
  return [m2.size, [...m2], m3.size, m4.size, m5.get("k"), new Map([[]]).has(undefined)];
}
