export function main() {
  const arrayLike = { length: 2, 0: "a", 1: "b" };
  const both = { length: 3, 0: "x", [Symbol.iterator]() { let n = 0; return { next: () => ({ value: n, done: n++ > 1 }) }; } };
  return [Array.from(arrayLike), Array.from(both), Array.from("a\u{1F600}"), Array.from(new Set(["s", "t"])), Array.from(new Map([[1, 2]]).keys())];
}
