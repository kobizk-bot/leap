export function main() {
  const a = [1, 2, 3]; Object.defineProperty(a, "length", {value: 1}); return [a, Object.getOwnPropertyNames(a)];
}
