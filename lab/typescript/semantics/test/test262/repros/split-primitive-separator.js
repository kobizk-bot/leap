export function main() {
  let reads = 0;
  Object.defineProperty(Number.prototype, Symbol.split, { get() { reads++; return undefined; } });
  return ["a1b".split(1), reads];
}
