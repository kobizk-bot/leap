export function main() {
  const reads = [];
  for (const [name, key] of [['match', Symbol.match], ['matchAll', Symbol.matchAll], ['replace', Symbol.replace], ['search', Symbol.search]]) {
    Object.defineProperty(Number.prototype, key, { get() { reads.push(name); return undefined; } });
  }
  return ["a1b".match(1)[0], [..."a1b".matchAll(1)].length, "a1b".replace(1, "x"), "a1b".replaceAll(1, "x"), "a1b".search(1), reads];
}
