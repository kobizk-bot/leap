export function main() {
  const m = new Map([[1, "x"], [2, "y"]]);
  return [[...m.keys()], [...m.values()], [...m.entries()], [...m], Map.prototype[Symbol.iterator] === Map.prototype.entries];
}
