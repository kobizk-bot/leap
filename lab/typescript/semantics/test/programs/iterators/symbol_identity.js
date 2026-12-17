export function main() {
  const a = Symbol("a"), b = Symbol("a");
  const m = new Map([[a, 1], [b, 2]]);
  return [a === a, a === b, a == b, Object.is(a, a), m.get(a), m.get(b), [a, b].indexOf(b), [a].includes(a), new Set([a, a, b]).size];
}
