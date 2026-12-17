export function main() {
  const s = Symbol("j");
  return [JSON.stringify({ a: s, [s]: 1, b: 2 }), JSON.stringify([s, 1]), JSON.stringify(s), JSON.stringify({ a: 1 }, [s, "a"])];
}
