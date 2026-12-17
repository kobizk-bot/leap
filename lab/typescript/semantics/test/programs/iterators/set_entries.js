export function main() {
  const s = new Set(["x", 2]);
  return [[...s.entries()], [...s.keys()], s.entries().next()];
}
