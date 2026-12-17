export function main() {
  const s = new Set([NaN, NaN, 0, -0, "0", 0]);
  const v = [...s];
  return [s.size, s.has(NaN), s.has(-0), Object.is(v[1], 0), v];
}
