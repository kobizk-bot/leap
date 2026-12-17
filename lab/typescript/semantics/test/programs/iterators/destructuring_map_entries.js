export function main() {
  const out = [];
  for (const [k, v] of new Map([["a", 1], ["b", 2]])) out.push(k + v);
  const [[k0, v0], second] = new Map([[1, "x"], [2, "y"]]);
  return [out, k0, v0, second];
}
