export function main() {
  const m = new Map([[1, "a"], [2, "b"], [3, "c"]]);
  const seen = [];
  const thisArg = { tag: "t" };
  m.forEach(function (v, k, map) { seen.push([k, v, map === m, this.tag]); if (k === 1) { m.delete(2); m.set(4, "d"); } }, thisArg);
  return seen;
}
