export function main() {
  const it = ["a", "b"].values();
  const r = [it.next(), it.next(), it.next(), it.next()];
  return [r, [...["x", "y"].keys()], [...["x", "y"].entries()], [...[, "h"].values()], [...[, "h"].keys()]];
}
