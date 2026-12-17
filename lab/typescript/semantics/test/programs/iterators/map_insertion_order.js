export function main() {
  const m = new Map([["x", 1], ["y", 2], ["z", 3]]);
  m.set("x", 10);
  m.delete("y");
  m.set("y", 20);
  return [[...m.keys()], [...m.values()], [...m.entries()]];
}
