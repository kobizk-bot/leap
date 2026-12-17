export function main() {
  const o = Object.create({x: 1}); Object.defineProperty(o, "y", {value: 2}); return [Object.hasOwn(o, "x"), Object.hasOwn(o, "y"), Object.hasOwn("ab", "1")];
}
