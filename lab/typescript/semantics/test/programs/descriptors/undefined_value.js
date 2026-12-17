export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: undefined}); return [Object.hasOwn(o, "x"), o.x];
}
