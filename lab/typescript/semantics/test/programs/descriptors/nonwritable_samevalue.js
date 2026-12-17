export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: NaN}); Object.defineProperty(o, "x", {value: NaN}); return Object.is(o.x, NaN);
}
