export function main() {
  const ds = {x: {value: 1}}; Object.defineProperty(ds, "y", {value: 3}); const o = {}; Object.defineProperties(o, ds); return Object.getOwnPropertyNames(o);
}
