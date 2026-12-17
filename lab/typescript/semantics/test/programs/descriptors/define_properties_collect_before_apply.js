export function main() {
  const o = {}; const ds = {x: {value: 1}}; Object.defineProperty(ds, "y", {enumerable: true, get: function(){return {value: Object.hasOwn(o, "x")};}}); Object.defineProperties(o, ds); return [o.x, o.y];
}
