export function main() {
  const p = {}; Object.defineProperty(p, "x", {set: function(v){this.v = v;}}); const o = Object.create(p); o.x = 6; return [o.v, Object.hasOwn(o, "x")];
}
