export function main() {
  const p = {}; Object.defineProperty(p, "x", {get: function(){return this.v;}}); const o = Object.create(p); o.v = 6; return o.x;
}
